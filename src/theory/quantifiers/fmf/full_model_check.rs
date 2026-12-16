//! Port of src/theory/quantifiers/fmf/full_model_check.{h,cpp}.
//!
//! Full model check class.
//!
//! eikon: FullModelChecker is a QModelBuilder, so it implements that trait
//! and TheoryEngineModelBuilder, holding `QModelBuilder_data` as `base`
//! (docs/porting.md, "Inheritance and virtual methods"); what its methods
//! change is in `RefCell`s and `Cell`s. Its model, a FirstOrderModelFmc, is
//! in an `Rc`, and `finishInit` gives the base a `Weak` to it.
//! `doExhaustiveInstantiation` is given that model, which cvc5 casts to
//! FirstOrderModelFmc; eikon uses its own `Rc`, the same object. A
//! definition that a computation builds while reading the others is taken
//! out of its map for the computation. RepBoundFmcEntry, which cvc5 defines
//! in this file, holds QRepBoundExt as `base`. The bound information and the
//! representative set iterator are those of rep_set_iterator. The methods
//! that only trace (`debugPrint`, `debugPrintCond`, `Def::debugPrint`) are
//! omitted.
//!
//! Sorting: `initializeFunctions` sorts a function's entries by their number
//! of arguments that are model basis terms with `std::sort`, which leaves
//! ties in libc++'s order; eikon sorts stably (docs/porting.md, "Sorting
//! leaves ties in their order").
//!
//! Left out, for what safe mode cannot reach: the branch of
//! `initializeFunctions` for higher-order logics, and the set of quantified
//! formulas that model-based instantiation does not handle
//! (`d_unhandledQuant`, `isHandled`), which holds those with a bound
//! variable of function type, which only a higher-order logic has. Left out,
//! as nothing reaches them (docs/cvc5-changes.md, "Code that nothing
//! reaches"): `d_array_cond` and `d_array_term_cond`, which nothing uses,
//! `normalizeArgReps` and `useSimpleModels`, which nothing defines,
//! `EntryTrie::d_complete`, which is never 0, the only value it is checked
//! for, `d_rep_ids`, which only tracing reads, with the loop of
//! `initializeFunctions` that fills it, and RepBoundFmcEntry's `d_fm`,
//! through which cvc5 calls the static `isStar`.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::kind::Kind;
use crate::expr::metakind::metakind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm as expr;
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::options::FmfMbqiMode;
use crate::smt::env::Env;
use crate::theory::inference_id::InferenceId;
use crate::theory::quantifiers::first_order_model::FirstOrderModel;
use crate::theory::quantifiers::fmf::bounded_integers::BoundIntLitAttribute;
use crate::theory::quantifiers::fmf::first_order_model_fmc::FirstOrderModelFmc;
use crate::theory::quantifiers::fmf::model_builder::{QModelBuilder, QModelBuilder_data};
use crate::theory::quantifiers::quant_bound_inference::QuantifiersBoundInference;
use crate::theory::quantifiers::quant_rep_bound_ext::QRepBoundExt;
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_registry::QuantifiersRegistry;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::rep_set_iterator::{
    ENUM_CUSTOM, ENUM_DEFAULT, RepBoundExt, RepSetIterator, RsiEnumType,
};
use crate::theory::theory_model::TheoryModel;
use crate::theory::theory_model_builder::{
    TheoryEngineModelBuilder, TheoryEngineModelBuilder_data,
};
use crate::theory::theory_state::TheoryState;
use crate::theory::uf::equality_engine_iterator::EqClassesIterator;
use crate::util::hash::HashMap;
use crate::{AlwaysAssert, Assert, AssertEqual};

struct ModelBasisArgSort {
    d_terms: Vec<Node>,
    // number of arguments that are model-basis terms
    d_mba_count: HashMap<Node, u32>,
}

impl ModelBasisArgSort {
    fn call(&self, i: usize, j: usize) -> bool {
        self.d_mba_count[&self.d_terms[i]] < self.d_mba_count[&self.d_terms[j]]
    }
}

#[derive(Clone)]
pub struct EntryTrie {
    pub d_child: BTreeMap<Node, EntryTrie>,
    pub d_data: i32,
}

impl Default for EntryTrie {
    fn default() -> Self {
        Self::new()
    }
}

impl EntryTrie {
    pub fn new() -> Self {
        Self {
            d_child: BTreeMap::new(),
            d_data: -1,
        }
    }

    pub fn reset(&mut self) {
        self.d_data = -1;
        self.d_child.clear();
    }

    pub fn hasGeneralization(&self, m: &FirstOrderModelFmc, c: &Node, index: Option<i32>) -> bool {
        let index = index.unwrap_or(0);
        if index == c.getNumChildren() as i32 {
            self.d_data != -1
        } else {
            let ci = Node::from(&c[index as usize]);
            let tn = ci.getType(None);
            let st = m.getStar(&tn);
            if let Some(ch) = self.d_child.get(&st)
                && ch.hasGeneralization(m, c, Some(index + 1))
            {
                return true;
            }
            if ci != st
                && let Some(ch) = self.d_child.get(&ci)
                && ch.hasGeneralization(m, c, Some(index + 1))
            {
                return true;
            }
            if tn.isUninterpretedSort() {
                // for star: check if all children are defined and have generalizations
                if ci == st {
                    // option fmfFmcCoverSimplify
                    // check if all children exist and are complete
                    let num_child_def =
                        self.d_child.len() - usize::from(self.d_child.contains_key(&st));
                    if num_child_def == m.getRepSet().getNumRepresentatives(&tn) {
                        let mut complete = true;
                        for (k, ch) in &self.d_child {
                            if !FirstOrderModelFmc::isStar(k)
                                && !ch.hasGeneralization(m, c, Some(index + 1))
                            {
                                complete = false;
                                break;
                            }
                        }
                        if complete {
                            return true;
                        }
                    }
                }
            }

            false
        }
    }

    pub fn getGeneralizationIndex(
        &self,
        m: &FirstOrderModelFmc,
        inst: &[Node],
        index: Option<i32>,
    ) -> i32 {
        let index = index.unwrap_or(0);
        if index == inst.len() as i32 {
            self.d_data
        } else {
            let mut minIndex = -1;
            let st = m.getStar(&inst[index as usize].getType(None));
            if let Some(ch) = self.d_child.get(&st) {
                minIndex = ch.getGeneralizationIndex(m, inst, Some(index + 1));
            }
            let cc = &inst[index as usize];
            if *cc != st
                && let Some(ch) = self.d_child.get(cc)
            {
                let gindex = ch.getGeneralizationIndex(m, inst, Some(index + 1));
                if minIndex == -1 || (gindex != -1 && gindex < minIndex) {
                    minIndex = gindex;
                }
            }
            minIndex
        }
    }

    #[allow(clippy::only_used_in_recursion)]
    pub fn addEntry(
        &mut self,
        m: &FirstOrderModelFmc,
        c: &Node,
        v: &Node,
        data: i32,
        index: Option<i32>,
    ) {
        let index = index.unwrap_or(0);
        if index == c.getNumChildren() as i32 {
            if self.d_data == -1 {
                self.d_data = data;
            }
        } else {
            self.d_child
                .entry(Node::from(&c[index as usize]))
                .or_default()
                .addEntry(m, c, v, data, Some(index + 1));
            // eikon: d_complete is left out (see the header).
        }
    }

    pub fn getEntries(
        &self,
        m: &FirstOrderModelFmc,
        c: &Node,
        compat: &mut Vec<i32>,
        r#gen: &mut Vec<i32>,
        index: Option<i32>,
        is_gen: Option<bool>,
    ) {
        let index = index.unwrap_or(0);
        let is_gen = is_gen.unwrap_or(true);
        if index == c.getNumChildren() as i32 {
            if self.d_data != -1 {
                if is_gen {
                    r#gen.push(self.d_data);
                }
                compat.push(self.d_data);
            }
        } else {
            let ci = Node::from(&c[index as usize]);
            if FirstOrderModelFmc::isStar(&ci) {
                for ch in self.d_child.values() {
                    ch.getEntries(m, c, compat, r#gen, Some(index + 1), Some(is_gen));
                }
            } else {
                let st = m.getStar(&ci.getType(None));
                if let Some(ch) = self.d_child.get(&st) {
                    ch.getEntries(m, c, compat, r#gen, Some(index + 1), Some(false));
                }
                if let Some(ch) = self.d_child.get(&ci) {
                    ch.getEntries(m, c, compat, r#gen, Some(index + 1), Some(is_gen));
                }
            }
        }
    }
}

#[derive(Clone, Default)]
pub struct Def {
    pub d_et: EntryTrie,
    // cond is APPLY_UF whose arguments are returned by
    // FullModelChecker::getRepresentative
    pub d_cond: Vec<Node>,
    // value is returned by FullModelChecker::getRepresentative
    pub d_value: Vec<Node>,
    d_status: Vec<i32>,
    d_has_simplified: bool,
}

impl Def {
    const status_unk: i32 = 0;
    const status_redundant: i32 = 1;
    const status_non_redundant: i32 = 2;

    pub fn new() -> Self {
        Self::default()
    }

    pub fn reset(&mut self) {
        self.d_et.reset();
        self.d_cond.clear();
        self.d_value.clear();
        self.d_status.clear();
        self.d_has_simplified = false;
    }

    pub fn addEntry(&mut self, m: &FirstOrderModelFmc, c: &Node, v: &Node) -> bool {
        if self.d_et.hasGeneralization(m, c, None) {
            return false;
        }
        let newIndex = self.d_cond.len() as i32;
        if !self.d_has_simplified {
            let mut compat: Vec<i32> = Vec::new();
            let mut r#gen: Vec<i32> = Vec::new();
            self.d_et
                .getEntries(m, c, &mut compat, &mut r#gen, None, None);
            for &ci in &compat {
                let ci = ci as usize;
                if self.d_status[ci] == Self::status_unk && self.d_value[ci] != *v {
                    self.d_status[ci] = Self::status_non_redundant;
                }
            }
            for &gi in &r#gen {
                let gi = gi as usize;
                if self.d_status[gi] == Self::status_unk && self.d_value[gi] == *v {
                    self.d_status[gi] = Self::status_redundant;
                }
            }
            self.d_status.push(Self::status_unk);
        }
        self.d_et.addEntry(m, c, v, newIndex, None);
        self.d_cond.push(c.clone());
        self.d_value.push(v.clone());
        true
    }

    pub fn evaluate(&self, m: &FirstOrderModelFmc, inst: &[Node]) -> Node {
        let gindex = self.d_et.getGeneralizationIndex(m, inst, None);
        if gindex != -1 {
            self.d_value[gindex as usize].clone()
        } else {
            Node::null()
        }
    }

    pub fn getGeneralizationIndex(&self, m: &FirstOrderModelFmc, inst: &[Node]) -> i32 {
        self.d_et.getGeneralizationIndex(m, inst, None)
    }

    pub fn basic_simplify(&mut self, m: &FirstOrderModelFmc) {
        self.d_has_simplified = true;
        let cond = std::mem::take(&mut self.d_cond);
        let value = std::mem::take(&mut self.d_value);
        self.d_et.reset();
        for i in 0..self.d_status.len() {
            if self.d_status[i] != Self::status_redundant {
                self.addEntry(m, &cond[i], &value[i]);
            }
        }
        self.d_status.clear();
    }

    pub fn simplify(&mut self, nm: &NodeManager, _mc: &FullModelChecker, m: &FirstOrderModelFmc) {
        self.basic_simplify(m);

        // check if the last entry is not all star, if so, we can make the last entry
        // all stars
        if !self.d_cond.is_empty() {
            let mut last_all_stars = true;
            let cc = self.d_cond[self.d_cond.len() - 1].clone();
            for i in 0..cc.getNumChildren() {
                if !FirstOrderModelFmc::isStar(&Node::from(&cc[i])) {
                    last_all_stars = false;
                    break;
                }
            }
            if !last_all_stars {
                let mut cond = std::mem::take(&mut self.d_cond);
                let value = std::mem::take(&mut self.d_value);
                self.d_et.reset();
                self.d_has_simplified = false;
                // change the last to all star
                let mut nc: Vec<Node> = vec![cc.getOperator()];
                for j in 0..cc.getNumChildren() {
                    nc.push(m.getStar(&cc[j].getType(None)));
                }
                let last = cond.len() - 1;
                cond[last] = nm.mkNode(Kind::APPLY_UF, &nc);
                // re-add the entries
                for i in 0..cond.len() {
                    self.addEntry(m, &cond[i], &value[i]);
                }
                self.basic_simplify(m);
            }
        }
    }
}

pub struct FullModelChecker {
    base: QModelBuilder_data,
    d_true: Node,
    d_false: Node,
    d_quant_models: RefCell<BTreeMap<Node, Def>>,
    /// The predicate for the quantified formula. This is used to express
    /// conditions under which the quantified formula is false in the model.
    /// For example, for quantified formula (forall x:Int, y:U. P), this is
    /// a predicate of type (Int x U) -> Bool.
    d_quant_cond: RefCell<BTreeMap<Node, Node>>,
    d_star_insts: RefCell<BTreeMap<Node, Vec<i32>>>,
    //--------------------for preinitialization
    /// for each type, an equivalence class of that type from the model
    d_preinitialized_eqc: RefCell<BTreeMap<TypeNode, Node>>,
    /// map from types to whether we have called the method above
    d_preinitialized_types: RefCell<BTreeMap<TypeNode, bool>>,
    //--------------------end for preinitialization
    /// The first order model. This is an extended form of the first order model
    /// class that is specialized for this class.
    d_fm: Rc<FirstOrderModelFmc>,
    /// Have we intialized functions this round?
    d_initFuncs: Cell<bool>,
}

impl FullModelChecker {
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        qim: &Weak<QuantifiersInferenceManager>,
        qr: &Weak<QuantifiersRegistry>,
        tr: &Weak<TermRegistry>,
    ) -> Self {
        let base = QModelBuilder_data::new(env, qs, qim, qr, tr);
        let nm = base.base.base.nodeManager();
        let d_true = nm.mkConst(&true);
        let d_false = nm.mkConst(&false);
        Self {
            base,
            d_true,
            d_false,
            d_quant_models: RefCell::new(BTreeMap::new()),
            d_quant_cond: RefCell::new(BTreeMap::new()),
            d_star_insts: RefCell::new(BTreeMap::new()),
            d_preinitialized_eqc: RefCell::new(BTreeMap::new()),
            d_preinitialized_types: RefCell::new(BTreeMap::new()),
            d_fm: FirstOrderModelFmc::new(env, qs, qr, tr),
            d_initFuncs: Cell::new(false),
        }
    }

    /// Initialize functions for exhaustive instantiation. Called at the beginning
    /// of doExhaustiveInstantiation to ensure data structures in this class are
    /// initialized.
    fn initializeFunctions(&self, m: &dyn TheoryModel) {
        if self.d_initFuncs.get() {
            return;
        }
        self.d_initFuncs.set(true);
        if !m.areFunctionValuesEnabled() {
            // nothing to do if no functions
            return;
        }
        // eikon: no higher-order logic (see the header).
        let fm: &FirstOrderModelFmc = &self.d_fm;
        let nm = self.base.base.base.nodeManager();
        self.d_quant_models.borrow_mut().clear();
        self.d_star_insts.borrow_mut().clear();
        // eikon: the representatives are processed only for d_rep_ids (see the
        // header).

        // now, make models
        let models: Vec<(Node, Rc<RefCell<Def>>)> = fm
            .d_models
            .borrow()
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        for (op, def) in &models {
            // reset the model
            def.borrow_mut().reset();

            // if we've already assigned the function, ignore
            if m.hasAssignedFunctionDefinition(op) {
                continue;
            }

            let mut add_conds: Vec<Node> = Vec::new();
            let mut add_values: Vec<Node> = Vec::new();
            let needsDefault = true;
            if m.hasUfTerms(op) {
                let uft: Vec<Node> = m.getUfTerms(op).clone();
                for n in &uft {
                    // only consider unique up to congruence (in model equality engine)?
                    add_conds.push(n.clone());
                    add_values.push(n.clone());
                }
            }
            // possibly get default
            if needsDefault {
                let nmb = fm.getModelBasisOpTerm(op);
                // add default value if necessary
                if m.hasTerm(&TNode::from(&nmb)) {
                    add_conds.push(nmb.clone());
                    add_values.push(nmb);
                } else {
                    let vmb = self.getSomeDomainElement(fm, &nmb.getType(None));
                    add_conds.push(nmb);
                    add_values.push(vmb);
                }
            }

            let mut conds: Vec<Node> = Vec::new();
            let mut values: Vec<Node> = Vec::new();
            let mut entry_conds: Vec<Node> = Vec::new();
            // get the entries for the model
            for i in 0..add_conds.len() {
                let c = &add_conds[i];
                let v = &add_values[i];
                let mut children: Vec<Node> = vec![op.clone()];
                let mut entry_children: Vec<Node> = vec![op.clone()];
                let mut hasNonStar = false;
                for ci in c.begin() {
                    let mut ri = fm.getRepresentative(ci);
                    children.push(ri.clone());
                    if fm.isModelBasisTerm(&ri) {
                        ri = fm.getStar(&ri.getType(None));
                    } else {
                        hasNonStar = true;
                    }
                    entry_children.push(ri);
                }
                let n = nm.mkNode(Kind::APPLY_UF, &children);
                let nv = fm.getRepresentative(&TNode::from(v));
                let en = if hasNonStar {
                    n.clone()
                } else {
                    nm.mkNode(Kind::APPLY_UF, &entry_children)
                };
                if !conds.contains(&n) {
                    conds.push(n);
                    values.push(nv);
                    entry_conds.push(en);
                }
            }

            // sort based on # default arguments
            let mut indices: Vec<usize> = Vec::new();
            let mut mbas = ModelBasisArgSort {
                d_terms: Vec::new(),
                d_mba_count: HashMap::default(),
            };
            for (i, c) in conds.iter().enumerate() {
                mbas.d_terms.push(c.clone());
                mbas.d_mba_count.insert(c.clone(), fm.getModelBasisArg(c));
                indices.push(i);
            }
            // eikon: stably (see the header).
            indices.sort_by(|&i, &j| {
                if mbas.call(i, j) {
                    std::cmp::Ordering::Less
                } else if mbas.call(j, i) {
                    std::cmp::Ordering::Greater
                } else {
                    std::cmp::Ordering::Equal
                }
            });

            let mut d = def.borrow_mut();
            for &i in &indices {
                d.addEntry(fm, &entry_conds[i], &values[i]);
            }

            d.simplify(&nm, self, fm);
        }
        Assert!(self.base.d_addedLemmas.get() == 0);

        // make function values
        for (op, _) in &models {
            // For lazy lambda lifting, a function may already have been assigned
            // during uf::HoExtension's collectModelValues method. In this case,
            // the Def in it->second was not used, as all such functions are eagerly
            // eliminated.
            if !m.hasAssignedFunctionDefinition(op) {
                let f_def = self.getFunctionValue(fm, op, "$x");
                m.assignFunctionDefinition(op, &f_def);
            }
        }
    }

    /// preInitializeType
    ///
    /// This function ensures that the model fm is properly initialized with
    /// respect to type tn.
    ///
    /// In particular, this class relies on the use of "model basis" terms, which
    /// are distinguished terms that are used to specify default values for
    /// uninterpreted functions. This method enforces that the model basis term
    /// occurs in the model for each relevant type T, where a type T is relevant
    /// if a bound variable is of type T, or an uninterpreted function has an
    /// argument or a return value of type T.
    fn preInitializeType(&self, m: &dyn TheoryModel, tn: &TypeNode) {
        if self.d_preinitialized_types.borrow().contains_key(tn) {
            return;
        }
        self.d_preinitialized_types
            .borrow_mut()
            .insert(tn.clone(), true);
        if tn.isFirstClass() {
            let mb = self.d_fm.getModelBasisTerm(tn);
            // if the model basis term does not exist in the model,
            // either add it directly to the model's equality engine if no other terms
            // of this type exist, or otherwise assert that it is equal to the first
            // equivalence class of its type.
            if !m.hasTerm(&TNode::from(&mb)) && !mb.isConst() {
                let itpe = self.d_preinitialized_eqc.borrow().get(tn).cloned();
                match itpe {
                    None => {
                        m.getEqualityEngine()
                            .expect("the model's equality engine")
                            .addTerm(&TNode::from(&mb));
                    }
                    Some(e) => {
                        let ret = m.assertEquality(&TNode::from(&mb), &TNode::from(&e), true);
                        AlwaysAssert!(ret);
                    }
                }
            }
        }
    }

    /// Exhaustively instantiate quantified formula q based on condition c, which
    /// indicate the domain to instantiate.
    fn exhaustiveInstantiate(&self, fm: &FirstOrderModelFmc, f: &Node, c: &Node) -> bool {
        let qbi = self
            .base
            .d_qreg
            .get()
            .getQuantifiersBoundInference()
            .clone();
        let rbfe = RepBoundFmcEntry::new(&qbi, &self.base.d_treg.get(), c);
        // eikon: fm->getRepSet(), the set of the theory model (see the header
        // of rep_set_iterator).
        let tm = fm.getTheoryModel();
        let mut riter = RepSetIterator::new(&tm.TheoryModel_data().d_rep_set, Some(&rbfe));
        // initialize
        if riter.setQuantifier(f) {
            let mut addedLemmas: u32 = 0;
            // now do full iteration
            let ie = self.base.d_qim.get().getInstantiate();
            let (fmfOneInstPerRound,) = {
                let opts = self.base.base.base.options();
                let opts = opts.borrow();
                (opts.quantifiers().fmfOneInstPerRound,)
            };
            while !riter.isFinished() {
                self.base
                    .d_triedLemmas
                    .set(self.base.d_triedLemmas.get() + 1);
                let mut ev_inst: Vec<Node> = Vec::new();
                let mut inst: Vec<Node> = Vec::new();
                for i in 0..riter.getNumTerms() {
                    let tn = riter.getTypeOf(i);
                    // if the type is not closed enumerable (see
                    // TypeNode::isClosedEnumerable), then we must ensure that we are
                    // using a term and not a value. This ensures that e.g. uninterpreted
                    // constants do not appear in instantiations.
                    let rr = riter.getCurrentTerm(i, Some(!tn.isClosedEnumerable()));
                    let r = fm.getRepresentative(&TNode::from(&rr));
                    ev_inst.push(r);
                    inst.push(rr);
                }
                let ev = {
                    let mut qm = self.d_quant_models.borrow_mut();
                    let qmf = qm.entry(f.clone()).or_default();
                    let ev_index = qmf.getGeneralizationIndex(fm, &ev_inst);
                    if ev_index == -1 {
                        Node::null()
                    } else {
                        qmf.d_value[ev_index as usize].clone()
                    }
                };
                if ev != self.d_true {
                    // add as instantiation
                    ie.processInstantiationRep(f, &mut inst);
                    if ie.addInstantiation(
                        f,
                        &mut inst,
                        InferenceId::QUANTIFIERS_INST_FMF_FMC_EXH,
                        None,
                        None,
                    ) {
                        addedLemmas += 1;
                        if self.base.d_qstate.get().isInConflict() || fmfOneInstPerRound {
                            break;
                        }
                    }
                }
                let index = riter.increment();
                // eikon: --fmf-bound-blast is expert, so it is off.
                if !riter.isFinished()
                    && index >= 0
                    && riter.d_index[index as usize] > 0
                    && addedLemmas > 0
                    && riter.d_enum_type[index as usize] == ENUM_CUSTOM
                {
                    riter.incrementAtIndex(index - 1);
                }
            }
            self.base
                .d_addedLemmas
                .set(self.base.d_addedLemmas.get() + addedLemmas);
            addedLemmas > 0 || !riter.isIncomplete()
        } else {
            !riter.isIncomplete()
        }
    }

    fn doCheck(&self, fm: &FirstOrderModelFmc, f: &Node, d: &mut Def, n: &Node) {
        // first check if it is a bounding literal
        if n.hasAttribute(BoundIntLitAttribute) {
            let v = if n.getAttribute(BoundIntLitAttribute) == 1 {
                &self.d_false
            } else {
                &self.d_true
            };
            d.addEntry(fm, &self.mkCondDefault(fm, f), v);
        } else if n.getKind() == Kind::BOUND_VARIABLE {
            d.addEntry(fm, &self.mkCondDefault(fm, f), n);
        } else if n.getKind() == Kind::NOT {
            // just do directly
            self.doCheck(fm, f, d, &Node::from(&n[0]));
            self.doNegate(d);
        } else if n.getKind() == Kind::FORALL {
            d.addEntry(fm, &self.mkCondDefault(fm, f), &Node::null());
        } else if n.getType(None).isArray() {
            // can't process this array
            d.reset();
            d.addEntry(fm, &self.mkCondDefault(fm, f), &Node::null());
        } else if n.getNumChildren() == 0 {
            let mut r = n.clone();
            if !n.isConst() {
                let tn = n.getType(None);
                if !fm.hasTerm(&TNode::from(n)) && tn.isFirstClass() {
                    // if the term is unknown, we do not assume any value for it
                    r = Node::null();
                } else {
                    r = fm.getRepresentative(&TNode::from(&r));
                }
            }
            d.addEntry(fm, &self.mkCondDefault(fm, f), &r);
        } else {
            let mut var_ch: Vec<usize> = Vec::new();
            let mut children: Vec<Def> = Vec::new();
            for i in 0..n.getNumChildren() {
                let mut dc = Def::new();
                self.doCheck(fm, f, &mut dc, &Node::from(&n[i]));
                children.push(dc);
                if n[i].getKind() == Kind::BOUND_VARIABLE {
                    var_ch.push(i);
                }
            }

            if n.getKind() == Kind::APPLY_UF {
                // uninterpreted compose
                self.doUninterpretedCompose(fm, f, d, &n.getOperator(), &children);
            } else if !var_ch.is_empty() {
                let mut processed = false;
                if n.getKind() == Kind::EQUAL && !n[0].getType(None).isBoolean() {
                    if var_ch.len() == 2 {
                        self.doVariableEquality(fm, f, d, n);
                        processed = true;
                    } else {
                        let var = if var_ch[0] == 0 { &n[0] } else { &n[1] };
                        let oterm = if var_ch[0] == 0 { &n[1] } else { &n[0] };
                        if !expr::hasSubterm(oterm, var, None) {
                            self.doVariableRelation(
                                fm,
                                f,
                                d,
                                if var_ch[0] == 0 {
                                    &children[1]
                                } else {
                                    &children[0]
                                },
                                &Node::from(if var_ch[0] == 0 { &n[0] } else { &n[1] }),
                            );
                            processed = true;
                        }
                    }
                }
                if !processed {
                    d.addEntry(fm, &self.mkCondDefault(fm, f), &Node::null());
                }
            } else {
                let mut cond: Vec<Node> = Vec::new();
                self.mkCondDefaultVec(fm, f, &mut cond);
                let mut val: Vec<Node> = Vec::new();
                // interpreted compose
                self.doInterpretedCompose(fm, f, d, n, &children, 0, &mut cond, &mut val);
            }
            d.simplify(&self.base.base.base.nodeManager(), self, fm);
        }
    }

    fn doNegate(&self, dc: &mut Def) {
        for i in 0..dc.d_cond.len() {
            let v = dc.d_value[i].clone();
            if !v.isNull() {
                // In the case that the value is not-constant, we cannot reason about
                // its value (since the range of this must be a constant or variable).
                // In particular, returning null here is important if we have (not x)
                // where x is a bound variable.
                dc.d_value[i] = if v == self.d_true {
                    self.d_false.clone()
                } else if v == self.d_false {
                    self.d_true.clone()
                } else {
                    Node::null()
                };
            }
        }
    }

    fn doVariableEquality(&self, fm: &FirstOrderModelFmc, f: &Node, d: &mut Def, eq: &Node) {
        let mut cond: Vec<Node> = Vec::new();
        self.mkCondDefaultVec(fm, f, &mut cond);
        if eq[0] == eq[1] {
            d.addEntry(fm, &self.mkCond(&cond), &self.d_true);
        } else {
            let tn = eq[0].getType(None);
            if tn.isUninterpretedSort() {
                let j = fm.getVariableId(&TNode::from(f), &eq[0]);
                let k = fm.getVariableId(&TNode::from(f), &eq[1]);
                let hasType = fm.getRepSet().hasType(&tn);
                if !hasType {
                    self.getSomeDomainElement(fm, &tn); // to verify the type is initialized
                }
                let nreps = fm.getRepSet().getNumRepresentatives(&tn);
                for i in 0..nreps {
                    let ri = fm.getRepSet().getRepresentative(&tn, i as u32);
                    let r = fm.getRepresentative(&TNode::from(&ri));
                    cond[(j + 1) as usize] = r.clone();
                    cond[(k + 1) as usize] = r;
                    d.addEntry(fm, &self.mkCond(&cond), &self.d_true);
                }
                d.addEntry(fm, &self.mkCondDefault(fm, f), &self.d_false);
            } else {
                d.addEntry(fm, &self.mkCondDefault(fm, f), &Node::null());
            }
        }
    }

    fn doVariableRelation(
        &self,
        fm: &FirstOrderModelFmc,
        f: &Node,
        d: &mut Def,
        dc: &Def,
        v: &Node,
    ) {
        let j = fm.getVariableId(&TNode::from(f), &TNode::from(v)) as usize;
        for i in 0..dc.d_cond.len() {
            let val = dc.d_value[i].clone();
            if val.isNull() {
                d.addEntry(fm, &dc.d_cond[i], &val);
            } else {
                let cj = Node::from(&dc.d_cond[i][j]);
                if cj != val {
                    if FirstOrderModelFmc::isStar(&cj) {
                        let mut cond: Vec<Node> = Vec::new();
                        self.mkCondVec(&dc.d_cond[i], &mut cond);
                        cond[j + 1] = val.clone();
                        d.addEntry(fm, &self.mkCond(&cond), &self.d_true);
                        cond[j + 1] = fm.getStar(&val.getType(None));
                        d.addEntry(fm, &self.mkCond(&cond), &self.d_false);
                    } else {
                        d.addEntry(fm, &dc.d_cond[i], &self.d_false);
                    }
                } else {
                    d.addEntry(fm, &dc.d_cond[i], &self.d_true);
                }
            }
        }
    }

    fn doUninterpretedCompose(
        &self,
        fm: &FirstOrderModelFmc,
        f: &Node,
        d: &mut Def,
        op: &Node,
        dc: &[Def],
    ) {
        let mut cond: Vec<Node> = Vec::new();
        self.mkCondDefaultVec(fm, f, &mut cond);
        let mut val: Vec<Node> = Vec::new();
        let df = fm.d_models.borrow()[op].clone();
        let df = df.borrow();
        self.doUninterpretedCompose_def(fm, f, d, &df, dc, 0, &mut cond, &mut val);
    }

    #[allow(clippy::needless_range_loop, clippy::too_many_arguments)]
    fn doUninterpretedCompose_def(
        &self,
        fm: &FirstOrderModelFmc,
        f: &Node,
        d: &mut Def,
        df: &Def,
        dc: &[Def],
        index: usize,
        cond: &mut Vec<Node>,
        val: &mut Vec<Node>,
    ) {
        if index == dc.len() {
            // we have an entry, now do actual compose
            let mut entries: BTreeMap<i32, Node> = BTreeMap::new();
            self.doUninterpretedCompose2(fm, f, &mut entries, 0, cond, val, &df.d_et);
            if entries.is_empty() {
                d.addEntry(fm, &self.mkCond(cond), &Node::null());
            } else {
                // add them to the definition
                for e in 0..df.d_cond.len() {
                    if let Some(c) = entries.get(&(e as i32)) {
                        d.addEntry(fm, c, &df.d_value[e]);
                    }
                }
            }
        } else {
            for i in 0..dc[index].d_cond.len() {
                if self.isCompat(fm, cond, &dc[index].d_cond[i]) != 0 {
                    let mut new_cond: Vec<Node> = cond.clone();
                    if self.doMeet(fm, &mut new_cond, &dc[index].d_cond[i]) {
                        val.push(dc[index].d_value[i].clone());
                        self.doUninterpretedCompose_def(
                            fm,
                            f,
                            d,
                            df,
                            dc,
                            index + 1,
                            &mut new_cond,
                            val,
                        );
                        val.pop();
                    }
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn doUninterpretedCompose2(
        &self,
        fm: &FirstOrderModelFmc,
        f: &Node,
        entries: &mut BTreeMap<i32, Node>,
        index: usize,
        cond: &mut Vec<Node>,
        val: &[Node],
        curr: &EntryTrie,
    ) {
        if index == val.len() {
            let c = self.mkCond(cond);
            entries.insert(curr.d_data, c);
        } else {
            let mut v = val[index].clone();
            let mut bind_var = false;
            if !v.isNull() && v.getKind() == Kind::BOUND_VARIABLE {
                let j = fm.getVariableId(&TNode::from(f), &TNode::from(&v));
                let cj = (j + 1) as usize;
                if !FirstOrderModelFmc::isStar(&cond[cj]) {
                    v = cond[cj].clone();
                } else {
                    bind_var = true;
                }
            }
            if bind_var {
                let j = fm.getVariableId(&TNode::from(f), &TNode::from(&v));
                let cj = (j + 1) as usize;
                Assert!(FirstOrderModelFmc::isStar(&cond[cj]));
                for (k, ch) in &curr.d_child {
                    cond[cj] = k.clone();
                    self.doUninterpretedCompose2(fm, f, entries, index + 1, cond, val, ch);
                }
                cond[cj] = fm.getStar(&v.getType(None));
            } else if !v.isNull() {
                if let Some(ch) = curr.d_child.get(&v) {
                    self.doUninterpretedCompose2(fm, f, entries, index + 1, cond, val, ch);
                }
                let st = fm.getStar(&v.getType(None));
                if let Some(ch) = curr.d_child.get(&st) {
                    self.doUninterpretedCompose2(fm, f, entries, index + 1, cond, val, ch);
                }
            }
        }
    }

    #[allow(clippy::only_used_in_recursion, clippy::too_many_arguments)]
    fn doInterpretedCompose(
        &self,
        fm: &FirstOrderModelFmc,
        f: &Node,
        d: &mut Def,
        n: &Node,
        dc: &[Def],
        index: usize,
        cond: &mut [Node],
        val: &mut Vec<Node>,
    ) {
        if index == dc.len() {
            let c = self.mkCond(cond);
            let v = self.evaluateInterpreted(n, val);
            d.addEntry(fm, &c, &v);
        } else {
            let vtn = n.getType(None);
            for i in 0..dc[index].d_cond.len() {
                if self.isCompat(fm, cond, &dc[index].d_cond[i]) != 0 {
                    let mut new_cond: Vec<Node> = cond.to_vec();
                    if self.doMeet(fm, &mut new_cond, &dc[index].d_cond[i]) {
                        let mut process = true;
                        if vtn.isBoolean() {
                            // short circuit
                            if (n.getKind() == Kind::OR && dc[index].d_value[i] == self.d_true)
                                || (n.getKind() == Kind::AND
                                    && dc[index].d_value[i] == self.d_false)
                            {
                                let c = self.mkCond(&new_cond);
                                d.addEntry(fm, &c, &dc[index].d_value[i]);
                                process = false;
                            }
                        }
                        if process {
                            val.push(dc[index].d_value[i].clone());
                            self.doInterpretedCompose(
                                fm,
                                f,
                                d,
                                n,
                                dc,
                                index + 1,
                                &mut new_cond,
                                val,
                            );
                            val.pop();
                        }
                    }
                }
            }
        }
    }

    fn isCompat(&self, _fm: &FirstOrderModelFmc, cond: &[Node], c: &Node) -> i32 {
        Assert!(cond.len() == c.getNumChildren() + 1);
        for i in 1..cond.len() {
            let ci = Node::from(&c[i - 1]);
            if cond[i] != ci
                && !FirstOrderModelFmc::isStar(&cond[i])
                && !FirstOrderModelFmc::isStar(&ci)
            {
                return 0;
            }
        }
        1
    }

    fn doMeet(&self, _fm: &FirstOrderModelFmc, cond: &mut [Node], c: &Node) -> bool {
        Assert!(cond.len() == c.getNumChildren() + 1);
        for i in 1..cond.len() {
            let ci = Node::from(&c[i - 1]);
            if cond[i] != ci {
                if FirstOrderModelFmc::isStar(&cond[i]) {
                    cond[i] = ci;
                } else if !FirstOrderModelFmc::isStar(&ci) {
                    return false;
                }
            }
        }
        true
    }

    fn mkCond(&self, cond: &[Node]) -> Node {
        self.base
            .base
            .base
            .nodeManager()
            .mkNode(Kind::APPLY_UF, cond)
    }

    fn mkCondDefault(&self, fm: &FirstOrderModelFmc, f: &Node) -> Node {
        let mut cond: Vec<Node> = Vec::new();
        self.mkCondDefaultVec(fm, f, &mut cond);
        self.mkCond(&cond)
    }

    fn mkCondDefaultVec(&self, fm: &FirstOrderModelFmc, f: &Node, cond: &mut Vec<Node>) {
        // get function symbol for f
        let qc = self
            .d_quant_cond
            .borrow_mut()
            .entry(f.clone())
            .or_insert_with(Node::null)
            .clone();
        cond.push(qc);
        for i in 0..f[0].getNumChildren() {
            let ts = fm.getStar(&f[0][i].getType(None));
            AssertEqual!(ts.getType(None), f[0][i].getType(None));
            cond.push(ts);
        }
    }

    fn mkCondVec(&self, n: &Node, cond: &mut Vec<Node>) {
        cond.push(n.getOperator());
        for i in 0..n.getNumChildren() {
            cond.push(Node::from(&n[i]));
        }
    }

    fn evaluateInterpreted(&self, n: &Node, vals: &[Node]) -> Node {
        if n.getKind() == Kind::EQUAL && !n[0].getType(None).isBoolean() {
            if !vals[0].isNull() && !vals[1].isNull() {
                if vals[0] == vals[1] {
                    self.d_true.clone()
                } else {
                    self.d_false.clone()
                }
            } else {
                Node::null()
            }
        } else if n.getKind() == Kind::ITE {
            if vals[0] == self.d_true {
                vals[1].clone()
            } else if vals[0] == self.d_false {
                vals[2].clone()
            } else if vals[1] == vals[2] {
                vals[1].clone()
            } else {
                Node::null()
            }
        } else if n.getKind() == Kind::AND || n.getKind() == Kind::OR {
            let mut isNull = false;
            for v in vals {
                if (*v == self.d_true && n.getKind() == Kind::OR)
                    || (*v == self.d_false && n.getKind() == Kind::AND)
                {
                    return v.clone();
                } else if v.isNull() {
                    isNull = true;
                }
            }
            if isNull {
                Node::null()
            } else {
                vals[0].clone()
            }
        } else {
            let mut children: Vec<Node> = Vec::new();
            if n.getMetaKind() == metakind::PARAMETERIZED {
                children.push(n.getOperator());
            }
            for v in vals {
                if v.isNull() {
                    return Node::null();
                } else {
                    children.push(v.clone());
                }
            }
            let nc = self
                .base
                .base
                .base
                .nodeManager()
                .mkNode(n.getKind(), &children);
            let nc = self.base.base.base.rewrite(&nc);
            // If the result is not a value, e.g. a wrongly applied selector such as
            // (sel C) where C is a constructor other than the selector's, then its
            // value in the model is not known here. We return null in this case,
            // since otherwise the term would be compared syntactically to values or
            // be looked up in function definitions as if it were a value.
            if !nc.isConst() {
                return Node::null();
            }
            nc
        }
    }

    fn getSomeDomainElement(&self, fm: &FirstOrderModelFmc, tn: &TypeNode) -> Node {
        // eikon: d_rep_ids is left out (see the header).
        fm.getSomeDomainElement(tn)
    }

    pub fn getFunctionValue(&self, fm: &FirstOrderModelFmc, op: &Node, argPrefix: &str) -> Node {
        fm.getFunctionValue(op, argPrefix)
    }

    /// Register quantified formula.
    /// This checks whether q can be handled by model-based instantiation and
    /// initializes the necessary information if so.
    fn registerQuantifiedFormula(&self, q: &Node) {
        if self.d_quant_cond.borrow().contains_key(q) {
            return;
        }
        let nm = self.base.base.base.nodeManager();
        let mut types: Vec<TypeNode> = Vec::new();
        for v in q[0].begin() {
            // eikon: no bound variable has a function type (see the header).
            types.push(v.getType(None));
        }
        let typ = nm.mkFunctionType_args(&types, &nm.booleanType());
        let op = NodeManager::mkDummySkolem("qfmc", &typ, None);
        self.d_quant_cond.borrow_mut().insert(q.clone(), op);
    }
}

impl TheoryEngineModelBuilder for FullModelChecker {
    fn TheoryEngineModelBuilder_data(&self) -> &TheoryEngineModelBuilder_data {
        &self.base.base
    }

    /// process build model
    fn preProcessBuildModel(&self, m: &dyn TheoryModel) -> bool {
        // standard pre-process
        if !self.preProcessBuildModelStd(m) {
            return false;
        }

        self.d_preinitialized_eqc.borrow_mut().clear();
        self.d_preinitialized_types.borrow_mut().clear();
        // traverse equality engine
        let ee = m.getEqualityEngine().expect("the model's equality engine");
        for r in EqClassesIterator::new(&ee) {
            let tr = r.getType(None);
            self.d_preinitialized_eqc.borrow_mut().insert(tr, r);
        }

        // must ensure model basis terms exists in model for each relevant type
        self.d_fm.initialize();
        let ops: Vec<Node> = self.d_fm.d_models.borrow().keys().cloned().collect();
        for op in &ops {
            let tno = op.getType(None);
            for i in 0..tno.getNumChildren() {
                self.preInitializeType(m, &tno.index(i));
            }
        }
        // do not have to introduce terms for sorts of domains of quantified formulas
        // if we are allowed to assume empty sorts
        for i in 0..self.d_fm.getNumAssertedQuantifiers() {
            let q = self.d_fm.getAssertedQuantifier(i, None);
            self.registerQuantifiedFormula(&q);
            // eikon: every quantified formula is handled (see the header).
            // make sure all types are set
            for v in q[0].begin() {
                self.preInitializeType(m, &v.getType(None));
            }
        }
        self.d_initFuncs.set(false);
        true
    }
}

impl QModelBuilder for FullModelChecker {
    fn QModelBuilder_data(&self) -> &QModelBuilder_data {
        &self.base
    }

    /// finish init, which sets the model object
    fn finishInit(&self) {
        let fm: Rc<dyn FirstOrderModel> = self.d_fm.clone();
        *self.base.d_model.borrow_mut() = Some(Rc::downgrade(&fm));
    }

    fn doExhaustiveInstantiation(&self, fm: &dyn FirstOrderModel, f: &Node, effort: i32) -> i32 {
        // ensure that functions are assigned
        self.initializeFunctions(&*fm.getTheoryModel());
        // register the quantifier
        self.registerQuantifiedFormula(f);
        Assert!(!self.base.d_qstate.get().isInConflict());
        // we do not do model-based quantifier instantiation if the option
        // disables it, or if the quantified formula has an unhandled type.
        //
        // eikon: every quantified formula is handled (see the header).
        if !self.optUseModel() {
            return 0;
        }
        // eikon: the model is this builder's (see the header).
        Assert!(std::ptr::addr_eq(
            fm as *const dyn FirstOrderModel,
            Rc::as_ptr(&self.d_fm)
        ));
        let fmfmc: &FirstOrderModelFmc = &self.d_fm;
        let (mbqiMode, fmfBound, stringExp, fmfOneInstPerRound) = {
            let opts = self.base.base.base.options();
            let opts = opts.borrow();
            (
                opts.quantifiers().fmfMbqiMode,
                opts.quantifiers().fmfBound,
                opts.strings().stringExp,
                opts.quantifiers().fmfOneInstPerRound,
            )
        };
        if effort == 0 {
            if mbqiMode == FmfMbqiMode::NONE {
                // just exhaustive instantiate
                let c = self.mkCondDefault(fmfmc, f);
                self.d_quant_models
                    .borrow_mut()
                    .entry(f.clone())
                    .or_default()
                    .addEntry(fmfmc, &c, &self.d_false);
                if !self.exhaustiveInstantiate(fmfmc, f, &c) {
                    return 0;
                }
                return 1;
            }
            // model check the quantifier
            //
            // eikon: the definition is taken out of the map for the check.
            let mut qd = std::mem::take(
                self.d_quant_models
                    .borrow_mut()
                    .entry(f.clone())
                    .or_default(),
            );
            self.doCheck(fmfmc, f, &mut qd, &Node::from(&f[1]));
            self.d_quant_models.borrow_mut().insert(f.clone(), qd);
            let mcond: Vec<Node> = self.d_quant_models.borrow()[f].d_cond.clone();
            Assert!(!mcond.is_empty());

            // consider all entries going to non-true
            let instq = self.base.d_qim.get().getInstantiate();
            for (i, mc) in mcond.iter().enumerate() {
                if self.d_quant_models.borrow()[f].d_value[i] == self.d_true {
                    // already satisfied
                    continue;
                }
                let mut hasStar = false;
                let mut inst: Vec<Node> = Vec::new();
                for j in 0..mc.getNumChildren() {
                    let mcj = Node::from(&mc[j]);
                    if FirstOrderModelFmc::isStar(&mcj) {
                        hasStar = true;
                        inst.push(fmfmc.getModelBasisTerm(&mcj.getType(None)));
                    } else {
                        inst.push(mcj);
                    }
                }
                let mut addInst = true;
                if hasStar {
                    // try obvious (specified by inst)
                    let ev = self.d_quant_models.borrow()[f].evaluate(fmfmc, &inst);
                    if ev == self.d_true {
                        addInst = false;
                    }
                }
                if !addInst {
                    // might try it next effort level
                    self.d_star_insts
                        .borrow_mut()
                        .entry(f.clone())
                        .or_default()
                        .push(i as i32);
                    continue;
                }
                if fmfBound || stringExp {
                    let mut cond: Vec<Node> = vec![self.d_quant_cond.borrow()[f].clone()];
                    cond.extend(inst.iter().cloned());
                    // need to do exhaustive instantiate algorithm to set things properly
                    // (should only add one instance)
                    let c = self.mkCond(&cond);
                    let prevInst = self.base.d_addedLemmas.get();
                    self.exhaustiveInstantiate(fmfmc, f, &c);
                    if self.base.d_addedLemmas.get() == prevInst {
                        self.d_star_insts
                            .borrow_mut()
                            .entry(f.clone())
                            .or_default()
                            .push(i as i32);
                    }
                    continue;
                }
                // just add the instance
                self.base
                    .d_triedLemmas
                    .set(self.base.d_triedLemmas.get() + 1);
                instq.processInstantiationRep(f, &mut inst);
                if instq.addInstantiation(
                    f,
                    &mut inst,
                    InferenceId::QUANTIFIERS_INST_FMF_FMC,
                    None,
                    None,
                ) {
                    self.base
                        .d_addedLemmas
                        .set(self.base.d_addedLemmas.get() + 1);
                    if self.base.d_qstate.get().isInConflict() || fmfOneInstPerRound {
                        break;
                    }
                } else {
                    // might try it next effort level
                    self.d_star_insts
                        .borrow_mut()
                        .entry(f.clone())
                        .or_default()
                        .push(i as i32);
                }
            }
            return 1;
        }
        // Get the list of instantiation regions (described by "star entries" in the
        // definition) that were not tried at the previous effort level. For each
        // of these, we add one instantiation.
        let mcond: Vec<Node> = self
            .d_quant_models
            .borrow_mut()
            .entry(f.clone())
            .or_default()
            .d_cond
            .clone();
        let star_insts: Vec<i32> = self
            .d_star_insts
            .borrow_mut()
            .entry(f.clone())
            .or_default()
            .clone();
        if !star_insts.is_empty() {
            let mut temp = Def::new();
            // simplify the exceptions?
            for &j in star_insts.iter().rev() {
                // get witness for d_star_insts[f][i]
                let j = j as usize;
                let vj = self.d_quant_models.borrow()[f].d_value[j].clone();
                if temp.addEntry(fmfmc, &mcond[j], &vj)
                    && !self.exhaustiveInstantiate(fmfmc, f, &mcond[j])
                {
                    // something went wrong, resort to exhaustive instantiation
                    return 0;
                }
            }
        }
        1
    }
}

/// Representative bound fmc entry
///
/// This bound information corresponds to one
/// entry in a term definition (see terminology in
/// Chapter 5 of Finite Model Finding for
/// Satisfiability Modulo Theories thesis).
/// For example, a term definition for the body
/// of a quantified formula:
///   forall xyz. P( x, y, z )
/// may be:
///   ( 0, 0, 0 ) -> false
///   ( *, 1, 2 ) -> false
///   ( *, *, * ) -> true
/// Indicating that the quantified formula evaluates
/// to false in the current model for x=0, y=0, z=0,
/// or y=1, z=2 for any x, and evaluates to true
/// otherwise.
/// This class is used if we wish
/// to iterate over all values corresponding to one
/// of these entries. For example, for the second entry:
///   (*, 1, 2 )
/// we iterate over all values of x, but only {1}
/// for y and {2} for z.
struct RepBoundFmcEntry {
    base: QRepBoundExt,
    /// the entry for this bound
    d_entry: Node,
}

impl RepBoundFmcEntry {
    fn new(qbi: &Rc<QuantifiersBoundInference>, tr: &TermRegistry, e: &Node) -> Self {
        Self {
            base: QRepBoundExt::new(qbi, tr),
            d_entry: e.clone(),
        }
    }
}

impl RepBoundExt for RepBoundFmcEntry {
    /// set bound
    fn setBound(&self, owner: &Node, i: usize, elements: &mut Vec<Node>) -> RsiEnumType {
        let ei = Node::from(&self.d_entry[i]);
        if !FirstOrderModelFmc::isStar(&ei) {
            // only need to consider the single point
            elements.push(ei);
            return ENUM_DEFAULT;
        }
        self.base.setBound(owner, i, elements)
    }

    fn resetIndex(
        &self,
        rsi: &RepSetIterator<'_>,
        owner: &Node,
        i: usize,
        initial: bool,
        elements: &mut Vec<Node>,
    ) -> bool {
        self.base.resetIndex(rsi, owner, i, initial, elements)
    }

    fn initializeRepresentativesForType(&self, tn: &TypeNode) -> bool {
        self.base.initializeRepresentativesForType(tn)
    }

    fn getVariableOrder(&self, owner: &Node, varOrder: &mut Vec<usize>) -> bool {
        self.base.getVariableOrder(owner, varOrder)
    }
}
