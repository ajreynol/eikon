//! Port of src/theory/quantifiers/cegqi/ceg_instantiator.{h,cpp}.
//!
//! Counterexample-guided quantifier instantiation for a single quantified
//! formula.
//!
//! eikon: the methods take `&self` and what they change is in `Cell`s and
//! `RefCell`s, since the instantiators (`Rc<dyn Instantiator>`) call back
//! into this class from within its own recursion; no borrow is held across
//! such a call, so loops over the equivalence classes, the assertions and
//! the active instantiators run over copies. The overloads are
//! `constructInstantiation` and `constructInstantiation_vinst`,
//! `applySubstitution` and `applySubstitution_vec`,
//! `applySubstitutionToLiteral` and `applySubstitutionToLiteral_vec`, and
//! `isCbqiSort` and `isCbqiSort_visited`. The quantifiers state, inference
//! manager and registries, which the quantifiers engine owns, are `Weak`s.
//!
//! Order: in `constructInstantiation`, the instantiators that post-process
//! the solved form are taken in the order of their addresses, as cvc5's
//! `std::map<Instantiator*, Node>` takes them; the addresses are not those
//! of cvc5, but each post-processing changes only its own variable's
//! substitution, so the order changes only which terms are made first. In
//! `registerCounterexampleLemma`, the symbols of the lemma are taken in the
//! order of a hash set (docs/porting.md, "Hash tables iterate in their own
//! order").
//!
//! `PreprocessElimWitnessNodeConverter` implements the trait
//! ElimWitnessNodeConverter (expr/elim_witness_converter), and holds the
//! valuation it borrows. Safe mode reaches it: a model of a string longer
//! than `--strings-model-max-len` is a witness term
//! (`utils::mkAbstractStringValueForLength`), and ArithInstantiator's
//! model-based projection puts the model value of a bound, such as one on
//! `str.len`, into the substitution it makes.
//!
//! Left out, for what safe mode excludes: floating point in `isCbqiKind`
//! and `isCbqiSort`. Left out, for option values that safe mode
//! never has: `--cegqi-multi-inst` and `--cegqi-all` (both expert, never
//! set) are off, so `isCbqiQuant` has no parameter for the latter. Left
//! out, as only the word-level inversion for bit-vectors reaches them,
//! which `--cegqi-bv` turns on: `markSolved`, and so `isSolvedAssertion` and
//! `d_solved_asserts`, as no assertion is marked solved; `getBoundVariable`,
//! with `d_bound_var` and `d_bound_var_index`; and
//! `hasNestedQuantification`. Left out, as nothing calls them
//! (docs/cvc5-changes.md, "Code that nothing reaches"): `getNumCEAtoms` and
//! `getCEAtom`.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::AssertEqual;
use crate::expr::elim_witness_converter::{
    ElimWitnessNodeConverter, ElimWitnessNodeConverter_data, ElimWitnessNodeConverter_postConvert,
};
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm as expr;
use crate::expr::node_converter::{NodeConverter, NodeConverter_data};
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::proof::proof_generator::ProofGenerator;
use crate::proof::valid_witness_proof_generator::ValidWitnessProofGenerator;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::arith::arith_msum::ArithMSum;
use crate::theory::inference_id::InferenceId;
use crate::theory::inference_manager_buffered::InferenceManagerBuffered;
use crate::theory::kindToTheoryId;
use crate::theory::lemma_property::LemmaProperty;
use crate::theory::quantifiers::cegqi::ceg_arith_instantiator::ArithInstantiator;
use crate::theory::quantifiers::cegqi::ceg_bv_instantiator::{
    BvInstantiator, BvInstantiatorPreprocess,
};
use crate::theory::quantifiers::cegqi::ceg_dt_instantiator::DtInstantiator;
use crate::theory::quantifiers::cegqi::ceg_utils::*;
use crate::theory::quantifiers::cegqi::instantiator::{
    Instantiator, Instantiator_data, InstantiatorPreprocess, ModelValueInstantiator,
};
use crate::theory::quantifiers::cegqi::vts_term_cache::VirtualTermSkolemAttribute;
use crate::theory::quantifiers::quantifiers_attributes::{QAttributes, QuantAttributes};
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_registry::QuantifiersRegistry;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::quantifiers::term_util::TermUtil;
use crate::theory::theory_id::{THEORY_BOOL, THEORY_BV, THEORY_DATATYPES, THEORY_UF, TheoryId};
use crate::theory::theory_state::TheoryState;
use crate::theory::uf::equality_engine_iterator::{EqClassIterator, EqClassesIterator};
use crate::theory::valuation::Valuation;
use crate::util::hash::{HashMap, HashSet};
use crate::util::rational::Rational;

/// Ceg instantiator
///
/// This class manages counterexample-guided quantifier instantiation
/// for a single quantified formula.
///
/// For details on counterexample-guided quantifier instantiation
/// (for linear arithmetic), see Reynolds/King/Kuncak FMSD 2017.
pub struct CegInstantiator {
    base: EnvObj,
    /// The quantified formula of this instantiator
    d_quant: Node,
    /// Reference to the quantifiers state
    d_qstate: Weak<QuantifiersState>,
    /// Reference to the quantifiers inference manager
    d_qim: Weak<QuantifiersInferenceManager>,
    /// Reference to the quantifiers registry
    d_qreg: Weak<QuantifiersRegistry>,
    /// Reference to the term registry
    d_treg: Weak<TermRegistry>,

    //-------------------------------globally cached
    /// cache from nodes to the set of variables it contains
    /// (from the quantified formula we are instantiating).
    d_prog_var: RefCell<HashMap<Node, HashSet<Node>>>,
    /// cache of the set of terms that we have established are
    /// ineligible for instantiation.
    d_inelig: RefCell<HashSet<Node>>,
    //-------------------------------end globally cached

    //-------------------------------cached per round
    /// current assertions per theory
    d_curr_asserts: RefCell<BTreeMap<TheoryId, Vec<Node>>>,
    /// map from representatives to the terms in their equivalence class
    d_curr_eqc: RefCell<BTreeMap<Node, Vec<Node>>>,
    /// map from types to representatives of that type
    d_curr_type_eqc: RefCell<BTreeMap<TypeNode, Vec<Node>>>,
    //-------------------------------end cached per round

    //-------------------------------data per theory
    /// relevant theory ids
    /// A list of theory ids that contain at least one
    /// constraint in the body of the quantified formula we
    /// are processing.
    d_tids: RefCell<Vec<TheoryId>>,
    /// map from theory ids to instantiator preprocessors
    d_tipp: RefCell<BTreeMap<TheoryId, Rc<dyn InstantiatorPreprocess>>>,
    //-------------------------------end data per theory

    //-------------------------------the variables
    /// the variables we are instantiating
    ///
    /// This is a superset of the variables for the instantiations we are
    /// generating and sending on the output channel of this class.
    d_vars: RefCell<Vec<Node>>,
    /// set form of d_vars
    d_vars_set: RefCell<HashSet<Node>>,
    /// index of variables reported in instantiation
    d_var_order_index: RefCell<Vec<usize>>,
    /// number of input variables
    ///
    /// These are the variables, in order, for the instantiations we are
    /// generating and sending on the output channel of this class.
    d_input_vars: RefCell<Vec<Node>>,
    //-------------------------------the variables

    //-------------------------------quantified formula info
    /// are we processing a nested quantified formula?
    d_is_nested_quant: Cell<bool>,
    /// the atoms of the CE lemma
    d_ce_atoms: RefCell<Vec<Node>>,
    //-------------------------------end quantified formula info

    //-------------------------------current state
    /// the current effort level of the instantiator
    /// This indicates the effort Instantiator objects
    /// will put into the terms they return.
    d_effort: Cell<CegInstEffort>,
    /// for each variable, the instantiator used for that variable
    d_active_instantiators: RefCell<BTreeMap<Node, Rc<dyn Instantiator>>>,
    /// map from variables to the index in the prefix of the quantified
    /// formula we are processing.
    d_curr_index: RefCell<BTreeMap<Node, usize>>,
    /// map from variables to the phase in which we instantiated them
    d_curr_iphase: RefCell<BTreeMap<Node, CegInstPhase>>,
    /// cache of current substitutions tried between activate/deactivate
    d_curr_subs_proc: RefCell<BTreeMap<Node, BTreeMap<Node, BTreeMap<Node, bool>>>>,
    /// stack of temporary variables we are solving for,
    /// e.g. subfields of datatypes.
    d_stack_vars: RefCell<Vec<Node>>,
    //-------------------------------end current state
    /// map from variables to their instantiators
    d_instantiator: RefCell<BTreeMap<Node, Rc<dyn Instantiator>>>,
    /// A proof generator for witness terms.
    d_vwpg: Option<Rc<ValidWitnessProofGenerator>>,
}

impl CegInstantiator {
    /// The instantiator will be constructing instantiations for quantified
    /// formula q, parent is the owner of this object.
    pub fn new(
        env: &Rc<Env>,
        q: &Node,
        qs: &Weak<QuantifiersState>,
        qim: &Weak<QuantifiersInferenceManager>,
        qr: &Weak<QuantifiersRegistry>,
        tr: &Weak<TermRegistry>,
    ) -> Self {
        let mut d_vwpg = None;
        if env.isTheoryProofProducing() {
            d_vwpg = Some(Rc::new(ValidWitnessProofGenerator::new(env)));
        }
        Self {
            base: EnvObj::new(env),
            d_quant: q.clone(),
            d_qstate: qs.clone(),
            d_qim: qim.clone(),
            d_qreg: qr.clone(),
            d_treg: tr.clone(),
            d_prog_var: RefCell::new(HashMap::default()),
            d_inelig: RefCell::new(HashSet::default()),
            d_curr_asserts: RefCell::new(BTreeMap::new()),
            d_curr_eqc: RefCell::new(BTreeMap::new()),
            d_curr_type_eqc: RefCell::new(BTreeMap::new()),
            d_tids: RefCell::new(Vec::new()),
            d_tipp: RefCell::new(BTreeMap::new()),
            d_vars: RefCell::new(Vec::new()),
            d_vars_set: RefCell::new(HashSet::default()),
            d_var_order_index: RefCell::new(Vec::new()),
            d_input_vars: RefCell::new(Vec::new()),
            d_is_nested_quant: Cell::new(false),
            d_ce_atoms: RefCell::new(Vec::new()),
            d_effort: Cell::new(CEG_INST_EFFORT_NONE),
            d_active_instantiators: RefCell::new(BTreeMap::new()),
            d_curr_index: RefCell::new(BTreeMap::new()),
            d_curr_iphase: RefCell::new(BTreeMap::new()),
            d_curr_subs_proc: RefCell::new(BTreeMap::new()),
            d_stack_vars: RefCell::new(Vec::new()),
            d_instantiator: RefCell::new(BTreeMap::new()),
            d_vwpg,
        }
    }

    fn env(&self) -> Rc<Env> {
        self.base.env()
    }

    fn nodeManager(&self) -> Rc<NodeManager> {
        self.base.nodeManager()
    }

    fn rewrite(&self, n: &Node) -> Node {
        self.base.rewrite(&TNode::from(n))
    }

    fn qstate(&self) -> Rc<QuantifiersState> {
        self.d_qstate.upgrade().expect("the quantifiers state")
    }

    fn qim(&self) -> Rc<QuantifiersInferenceManager> {
        self.d_qim
            .upgrade()
            .expect("the quantifiers inference manager")
    }

    fn qreg(&self) -> Rc<QuantifiersRegistry> {
        self.d_qreg.upgrade().expect("the quantifiers registry")
    }

    fn treg(&self) -> Rc<TermRegistry> {
        self.d_treg.upgrade().expect("the term registry")
    }

    /// eikon: `d_prog_var[n]` of cvc5, which inserts an empty set.
    fn progVars(&self, n: &Node) -> HashSet<Node> {
        self.d_prog_var
            .borrow_mut()
            .entry(n.clone())
            .or_default()
            .clone()
    }

    /// eikon: `d_prog_var[n].find(v) != d_prog_var[n].end()`.
    fn progVarsHas(&self, n: &Node, v: &Node) -> bool {
        self.d_prog_var
            .borrow_mut()
            .entry(n.clone())
            .or_default()
            .contains(v)
    }

    /// eikon: `d_prog_var[n].empty()`.
    fn progVarsEmpty(&self, n: &Node) -> bool {
        self.d_prog_var
            .borrow_mut()
            .entry(n.clone())
            .or_default()
            .is_empty()
    }

    /// ensures n is in d_prog_var and d_inelig.
    fn computeProgVars(&self, n: &Node) {
        if !self.d_prog_var.borrow().contains_key(n) {
            self.d_prog_var
                .borrow_mut()
                .insert(n.clone(), HashSet::default());
            let k = n.getKind();
            if k == Kind::WITNESS {
                Assert!(!self.d_prog_var.borrow().contains_key(&Node::from(&n[0][0])));
                // ignore the bound variable
                self.d_prog_var
                    .borrow_mut()
                    .insert(Node::from(&n[0][0]), HashSet::default());
            }
            if self.d_vars_set.borrow().contains(n) {
                self.d_prog_var
                    .borrow_mut()
                    .get_mut(n)
                    .expect("inserted above")
                    .insert(n.clone());
            } else if !self.isEligibleForInstantiation(n) {
                self.d_inelig.borrow_mut().insert(n.clone());
                return;
            }
            let isClosure = n.isClosure();
            for i in 0..n.getNumChildren() {
                if isClosure && i != 1 {
                    // ignore the bound variable list and annotation
                    continue;
                }
                let ni = Node::from(&n[i]);
                self.computeProgVars(&ni);
                if self.d_inelig.borrow().contains(&ni) {
                    self.d_inelig.borrow_mut().insert(n.clone());
                }
                // all variables in child are contained in this
                let cvars = self.progVars(&ni);
                self.d_prog_var
                    .borrow_mut()
                    .entry(n.clone())
                    .or_default()
                    .extend(cvars);
            }
            // selectors applied to program variables are also variables
            if k == Kind::APPLY_SELECTOR && self.progVarsHas(n, &Node::from(&n[0])) {
                self.d_prog_var
                    .borrow_mut()
                    .entry(n.clone())
                    .or_default()
                    .insert(n.clone());
            }
            if k == Kind::WITNESS {
                self.d_prog_var.borrow_mut().remove(&Node::from(&n[0][0]));
            }
        }
    }

    /// is n a term that is eligible for instantiation?
    pub fn isEligible(&self, n: &Node) -> bool {
        // compute d_subs_fv, which program variables are contained in n, and
        // determines if eligible
        self.computeProgVars(n);
        !self.d_inelig.borrow().contains(n)
    }

    //------------------------------------ static queries
    /// Is k a kind for which counterexample-guided instantiation is possible?
    ///
    /// If this method returns CEG_UNHANDLED, then we prohibit cegqi for terms
    /// involving this kind. If this method returns CEG_HANDLED, our approaches
    /// for cegqi fully handle the kind.
    ///
    /// This typically corresponds to kinds that correspond to operators that
    /// have total interpretations and are a part of the signature of
    /// satisfaction complete theories (see Reynolds et al., CAV 2015).
    pub fn isCbqiKind(k: Kind) -> CegHandledStatus {
        if TermUtil::isBoolConnective(k)
            || k == Kind::ADD
            || k == Kind::GEQ
            || k == Kind::EQUAL
            || k == Kind::MULT
            || k == Kind::NONLINEAR_MULT
            || k == Kind::DIVISION
            || k == Kind::DIVISION_TOTAL
            || k == Kind::INTS_DIVISION
            || k == Kind::INTS_DIVISION_TOTAL
            || k == Kind::INTS_MODULUS
            || k == Kind::INTS_MODULUS_TOTAL
            || k == Kind::TO_INTEGER
            || k == Kind::IS_INTEGER
            || k == Kind::TO_REAL
            || k == Kind::ABS
        {
            return CEG_HANDLED;
        }

        // CBQI typically works for satisfaction-complete theories
        // eikon: floating point is left out (see the header).
        let t = kindToTheoryId(k);
        if t == THEORY_BV || t == THEORY_DATATYPES || t == THEORY_BOOL {
            return CEG_HANDLED;
        }
        CEG_UNHANDLED
    }

    /// is cbqi term?
    ///
    /// This method returns whether the term is handled by cegqi techniques,
    /// i.e. whether all subterms of n have kinds that can be handled by
    /// cegqi.
    pub fn isCbqiTerm(n: &Node) -> CegHandledStatus {
        let mut ret = CEG_HANDLED;
        let mut visited: HashSet<TNode> = HashSet::default();
        let mut visit: Vec<TNode> = vec![TNode::from(n)];
        while let Some(cur) = visit.pop() {
            if !visited.contains(&cur) {
                visited.insert(cur.clone());
                if cur.getKind() != Kind::BOUND_VARIABLE && expr::hasBoundVar(&cur) {
                    if cur.getKind() == Kind::FORALL || cur.getKind() == Kind::WITNESS {
                        visit.push(cur[1].clone());
                    } else {
                        let curr = Self::isCbqiKind(cur.getKind());
                        if curr < ret {
                            ret = curr;
                            if curr == CEG_UNHANDLED {
                                return CEG_UNHANDLED;
                            }
                        }
                        for nc in cur.begin() {
                            visit.push(nc.clone());
                        }
                    }
                }
            }
        }
        ret
    }

    /// is cbqi sort?
    ///
    /// This method returns whether the type tn is handled by cegqi
    /// techniques. If the result is CEG_HANDLED_UNCONDITIONAL, then this
    /// indicates that a variable of this type is handled regardless of the
    /// formula it appears in.
    pub fn isCbqiSort(tn: &TypeNode) -> CegHandledStatus {
        let mut visited: BTreeMap<TypeNode, CegHandledStatus> = BTreeMap::new();
        Self::isCbqiSort_visited(tn, &mut visited)
    }

    /// is cbqi sort
    ///
    /// Helper function for isCbqiSort. This function recurses over the
    /// structure of the type tn, where visited stores the types we have
    /// visited.
    fn isCbqiSort_visited(
        tn: &TypeNode,
        visited: &mut BTreeMap<TypeNode, CegHandledStatus>,
    ) -> CegHandledStatus {
        if let Some(r) = visited.get(tn) {
            return *r;
        }
        let mut ret = CEG_UNHANDLED;
        // eikon: floating point is left out (see the header).
        if tn.isRealOrInt() || tn.isBoolean() || tn.isBitVector() {
            ret = CEG_HANDLED;
        } else if tn.isDatatype() {
            // recursive calls to this datatype are handlable
            visited.insert(tn.clone(), CEG_HANDLED);
            // we initialize to handled, we remain handled as long as all
            // subfields of this datatype are not unhandled.
            ret = CEG_HANDLED;
            let dt = tn.getDType();
            for i in 0..dt.getNumConstructors() {
                // get the constructor type
                let consType = if dt.isParametric() {
                    // if parametric, must instantiate the argument types
                    dt.index(i).getInstantiatedConstructorType(tn)
                } else {
                    dt.index(i).getConstructor().getType(None)
                };
                for crange in consType.begin() {
                    let cret = Self::isCbqiSort_visited(&crange, visited);
                    if cret == CEG_UNHANDLED {
                        visited.insert(tn.clone(), CEG_UNHANDLED);
                        return CEG_UNHANDLED;
                    } else if cret < ret {
                        ret = cret;
                    }
                }
            }
        }
        // sets, arrays, functions and others are not supported
        visited.insert(tn.clone(), ret);
        ret
    }

    /// is cbqi quantifier prefix
    ///
    /// This returns the minimum value of the above method for a bound
    /// variable in the prefix of quantified formula q.
    pub fn isCbqiQuantPrefix(q: &Node) -> CegHandledStatus {
        let mut hmin = CEG_HANDLED_UNCONDITIONAL;
        for v in q[0].begin() {
            let tn = v.getType(None);
            let handled = Self::isCbqiSort(&tn);
            if handled == CEG_UNHANDLED {
                return CEG_UNHANDLED;
            } else if handled < hmin {
                hmin = handled;
            }
        }
        hmin
    }

    /// is cbqi quantified formula
    ///
    /// This returns whether quantified formula q can and should be handled by
    /// counterexample-guided instantiation. If this function returns
    /// a status CEG_HANDLED or above, then q is fully handled by
    /// counterexample guided quantifier instantiation and need not be
    /// processed by any other strategy for quantifiers (e.g. E-matching).
    /// Otherwise, if this function returns CEG_PARTIALLY_HANDLED, then it may
    /// be worthwhile to handle the quantified formula using cegqi, however
    /// other strategies should also be tried.
    ///
    /// eikon: cvc5's parameter `cegqiAll`, the value of `--cegqi-all`, is
    /// left out (see the header).
    pub fn isCbqiQuant(q: &Node) -> CegHandledStatus {
        Assert!(q.getKind() == Kind::FORALL);
        // compute attributes
        let mut qa = QAttributes::default();
        QuantAttributes::computeQuantAttributes(q, &mut qa);
        if qa.d_quant_elim {
            return CEG_HANDLED;
        }
        if qa.d_sygus {
            return CEG_UNHANDLED;
        }
        Assert!(!qa.d_quant_elim_partial);
        // if has an instantiation pattern, don't do it
        if q.getNumChildren() == 3 {
            for pat in q[2].begin() {
                if pat.getKind() == Kind::INST_PATTERN {
                    return CEG_UNHANDLED;
                }
            }
        }
        let mut ret = CEG_HANDLED;
        // if quantifier has a non-handled variable, then do not use cbqi
        let ncbqiv = Self::isCbqiQuantPrefix(q);
        if ncbqiv == CEG_UNHANDLED {
            // unhandled variable type
            ret = CEG_UNHANDLED;
        } else {
            let cbqit = Self::isCbqiTerm(q);
            if cbqit == CEG_UNHANDLED {
                if ncbqiv == CEG_HANDLED_UNCONDITIONAL {
                    // all variables are fully handled, this implies this will be
                    // handlable regardless of body (e.g. for EPR)
                    //  so, try but not exclusively
                    ret = CEG_PARTIALLY_HANDLED;
                } else {
                    // cannot be handled
                    ret = CEG_UNHANDLED;
                }
            } else if cbqit == CEG_PARTIALLY_HANDLED {
                ret = CEG_PARTIALLY_HANDLED;
            }
        }
        ret
    }
    //------------------------------------ end static queries

    /// does n have variable pv?
    pub fn hasVariable(&self, n: &Node, pv: &Node) -> bool {
        self.computeProgVars(n);
        self.progVarsHas(n, pv)
    }

    /// activate instantiation variable v at index
    ///
    /// This is called when variable (inst constant) v is activated
    /// for the quantified formula we are processing.
    /// This method initializes the instantiator class for
    /// that variable if necessary, where this class is
    /// determined by the type of v. It also initializes
    /// the cache of values we have tried substituting for v
    /// (in d_curr_subs_proc), and stores its index.
    fn activateInstantiationVariable(&self, v: &Node, index: usize) {
        if !self.d_instantiator.borrow().contains_key(v) {
            let tn = v.getType(None);
            let env = self.env();
            let vinst: Rc<dyn Instantiator> = if tn.isRealOrInt() {
                let vtc = self.treg().getVtsTermCache();
                Rc::new(ArithInstantiator::new(&env, &tn, &vtc))
            } else if tn.isDatatype() {
                Rc::new(DtInstantiator::new(&env, &tn))
            } else if tn.isBitVector() {
                // eikon: the inverter is null, as `--cegqi-bv` is off (see
                // ceg_bv_instantiator.rs).
                Rc::new(BvInstantiator::new(&env, &tn))
            } else if tn.isBoolean() {
                Rc::new(ModelValueInstantiator::new(&env, &tn))
            } else {
                // default
                Rc::new(Instantiator_data::new(&env, &tn))
            };
            self.d_instantiator.borrow_mut().insert(v.clone(), vinst);
        }
        self.d_curr_subs_proc
            .borrow_mut()
            .entry(v.clone())
            .or_default()
            .clear();
        self.d_curr_index.borrow_mut().insert(v.clone(), index);
        self.d_curr_iphase
            .borrow_mut()
            .insert(v.clone(), CEG_INST_PHASE_NONE);
    }

    /// deactivate instantiation variable
    ///
    /// This is called when variable (inst constant) v is deactivated
    /// for the quantified formula we are processing.
    fn deactivateInstantiationVariable(&self, v: &Node) {
        self.d_curr_subs_proc.borrow_mut().remove(v);
        self.d_curr_index.borrow_mut().remove(v);
        self.d_curr_iphase.borrow_mut().remove(v);
    }

    /// Have we tried an instantiation for v after the last call to
    /// activateInstantiationVariable.
    fn hasTriedInstantiation(&self, v: &Node) -> bool {
        !self
            .d_curr_subs_proc
            .borrow_mut()
            .entry(v.clone())
            .or_default()
            .is_empty()
    }

    /// registers all theory ids associated with type tn
    ///
    /// This recursively calls registerTheoryId for typeOf(tn') for
    /// all parameters and datatype subfields of type tn.
    /// visited stores the types we have already visited.
    fn registerTheoryIds(&self, tn: &TypeNode, visited: &mut BTreeMap<TypeNode, bool>) {
        if !visited.contains_key(tn) {
            visited.insert(tn.clone(), true);
            let tid = self.env().theoryOf(tn);
            self.registerTheoryId(tid);
            if tn.isDatatype() {
                let dt = tn.getDType();
                for i in 0..dt.getNumConstructors() {
                    let c = dt.index(i);
                    for j in 0..c.getNumArgs() {
                        self.registerTheoryIds(&c.getArgType(j), visited);
                    }
                }
            }
        }
    }

    /// register theory id tid
    ///
    /// This is called when the quantified formula we are processing
    /// with this class involves theory tid. In this case, we will
    /// construct instantiations based on the assertion list of this theory.
    fn registerTheoryId(&self, tid: TheoryId) {
        if !self.d_tids.borrow().contains(&tid) {
            // setup any theory-specific preprocessors here
            if tid == THEORY_BV {
                let pp: Rc<dyn InstantiatorPreprocess> = Rc::new(BvInstantiatorPreprocess::new());
                self.d_tipp.borrow_mut().insert(tid, pp);
            }
            self.d_tids.borrow_mut().push(tid);
        }
    }

    /// register variable
    fn registerVariable(&self, v: &Node) {
        Assert!(!self.d_vars.borrow().contains(v));
        self.d_vars.borrow_mut().push(v.clone());
        self.d_vars_set.borrow_mut().insert(v.clone());
        let vtn = v.getType(None);
        // collect relevant theories for this variable
        let mut visited: BTreeMap<TypeNode, bool> = BTreeMap::new();
        self.registerTheoryIds(&vtn, &mut visited);
    }

    /// construct instantiation
    ///
    /// This method attempts to find a term for the i^th variable in d_vars to
    /// include in the current instantiation, given by sf.
    ///
    /// It returns true if a successful call to the output channel's
    /// doAddInstantiation was made.
    fn constructInstantiation(&self, sf: &mut SolvedForm, i: usize) -> bool {
        let nvars = self.d_vars.borrow().len();
        if i == nvars {
            // solved for all variables, now construct instantiation
            let mut needsPostprocess = sf.d_vars.len() > self.d_input_vars.borrow().len()
                || !self.d_var_order_index.borrow().is_empty();
            // eikon: keyed by the address of the instantiator, as cvc5's
            // std::map<Instantiator*, Node> (see the header).
            let mut pp_inst_to_var: BTreeMap<usize, (Rc<dyn Instantiator>, Node)> = BTreeMap::new();
            let active: Vec<(Node, Rc<dyn Instantiator>)> = self
                .d_active_instantiators
                .borrow()
                .iter()
                .map(|(v, i)| (v.clone(), i.clone()))
                .collect();
            for (v, inst) in &active {
                if inst.needsPostProcessInstantiationForVariable(self, sf, v, self.d_effort.get()) {
                    needsPostprocess = true;
                    let addr = Rc::as_ptr(inst) as *const () as usize;
                    pp_inst_to_var.insert(addr, (inst.clone(), v.clone()));
                }
            }
            if needsPostprocess {
                // must make copy so that backtracking reverts sf
                let mut sf_tmp = sf.clone();
                let mut postProcessSuccess = true;
                for (inst, v) in pp_inst_to_var.values() {
                    if !inst.postProcessInstantiationForVariable(
                        self,
                        &mut sf_tmp,
                        v,
                        self.d_effort.get(),
                    ) {
                        postProcessSuccess = false;
                        break;
                    }
                }
                if postProcessSuccess {
                    let vars = sf_tmp.d_vars.clone();
                    let mut subs = sf_tmp.d_subs.clone();
                    self.doAddInstantiation(&vars, &mut subs)
                } else {
                    false
                }
            } else {
                let vars = sf.d_vars.clone();
                let mut subs = sf.d_subs.clone();
                self.doAddInstantiation(&vars, &mut subs)
            }
        } else {
            let mut is_sv = false;
            let pv: Node;
            let stack_top = self.d_stack_vars.borrow_mut().pop();
            match stack_top {
                None => {
                    pv = self.d_vars.borrow()[i].clone();
                }
                Some(sv) => {
                    pv = sv;
                    is_sv = true;
                }
            }
            self.activateInstantiationVariable(&pv, i);

            // get the instantiator object
            Assert!(self.d_instantiator.borrow().contains_key(&pv));
            let vinst = self
                .d_instantiator
                .borrow()
                .get(&pv)
                .cloned()
                .expect("an instantiator for the variable");
            self.d_active_instantiators
                .borrow_mut()
                .insert(pv.clone(), vinst.clone());
            vinst.reset(self, sf, &pv, self.d_effort.get());
            // if d_effort is full, we must choose at least one model value
            if (i + 1) < nvars || self.d_effort.get() != CEG_INST_EFFORT_FULL {
                // First, try to construct an instantiation term for pv based on
                // equality and theory-specific instantiation techniques.
                if self.constructInstantiation_vinst(sf, &vinst, &pv) {
                    return true;
                }
            }
            // If the above call fails, resort to using value in model. We do
            // so if:
            // (A) we are doing quantifier elimination for this quantified
            // formula, or
            // (B) all of the following hold:
            // - we have yet to try an instantiation this round (or we are
            //   trying multiple instantiations, indicated by
            //   options::cegqiMultiInst),
            // - the instantiator uses model values at this effort or
            //   if we are solving for a subfield of a datatype (is_sv), and
            // - the instantiator allows model values.
            // Furthermore, we only permit the value if it is constant, since
            // the model may contain internal-only expressions, e.g. RANs.
            // eikon: --cegqi-multi-inst is off (see the header).
            let isQElim = self.qreg().getQuantAttributes().isQuantElim(&self.d_quant);
            if isQElim
                || (!self.hasTriedInstantiation(&pv)
                    && (vinst.useModelValue(self, sf, &pv, self.d_effort.get()) || is_sv)
                    && vinst.allowModelValue(self, sf, &pv, self.d_effort.get()))
            {
                let mv = self.getModelValue(&pv);
                if mv.isConst() {
                    let mut pv_prop_m = TermProperties::new();
                    self.d_curr_iphase
                        .borrow_mut()
                        .insert(pv.clone(), CEG_INST_PHASE_MVALUE);
                    let prev = self.d_effort.get();
                    if self.d_effort.get() < CEG_INST_EFFORT_STANDARD_MV {
                        // update the effort level to indicate we have used a model
                        // value
                        self.d_effort.set(CEG_INST_EFFORT_STANDARD_MV);
                    }
                    if self.constructInstantiationInc(&pv, &mv, &mut pv_prop_m, sf, None) {
                        return true;
                    }
                    self.d_effort.set(prev);
                }
            }

            if is_sv {
                self.d_stack_vars.borrow_mut().push(pv.clone());
            }
            self.d_active_instantiators.borrow_mut().remove(&pv);
            self.deactivateInstantiationVariable(&pv);
            false
        }
    }

    /// construct instantiation
    ///
    /// Helper method for the above method. This method attempts to find a
    /// term for variable pv to include in the current instantiation, given by
    /// sf based on equality and theory-specific instantiation techniques. The
    /// latter is managed by the instantiator object vinst. Prior to calling
    /// this method, the variable pv has been activated by a call to
    /// activateInstantiationVariable.
    fn constructInstantiation_vinst(
        &self,
        sf: &mut SolvedForm,
        vinst: &Rc<dyn Instantiator>,
        pv: &Node,
    ) -> bool {
        let pvtn = pv.getType(None);
        let mut pvr = pv.clone();
        let ee = self
            .qstate()
            .getEqualityEngine()
            .expect("an equality engine");
        if ee.hasTerm(&TNode::from(pv)) {
            pvr = Node::from(&ee.getRepresentative(&TNode::from(pv)));
        }
        let _pv_value = self.getModelValue(pv);

        //[1] easy case : pv is in the equivalence class as another term not
        // containing pv
        if vinst.hasProcessEqualTerm(self, sf, pv, self.d_effort.get()) {
            self.d_curr_iphase
                .borrow_mut()
                .insert(pv.clone(), CEG_INST_PHASE_EQC);
            let it_eqc = self.d_curr_eqc.borrow().get(&pvr).cloned();
            if let Some(eqc) = it_eqc {
                for n in &eqc {
                    if n != pv {
                        // must be an eligible term
                        if self.isEligible(n) {
                            let ns: Node;
                            // coefficient of pv in the equality we solve (null is 1)
                            let mut pv_prop = TermProperties::new();
                            let mut proc = false;
                            if !self.progVarsEmpty(n) {
                                ns =
                                    self.applySubstitution(&pvtn, n, sf, &mut pv_prop, Some(false));
                                if !ns.isNull() {
                                    self.computeProgVars(&ns);
                                    // substituted version must be new and cannot contain pv
                                    proc = !self.progVarsHas(&ns, pv);
                                }
                            } else {
                                ns = n.clone();
                                proc = true;
                            }
                            if proc {
                                if vinst.processEqualTerm(
                                    self,
                                    sf,
                                    pv,
                                    &mut pv_prop,
                                    &ns,
                                    self.d_effort.get(),
                                ) {
                                    return true;
                                } else if self.hasTriedInstantiation(pv) {
                                    // eikon: --cegqi-multi-inst is off (see
                                    // the header).
                                    return false;
                                }
                                // Do not consider more than one equal term,
                                // this helps non-monotonic strategies that may encounter
                                // duplicate instantiations.
                                break;
                            }
                        }
                    }
                }
                if vinst.processEqualTerms(self, sf, pv, &eqc, self.d_effort.get()) {
                    return true;
                } else if self.hasTriedInstantiation(pv) {
                    return false;
                }
            }
        }

        //[2] : we can solve an equality for pv
        // iterate over equivalence classes to find cases where we can solve for
        // the variable
        if vinst.hasProcessEquality(self, sf, pv, self.d_effort.get()) {
            self.d_curr_iphase
                .borrow_mut()
                .insert(pv.clone(), CEG_INST_PHASE_EQUAL);
            let cteqc: Vec<Node> = self
                .d_curr_type_eqc
                .borrow_mut()
                .entry(pvtn.clone())
                .or_default()
                .clone();

            for r in &cteqc {
                let mut lhs: Vec<Node> = Vec::new();
                let mut lhs_v: Vec<bool> = Vec::new();
                let mut lhs_prop: Vec<TermProperties> = Vec::new();
                let reqc = self.d_curr_eqc.borrow().get(r).cloned();
                Assert!(reqc.is_some());
                let reqc = reqc.unwrap_or_default();
                for n in &reqc {
                    // must be an eligible term
                    if self.isEligible(n) {
                        let ns: Node;
                        let mut pv_prop = TermProperties::new();
                        if !self.progVarsEmpty(n) {
                            ns = self.applySubstitution(&pvtn, n, sf, &mut pv_prop, None);
                            if !ns.isNull() {
                                self.computeProgVars(&ns);
                            }
                        } else {
                            ns = n.clone();
                        }
                        if !ns.isNull() {
                            let hasVar = self.progVarsHas(&ns, pv);
                            let mut term_props: Vec<TermProperties> = vec![pv_prop.clone()];
                            let mut terms: Vec<Node> = vec![ns.clone()];
                            for j in 0..lhs.len() {
                                // if this term or the another has pv in it, try to solve for it
                                if hasVar || lhs_v[j] {
                                    term_props.push(lhs_prop[j].clone());
                                    terms.push(lhs[j].clone());
                                    if vinst.processEquality(
                                        self,
                                        sf,
                                        pv,
                                        &mut term_props,
                                        &mut terms,
                                        self.d_effort.get(),
                                    ) {
                                        return true;
                                    } else if self.hasTriedInstantiation(pv) {
                                        return false;
                                    }
                                    term_props.pop();
                                    terms.pop();
                                }
                            }
                            lhs.push(ns);
                            lhs_v.push(hasVar);
                            lhs_prop.push(pv_prop);
                        }
                    }
                }
            }
        }
        //[3] directly look at assertions
        if !vinst.hasProcessAssertion(self, sf, pv, self.d_effort.get()) {
            return false;
        }
        self.d_curr_iphase
            .borrow_mut()
            .insert(pv.clone(), CEG_INST_PHASE_ASSERTION);
        let mut lits: HashSet<Node> = HashSet::default();
        for r in 0..2 {
            let tid = if r == 0 {
                self.env().theoryOf(&pvtn)
            } else {
                THEORY_UF
            };
            let ita = self.d_curr_asserts.borrow().get(&tid).cloned();
            if let Some(asserts) = ita {
                for lit in &asserts {
                    if !lits.contains(lit) {
                        lits.insert(lit.clone());
                        // eikon: no assertion is marked solved (see the
                        // header).
                        let plit =
                            vinst.hasProcessAssertion_lit(self, sf, pv, lit, self.d_effort.get());
                        if !plit.isNull() {
                            // apply substitutions
                            let slit = self.applySubstitutionToLiteral(&plit, sf);
                            if !slit.isNull() {
                                // check if contains pv
                                if self.hasVariable(&slit, pv) {
                                    if vinst.processAssertion(
                                        self,
                                        sf,
                                        pv,
                                        &slit,
                                        lit,
                                        self.d_effort.get(),
                                    ) {
                                        return true;
                                    } else if self.hasTriedInstantiation(pv) {
                                        return false;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        if vinst.processAssertions(self, sf, pv, self.d_effort.get()) {
            return true;
        }
        false
    }

    //------------------------------interface for instantiators
    /// push stack variable
    /// This adds a new variable to solve for in the stack
    /// of variables we are processing. This stack is only
    /// used for datatypes, where e.g. the DtInstantiator
    /// solving for a list x may push the stack "variables"
    /// head(x) and tail(x).
    pub fn pushStackVariable(&self, v: &Node) {
        self.d_stack_vars.borrow_mut().push(v.clone());
    }

    /// pop stack variable
    pub fn popStackVariable(&self) {
        Assert!(!self.d_stack_vars.borrow().is_empty());
        self.d_stack_vars.borrow_mut().pop();
    }

    /// construct instantiation increment
    ///
    /// Adds the substitution { pv_prop.getModifiedTerm(pv) -> n } to the
    /// current instantiation, specified by sf.
    ///
    /// This function returns true if a call to
    /// Instantiate::addInstantiation(...)
    /// was successfully made in a recursive call.
    ///
    /// The solved form sf is reverted to its original state if
    ///   this function returns false, or
    ///   revertOnSuccess is true and this function returns true.
    pub fn constructInstantiationInc(
        &self,
        pv: &Node,
        n: &Node,
        pv_prop: &mut TermProperties,
        sf: &mut SolvedForm,
        revertOnSuccess: Option<bool>,
    ) -> bool {
        let revertOnSuccess = revertOnSuccess.unwrap_or(false);
        AssertEqual!(n.getType(None), pv.getType(None));
        let cnode = pv_prop.getCacheNode();
        let tried = self
            .d_curr_subs_proc
            .borrow_mut()
            .entry(pv.clone())
            .or_default()
            .entry(n.clone())
            .or_default()
            .contains_key(&cnode);
        if !tried {
            self.d_curr_subs_proc
                .borrow_mut()
                .entry(pv.clone())
                .or_default()
                .entry(n.clone())
                .or_default()
                .insert(cnode, true);
            // must ensure variables have been computed for n
            self.computeProgVars(n);
            Assert!(!self.d_inelig.borrow().contains(n));

            // substitute into previous substitutions, when applicable
            let a_var: Vec<Node> = vec![pv.clone()];
            let a_subs: Vec<Node> = vec![n.clone()];
            let a_prop: Vec<TermProperties> = vec![pv_prop.clone()];
            let mut a_non_basic: Vec<Node> = Vec::new();
            if !pv_prop.isBasic() {
                a_non_basic.push(pv.clone());
            }
            let mut success = true;
            let mut prev_subs: BTreeMap<usize, Node> = BTreeMap::new();
            let mut prev_prop: BTreeMap<usize, TermProperties> = BTreeMap::new();
            let mut new_non_basic: Vec<Node> = Vec::new();
            for j in 0..sf.d_subs.len() {
                Assert!(self.d_prog_var.borrow().contains_key(&sf.d_subs[j]));
                if self.progVarsHas(&sf.d_subs[j], pv) {
                    prev_subs.insert(j, sf.d_subs[j].clone());
                    let mut a_pv_prop = TermProperties::new();
                    let new_subs = self.applySubstitution_vec(
                        &sf.d_vars[j].getType(None),
                        &sf.d_subs[j],
                        &a_var,
                        &a_subs,
                        &a_prop,
                        &a_non_basic,
                        &mut a_pv_prop,
                        Some(true),
                    );
                    if !new_subs.isNull() {
                        sf.d_subs[j] = new_subs;
                        // the substitution apply to this term resulted in a
                        // non-basic substitution relationship
                        if !a_pv_prop.isBasic() {
                            // we are processing:
                            //    sf.d_props[j].getModifiedTerm( sf.d_vars[j] ) = sf.d_subs[j] {
                            //    pv_prop.getModifiedTerm( pv ) -> n }

                            // based on the above substitution, we have:
                            //   x = sf.d_subs[j] { pv_prop.getModifiedTerm( pv ) -> n }
                            // is equivalent to
                            //   a_pv_prop.getModifiedTerm( x ) = new_subs

                            // thus we must compose substitutions:
                            //   a_pv_prop.getModifiedTerm( sf.d_props[j].getModifiedTerm(
                            //   sf.d_vars[j] ) ) = new_subs

                            prev_prop.insert(j, sf.d_props[j].clone());
                            let prev_basic = sf.d_props[j].isBasic();

                            // now compose the property
                            sf.d_props[j].composeProperty(&a_pv_prop);

                            // if previously was basic, becomes non-basic
                            if prev_basic && !sf.d_props[j].isBasic() {
                                Assert!(!sf.d_non_basic.contains(&sf.d_vars[j]));
                                new_non_basic.push(sf.d_vars[j].clone());
                                sf.d_non_basic.push(sf.d_vars[j].clone());
                            }
                        }
                        if sf.d_subs[j] != prev_subs[&j] {
                            self.computeProgVars(&sf.d_subs[j]);
                            Assert!(!self.d_inelig.borrow().contains(&sf.d_subs[j]));
                        }
                    } else {
                        success = false;
                        break;
                    }
                }
            }
            if success {
                sf.push_back(pv, n, pv_prop);
                let i = *self
                    .d_curr_index
                    .borrow()
                    .get(pv)
                    .expect("an index for the active variable");
                let next = if self.d_stack_vars.borrow().is_empty() {
                    i + 1
                } else {
                    i
                };
                success = self.constructInstantiation(sf, next);
                if !success || revertOnSuccess {
                    sf.pop_back(pv_prop);
                }
            }
            if success && !revertOnSuccess {
                true
            } else {
                // revert substitution information
                for (j, s) in prev_subs {
                    sf.d_subs[j] = s;
                }
                for (j, p) in prev_prop {
                    sf.d_props[j] = p;
                }
                for _ in 0..new_non_basic.len() {
                    sf.d_non_basic.pop();
                }
                success
            }
        } else {
            // already tried this substitution
            false
        }
    }
}

/// A class for eliminating witness terms. We require overriding the method of
/// the base class to ensure that quantified formulas have been run through
/// theory preprocessing. This ensures that the skolem variables introduced
/// align exactly with the quantified formula we will assert in the
/// corresponding QUANTIFIERS_CEGQI_WITNESS lemma.
struct PreprocessElimWitnessNodeConverter<'a> {
    base: ElimWitnessNodeConverter_data,
    /// Reference to a valuation
    d_val: &'a Valuation,
}

impl<'a> PreprocessElimWitnessNodeConverter<'a> {
    fn new(env: &Rc<Env>, val: &'a Valuation) -> Self {
        Self {
            base: ElimWitnessNodeConverter_data::new(env),
            d_val: val,
        }
    }
}

impl NodeConverter for PreprocessElimWitnessNodeConverter<'_> {
    fn NodeConverter_data(&self) -> &NodeConverter_data {
        &self.base.nc
    }

    /// ElimWitnessNodeConverter's override.
    fn postConvert(&self, n: &Node) -> Node {
        ElimWitnessNodeConverter_postConvert(self, n)
    }
}

impl ElimWitnessNodeConverter for PreprocessElimWitnessNodeConverter<'_> {
    fn ElimWitnessNodeConverter_data(&self) -> &ElimWitnessNodeConverter_data {
        &self.base
    }

    /// Get the normal form for quantified formula q, which must perform
    /// theory preprocessing.
    fn getNormalFormFor(&self, q: &Node) -> Node {
        self.d_val.getPreprocessedTerm(q, None, None)
    }
}

impl CegInstantiator {
    /// do add instantiation
    /// This method is called by the above function after we finalize the
    /// variables/substitution and auxiliary lemmas.
    /// It returns true if a successful call to the output channel's
    /// doAddInstantiation was made.
    fn doAddInstantiation(&self, vars: &[Node], subs: &mut Vec<Node>) -> bool {
        let input_vars = self.d_input_vars.borrow().clone();
        if vars.len() > input_vars.len() || !self.d_var_order_index.borrow().is_empty() {
            let mut subs_map: BTreeMap<Node, Node> = BTreeMap::new();
            for i in 0..subs.len() {
                subs_map.insert(vars[i].clone(), subs[i].clone());
            }
            subs.clear();
            for iv in &input_vars {
                let it = subs_map.get(iv);
                Assert!(it.is_some());
                let n = it.cloned().unwrap_or_default();
                AssertEqual!(n.getType(None), iv.getType(None));
                subs.push(n);
            }
        }

        // construct the final instantiation by eliminating witness terms
        let isQElim = self.qreg().getQuantAttributes().isQuantElim(&self.d_quant);
        let mut svec: Vec<Node> = Vec::new();
        let mut exists: Vec<Node> = Vec::new();
        for s in subs.iter() {
            if expr::hasSubtermKind(Kind::WITNESS, s) {
                if isQElim {
                    // not allowed to use witness if doing quantifier elimination
                    return false;
                }
                let qs = self.qstate();
                let ewc = PreprocessElimWitnessNodeConverter::new(&self.env(), qs.getValuation());
                let sc = ewc.convert(s, None);
                let wexists = ewc.getAxioms();
                exists.extend(wexists.iter().cloned());
                svec.push(sc);
            } else {
                svec.push(s.clone());
            }
        }

        Assert!(!self.d_quant.isNull());
        // check if we need virtual term substitution (if used delta or infinity)
        let vtc = self.treg().getVtsTermCache();
        let usedVts = vtc.containsVtsTerm_vec(&svec, Some(false));
        let inst = self.qim().getInstantiate();
        // if doing partial quantifier elimination, record the instantiation and
        // set the incomplete flag instead of sending instantiation lemma
        if self
            .qreg()
            .getQuantAttributes()
            .isQuantElimPartial(&self.d_quant)
        {
            inst.recordInstantiation(&self.d_quant, &svec, Some(usedVts));
            return true;
        } else if inst.addInstantiation(
            &self.d_quant,
            &mut svec,
            InferenceId::QUANTIFIERS_INST_CEGQI,
            None,
            Some(usedVts),
        ) {
            // add the existentials, if any witness term was eliminated
            let pg: Option<Rc<dyn ProofGenerator>> =
                self.d_vwpg.clone().map(|p| p as Rc<dyn ProofGenerator>);
            for q in &exists {
                self.qim().addPendingLemma(
                    q,
                    InferenceId::QUANTIFIERS_CEGQI_WITNESS,
                    Some(LemmaProperty::NONE),
                    pg.as_ref(),
                    None,
                );
            }
            return true;
        }
        // this should never happen for monotonic selection strategies
        false
    }

    /// Are we allowed to instantiate the current quantified formula with n?
    /// This includes restrictions such as if n is a variable, it must occur
    /// free in the current quantified formula.
    pub fn isEligibleForInstantiation(&self, n: &Node) -> bool {
        let nk = n.getKind();
        if nk != Kind::INST_CONSTANT && nk != Kind::SKOLEM {
            return true;
        }
        if n.getAttribute(VirtualTermSkolemAttribute) {
            // virtual terms are allowed
            return true;
        }
        // only legal if current quantified formula contains n
        expr::hasSubterm(&TNode::from(&self.d_quant), &TNode::from(n), None)
    }

    /// can use basic substitution
    fn canApplyBasicSubstitution(&self, n: &Node, non_basic: &[Node]) -> bool {
        Assert!(self.d_prog_var.borrow().contains_key(n));
        if !non_basic.is_empty() {
            let pv = self.progVars(n);
            for it in &pv {
                if non_basic.contains(it) {
                    return false;
                }
            }
        }
        true
    }

    /// apply substitution
    /// We wish to process the substitution:
    ///   ( pv = n * sf )
    /// where pv is a variable with type tn, and * denotes application of
    /// substitution. The return value "ret" and pv_prop is such that the
    /// above equality is equivalent to ( pv_prop.getModifiedTerm(pv) = ret )
    fn applySubstitution(
        &self,
        tn: &TypeNode,
        n: &Node,
        sf: &SolvedForm,
        pv_prop: &mut TermProperties,
        try_coeff: Option<bool>,
    ) -> Node {
        self.applySubstitution_vec(
            tn,
            n,
            &sf.d_vars,
            &sf.d_subs,
            &sf.d_props,
            &sf.d_non_basic,
            pv_prop,
            try_coeff,
        )
    }

    /// apply substitution, with solved form expanded to
    /// subs/prop/non_basic/vars
    #[allow(clippy::too_many_arguments)]
    fn applySubstitution_vec(
        &self,
        tn: &TypeNode,
        n: &Node,
        vars: &[Node],
        subs: &[Node],
        prop: &[TermProperties],
        non_basic: &[Node],
        pv_prop: &mut TermProperties,
        try_coeff: Option<bool>,
    ) -> Node {
        let try_coeff = try_coeff.unwrap_or(true);
        let nm = self.nodeManager();
        let n = self.rewrite(n);
        self.computeProgVars(&n);
        let is_basic = self.canApplyBasicSubstitution(&n, non_basic);
        let mut nret = Node::null();
        if is_basic {
            nret = n.substitute_iter(vars, subs, None);
        } else if !tn.isInteger() {
            // can do basic substitution instead with divisions
            let mut nsubs: Vec<Node> = Vec::new();
            for i in 0..vars.len() {
                if !prop[i].d_coeff.isNull() {
                    Assert!(vars[i].getType(None).isInteger());
                    Assert!(prop[i].d_coeff.isConst());
                    let mut nn = nm.mkNode(
                        Kind::MULT,
                        (
                            &subs[i],
                            &nm.mkConstReal(
                                &(Rational::from(1) / &*prop[i].d_coeff.getConst::<Rational>()),
                            ),
                        ),
                    );
                    nn = nm.mkNode(Kind::TO_INTEGER, &nn);
                    nn = self.rewrite(&nn);
                    nsubs.push(nn);
                } else {
                    nsubs.push(subs[i].clone());
                }
            }
            nret = n.substitute_iter(vars, &nsubs, None);
        } else if try_coeff {
            // must convert to monomial representation
            let mut msum: BTreeMap<Node, Node> = BTreeMap::new();
            if ArithMSum::getMonomialSum(&n, &mut msum) {
                let mut msum_coeff: BTreeMap<Node, Node> = BTreeMap::new();
                let mut msum_term: BTreeMap<Node, Node> = BTreeMap::new();
                for (mk, _) in msum.iter() {
                    // check if in substitution
                    if let Some(index) = vars.iter().position(|v| v == mk) {
                        if prop[index].d_coeff.isNull() {
                            // apply substitution
                            msum_term.insert(mk.clone(), subs[index].clone());
                        } else {
                            // apply substitution, multiply to ensure no divisibility conflict
                            msum_term.insert(mk.clone(), subs[index].clone());
                            // relative coefficient
                            msum_coeff.insert(mk.clone(), prop[index].d_coeff.clone());
                            if pv_prop.d_coeff.isNull() {
                                pv_prop.d_coeff = prop[index].d_coeff.clone();
                            } else {
                                pv_prop.d_coeff =
                                    nm.mkNode(Kind::MULT, (&pv_prop.d_coeff, &prop[index].d_coeff));
                            }
                        }
                    } else {
                        msum_term.insert(mk.clone(), mk.clone());
                    }
                }
                // make sum with normalized coefficient
                if !pv_prop.d_coeff.isNull() {
                    pv_prop.d_coeff = self.rewrite(&pv_prop.d_coeff);
                    let mut children: Vec<Node> = Vec::new();
                    let r#type = n.getType(None);
                    for (mk, mc_v) in msum.iter() {
                        let mut c_coeff: Rational = pv_prop.d_coeff.getConst::<Rational>().clone();
                        let mc = msum_coeff.get(mk).cloned().unwrap_or_default();
                        if !mc.isNull() {
                            Assert!(mc.isConst());
                            c_coeff = c_coeff / &*mc.getConst::<Rational>();
                        }
                        if !mc_v.isNull() {
                            Assert!(mc_v.isConst());
                            c_coeff = c_coeff * &*mc_v.getConst::<Rational>();
                        }
                        let mut c = NodeManager::mkConstRealOrInt_type(&r#type, &c_coeff);
                        let v = msum_term.get(mk).cloned().unwrap_or_default();
                        if !v.isNull() {
                            Assert!(v.getType(None) == r#type);
                            c = nm.mkNode(Kind::MULT, (&c, &v));
                        }
                        children.push(c);
                    }
                    let mut nretc = if children.len() == 1 {
                        children[0].clone()
                    } else {
                        nm.mkNode(Kind::ADD, &children)
                    };
                    nretc = self.rewrite(&nretc);
                    // ensure that nret does not contain vars
                    if !expr::hasSubterm_nodes(&TNode::from(&nretc), vars, None) {
                        // result is ( nret / pv_prop.d_coeff )
                        nret = nretc;
                    }
                }
                // else: implies that we have a monomial that has a free
                // variable
            }
        }
        if n != nret && !nret.isNull() {
            nret = self.rewrite(&nret);
        }
        nret
    }

    /// apply substitution to literal lit
    /// The return value is equivalent to ( lit * sf )
    /// where * denotes application of substitution.
    fn applySubstitutionToLiteral(&self, lit: &Node, sf: &SolvedForm) -> Node {
        self.applySubstitutionToLiteral_vec(
            lit,
            &sf.d_vars,
            &sf.d_subs,
            &sf.d_props,
            &sf.d_non_basic,
        )
    }

    /// apply substitution to literal lit, with solved form expanded to
    /// subs/prop/non_basic/vars
    fn applySubstitutionToLiteral_vec(
        &self,
        lit: &Node,
        vars: &[Node],
        subs: &[Node],
        prop: &[TermProperties],
        non_basic: &[Node],
    ) -> Node {
        self.computeProgVars(lit);
        let is_basic = self.canApplyBasicSubstitution(lit, non_basic);
        let mut lret = Node::null();
        if is_basic {
            lret = lit.substitute_iter(vars, subs, None);
        } else {
            let atom = if lit.getKind() == Kind::NOT {
                Node::from(&lit[0])
            } else {
                lit.clone()
            };
            let pol = lit.getKind() != Kind::NOT;
            // arithmetic inequalities and disequalities
            if atom.getKind() == Kind::GEQ
                || (atom.getKind() == Kind::EQUAL && !pol && atom[0].getType(None).isRealOrInt())
            {
                let nm = self.nodeManager();
                Assert!(atom.getKind() != Kind::GEQ || atom[1].isConst());
                let mut atom_lhs: Node;
                let mut atom_rhs: Node;
                if atom.getKind() == Kind::GEQ {
                    atom_lhs = Node::from(&atom[0]);
                    atom_rhs = Node::from(&atom[1]);
                } else {
                    atom_lhs = nm.mkNode(Kind::SUB, (&atom[0], &atom[1]));
                    atom_lhs = self.rewrite(&atom_lhs);
                    atom_rhs = NodeManager::mkConstRealOrInt_type(
                        &atom_lhs.getType(None),
                        &Rational::from(0),
                    );
                }
                // must be an eligible term
                if self.isEligible(&atom_lhs) {
                    // apply substitution to LHS of atom
                    let mut atom_lhs_prop = TermProperties::new();
                    atom_lhs = self.applySubstitution_vec(
                        &nm.realType(),
                        &atom_lhs,
                        vars,
                        subs,
                        prop,
                        non_basic,
                        &mut atom_lhs_prop,
                        None,
                    );
                    if !atom_lhs.isNull() {
                        if !atom_lhs_prop.d_coeff.isNull() {
                            atom_rhs = nm.mkNode(Kind::MULT, (&atom_lhs_prop.d_coeff, &atom_rhs));
                            atom_rhs = self.rewrite(&atom_rhs);
                        }
                        lret = nm.mkNode(atom.getKind(), (&atom_lhs, &atom_rhs));
                        if !pol {
                            lret = lret.negate();
                        }
                    }
                }
            }
            // else: don't know how to apply substitution to literal
        }
        if *lit != lret && !lret.isNull() {
            lret = self.rewrite(&lret);
        }
        lret
    }

    /// check
    /// This adds instantiations based on the state of d_vars in current
    /// context on the output channel d_out of this class.
    pub fn check(&self) -> bool {
        self.processAssertions();
        for r in 0..2 {
            self.d_effort.set(if r == 0 {
                CEG_INST_EFFORT_STANDARD
            } else {
                CEG_INST_EFFORT_FULL
            });
            let mut sf = SolvedForm::default();
            self.d_stack_vars.borrow_mut().clear();
            // try to add an instantiation
            if self.constructInstantiation(&mut sf, 0) {
                return true;
            }
        }
        false
    }

    /// process assertions
    /// This is called once at the beginning of check to
    /// set up all necessary information for constructing instantiations,
    /// such as the above data structures.
    fn processAssertions(&self) {
        self.d_curr_asserts.borrow_mut().clear();
        self.d_curr_eqc.borrow_mut().clear();
        self.d_curr_type_eqc.borrow_mut().clear();

        // must use master equality engine to avoid value instantiations
        let qstate = self.qstate();
        let ee = qstate.getEqualityEngine().expect("an equality engine");

        // for each variable
        let vars = self.d_vars.borrow().clone();
        for pv in &vars {
            // collect information about eqc
            if ee.hasTerm(&TNode::from(pv)) {
                let pvr = Node::from(&ee.getRepresentative(&TNode::from(pv)));
                if !self.d_curr_eqc.borrow().contains_key(&pvr) {
                    let mut eqc: Vec<Node> = Vec::new();
                    for e in EqClassIterator::new(&TNode::from(&pvr), &ee) {
                        eqc.push(e.clone());
                    }
                    self.d_curr_eqc.borrow_mut().insert(pvr, eqc);
                }
            }
        }
        // collect assertions for relevant theories
        let tids = self.d_tids.borrow().clone();
        for tid in &tids {
            if !qstate.getLogicInfo().isTheoryEnabled(*tid) {
                continue;
            }
            let mut curr: Vec<Node> = Vec::new();
            // collect all assertions from theory
            for a in qstate.facts(*tid) {
                let lit = a.d_assertion;
                let atom = if lit.getKind() == Kind::NOT {
                    Node::from(&lit[0])
                } else {
                    lit.clone()
                };
                if self.d_is_nested_quant.get() || self.d_ce_atoms.borrow().contains(&atom) {
                    curr.push(lit);
                }
            }
            self.d_curr_asserts.borrow_mut().insert(*tid, curr);
        }
        // collect equivalence classes that correspond to relevant theories
        for r in EqClassesIterator::new(&ee) {
            let rtn = r.getType(None);
            let tid = self.env().theoryOf(&rtn);
            // if we care about the theory of this eqc
            if tids.contains(&tid) {
                self.d_curr_type_eqc
                    .borrow_mut()
                    .entry(rtn)
                    .or_default()
                    .push(r.clone());
                if !self.d_curr_eqc.borrow().contains_key(&r) {
                    let mut eqc: Vec<Node> = Vec::new();
                    for e in EqClassIterator::new(&TNode::from(&r), &ee) {
                        eqc.push(e.clone());
                    }
                    self.d_curr_eqc.borrow_mut().insert(r, eqc);
                }
            }
        }

        // remove unecessary assertions
        let keys: Vec<TheoryId> = self.d_curr_asserts.borrow().keys().copied().collect();
        for tid in keys {
            let asserts = self.d_curr_asserts.borrow()[&tid].clone();
            let mut akeep: Vec<Node> = Vec::new();
            for n in asserts {
                // must be an eligible term
                if self.isEligible(&n) {
                    // must contain at least one variable
                    if !self.progVarsEmpty(&n) {
                        akeep.push(n);
                    }
                }
            }
            self.d_curr_asserts.borrow_mut().insert(tid, akeep);
        }

        // remove duplicate terms from eqc
        for eqc in self.d_curr_eqc.borrow_mut().values_mut() {
            let mut new_eqc: Vec<Node> = Vec::new();
            for n in eqc.iter() {
                if !new_eqc.contains(n) {
                    new_eqc.push(n.clone());
                }
            }
            *eqc = new_eqc;
        }
    }

    /// get the current model value of term n
    pub fn getModelValue(&self, n: &Node) -> Node {
        // if mv is a witness term, we require keeping its annotation, which may
        // specify its proof.
        self.treg().getModel().getValue(&TNode::from(n))
    }

    //------------------------------end interface for instantiators

    /// collect atoms in n, store in d_ce_atoms
    fn collectCeAtoms(&self, n: &Node) {
        let mut visited: HashSet<TNode> = HashSet::default();
        let mut visit: Vec<TNode> = vec![TNode::from(n)];
        while let Some(cur) = visit.pop() {
            if !visited.contains(&cur) {
                visited.insert(cur.clone());
                if cur.getKind() == Kind::FORALL {
                    self.d_is_nested_quant.set(true);
                }
                if TermUtil::isBoolConnectiveTerm(&cur) {
                    for c in cur.begin() {
                        visit.push(c.clone());
                    }
                } else {
                    let curn = Node::from(&cur);
                    if !self.d_ce_atoms.borrow().contains(&curn) {
                        self.d_ce_atoms.borrow_mut().push(curn);
                    }
                }
            }
        }
    }

    /// Register the counterexample lemma
    ///
    /// @param lem contains the counterexample lemma of the quantified formula
    /// we are processing. The counterexample lemma is the formula { ~phi[e/x] }
    /// in Figure 1 of Reynolds et al. FMSD 2017.
    /// @param ce_vars contains the variables e. Notice these are variables of
    /// INST_CONSTANT kind, since we do not permit bound variables in
    /// assertions. This method may add additional variables to this vector if
    /// it decides there are additional auxiliary variables to solve for.
    /// @param auxLems : if this method decides that additional lemmas should
    /// be sent on the output channel, they are added to this vector, and sent
    /// out by the caller of this method.
    pub fn registerCounterexampleLemma(
        &self,
        lem: &Node,
        ceVars: &mut Vec<Node>,
        auxLems: &mut Vec<Node>,
    ) {
        *self.d_input_vars.borrow_mut() = ceVars.clone();

        // Assert( d_vars.empty() );
        self.d_vars.borrow_mut().clear();
        self.registerTheoryId(THEORY_UF);
        for cv in ceVars.iter() {
            self.registerVariable(cv);
        }

        // preprocess with all relevant instantiator preprocessors
        let mut pvars: Vec<Node> = self.d_vars.borrow().clone();
        let tipp: Vec<Rc<dyn InstantiatorPreprocess>> =
            self.d_tipp.borrow().values().cloned().collect();
        for p in &tipp {
            p.registerCounterexampleLemma(lem, &mut pvars, auxLems);
        }
        // must register variables generated by preprocessors
        let ninput = self.d_input_vars.borrow().len();
        for pv in pvars.iter().skip(ninput) {
            self.registerVariable(pv);
        }

        // register variables that were introduced during TheoryEngine
        // preprocessing
        let mut ceSyms: HashSet<Node> = HashSet::default();
        expr::getSymbols(&TNode::from(lem), &mut ceSyms);
        let mut qSyms: HashSet<Node> = HashSet::default();
        expr::getSymbols(&TNode::from(&self.d_quant), &mut qSyms);
        // all variables that are in counterexample lemma but not in quantified
        // formula
        // eikon: in the order of a hash set (see the header).
        for ces in &ceSyms {
            if qSyms.contains(ces) {
                // a free symbol of the quantified formula.
                continue;
            }
            if self.d_vars.borrow().contains(ces) {
                // already processed variable
                continue;
            }
            // must avoid selector symbols, and function skolems introduced by
            // theory preprocessing
            let ct = ces.getType(None);
            if ct.isBoolean() || ct.isFunctionLike() {
                // Boolean variables, including the counterexample literal, don't
                // matter since they are always assigned a model value.
                continue;
            }
            // register the variable, which was introduced by TheoryEngine's
            // preprocess method, e.g. an ITE skolem.
            self.registerVariable(ces);
        }

        // determine variable order: must do Reals before Ints
        if !self.d_vars.borrow().is_empty() {
            let mut voo: BTreeMap<Node, usize> = BTreeMap::new();
            let mut doSort = false;
            let mut vars: Vec<Node> = Vec::new();
            let mut tvars: BTreeMap<TypeNode, Vec<Node>> = BTreeMap::new();
            let dvars = self.d_vars.borrow().clone();
            for (i, v) in dvars.iter().enumerate() {
                voo.insert(v.clone(), i);
                self.d_var_order_index.borrow_mut().push(0);
                let tn = v.getType(None);
                if tn.isInteger() {
                    doSort = true;
                    tvars.entry(tn).or_default().push(v.clone());
                } else {
                    vars.push(v.clone());
                }
            }
            if doSort {
                for vs in tvars.values() {
                    vars.extend(vs.iter().cloned());
                }

                for (i, v) in vars.iter().enumerate() {
                    self.d_var_order_index.borrow_mut()[voo[v]] = i;
                    self.d_vars.borrow_mut()[i] = v.clone();
                }
            } else {
                self.d_var_order_index.borrow_mut().clear();
            }
        }

        // collect atoms from all lemmas: we will only solve for literals coming
        // from the original body
        self.d_is_nested_quant.set(false);
        let lemr = self.rewrite(lem);
        self.collectCeAtoms(&lemr);
        for alem in auxLems.iter() {
            let alemr = self.rewrite(alem);
            self.collectCeAtoms(&alemr);
        }
    }
}
