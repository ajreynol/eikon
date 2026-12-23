//! Port of src/theory/quantifiers/inst_strategy_mbqi.{h,cpp}.
//!
//! Model-based quantifier instantiation
//!
//! eikon: InstStrategyMbqi is a QuantifiersModule, so it implements that
//! trait, holding `QuantifiersModule_data` as `base` (docs/porting.md,
//! "Inheritance and virtual methods"). Its submodule `MbqiEnum` points back
//! to it, so it is made by `Rc::new_cyclic` (docs/porting.md, "Mutual
//! references"); what its methods change is in `RefCell`s, so that they take
//! `&self`. The members that its friend `MbqiEnum` uses are `pub(crate)`. A
//! `std::unique_ptr<SolverEngine>` that `initializeSubsolver` resets is an
//! `Option<Rc<SolverEngine>>`, as in smt_engine_subsolver. The `Trace`
//! statements, and the code under `TraceIsOn`, are not ported.
//!
//! cvc5 collects the fresh variables of each uninterpreted sort in hash sets,
//! from which it builds the constraints of the query, and the global symbols
//! in a hash set; eikon's orders are those of its own hash sets
//! (docs/porting.md, "Hash tables iterate in their own order").
//!
//! Left out, for options safe mode never changes:
//! - `--arrays-exp` is expert, and safe mode turns it off, so `STORE_ALL` is
//!   always a kind that cannot appear in queries;
//! - `--mbqi-nested-check` is expert and on, so the negated body is always
//!   asserted, and `checkWithSubsolverSimple` never skips a query.
//!
//! Also left out: `CODATATYPE_BOUND_VARIABLE`, of codatatypes, which eikon
//! does not have (docs/porting.md, "Safe mode decides the scope"), among the
//! kinds that cannot appear in queries; and the locals `disj` and `visit` of
//! `check`, which nothing uses (cvc5-changes.md, "Code that nothing
//! reaches").

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::context::cdhashset::CDHashSet;
use crate::expr::internal_skolem_id::InternalSkolemId;
use crate::expr::metakind::metakind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm as expr;
use crate::expr::node_manager::NodeManager;
use crate::expr::sequence::Sequence;
use crate::expr::skolem_manager::SkolemManager;
use crate::expr::subs::Subs;
use crate::expr::type_node::TypeNode;
use crate::options::options::Options;
use crate::smt::env::Env;
use crate::smt::set_defaults::SetDefaults;
use crate::smt::solver_engine::SolverEngine;
use crate::theory::inference_id::InferenceId;
use crate::theory::quantifiers::mbqi_enum::MbqiEnum;
use crate::theory::quantifiers::quant_module::{
    QEFFORT_MODEL, QEffort, QuantifiersModule, QuantifiersModule_data,
};
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_registry::QuantifiersRegistry;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::skolemize::Skolemize;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::quantifiers::term_util::TermUtil;
use crate::theory::smt_engine_subsolver::{
    SubsolverSetupInfo, checkWithSubsolver, getModelFromSubsolver, initializeSubsolver,
};
use crate::theory::strings::theory_strings_utils::utils as strings_utils;
use crate::theory::theory::{EFFORT_LAST_CALL, Effort};
use crate::theory::uf::function_const::FunctionConst;
use crate::util::hash::{HashMap, HashSet};
use crate::util::result::{Result, Status};
use crate::{Assert, AssertEqual, DebugUnhandled, Kind};

/// InstStrategyMbqi
///
/// A basic implementation of Ge/de Moura CAV 2009. This class can be used to
/// check whether the current model satisfies quantified formulas using
/// subsolvers. The negation of the quantified formula is added as an
/// assertion, along with embeddings of the models of uninterpreted sorts. If
/// the query to the subsolver is unsat, then the quantified formula is
/// satisfied. Otherwise, the model from the subsolver is used to construct an
/// instantiation.
pub struct InstStrategyMbqi {
    base: QuantifiersModule_data,
    /// The quantified formulas that we succeeded in checking
    d_quantChecked: RefCell<HashSet<Node>>,
    /// Kinds that cannot appear in queries
    pub(crate) d_nonClosedKinds: HashSet<Kind>,
    /// Submodule for sygus enum
    d_msenum: Option<MbqiEnum>,
    /// The options for subsolver calls
    d_subOptions: Options,
    /* Set of global ground terms in assertions (outside of quantifiers). */
    d_globalSyms: CDHashSet<Node>,
}

impl InstStrategyMbqi {
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        qim: &Weak<QuantifiersInferenceManager>,
        qr: &Weak<QuantifiersRegistry>,
        tr: &Weak<TermRegistry>,
    ) -> Rc<Self> {
        Rc::new_cyclic(|this| {
            let base = QuantifiersModule_data::new(env, qs, qim, qr, tr);
            let d_globalSyms = CDHashSet::new(&base.base.userContext());
            let mut d_nonClosedKinds: HashSet<Kind> = HashSet::default();
            // some kinds may appear in model values that cannot be asserted
            // if arraysExp is enabled, we allow STORE_ALL terms in assertions.
            // eikon: --arrays-exp is always off (see the header).
            d_nonClosedKinds.insert(Kind::STORE_ALL);
            // eikon: CODATATYPE_BOUND_VARIABLE is left out (see the header).
            d_nonClosedKinds.insert(Kind::UNINTERPRETED_SORT_VALUE);
            // may appear in certain models e.g. strings of excessive length
            d_nonClosedKinds.insert(Kind::WITNESS);

            let mbqiEnum = env.getOptions().borrow().quantifiers().mbqiEnum;
            let d_msenum = if mbqiEnum {
                Some(MbqiEnum::new(env, this))
            } else {
                None
            };
            let mut d_subOptions = Options::default();
            d_subOptions.copyValues(&env.getOptions().borrow());
            d_subOptions.write_quantifiers().instMaxRounds = 5;
            SetDefaults::disableChecking(&mut d_subOptions);
            InstStrategyMbqi {
                base,
                d_quantChecked: RefCell::new(HashSet::default()),
                d_nonClosedKinds,
                d_msenum,
                d_subOptions,
                d_globalSyms,
            }
        })
    }

    /// Get the symbols appearing in assertions
    pub fn getGlobalSyms(&self) -> &CDHashSet<Node> {
        &self.d_globalSyms
    }

    /// Process quantified formula q, which may add q to d_quantChecked, add an
    /// instantiation for q, or do nothing if something went wrong (e.g. if the
    /// query to the subsolver could not be constructed).
    fn process(&self, q: &Node) {
        Assert!(q.getKind() == Kind::FORALL);
        // Cache mapping terms in the skolemized body of q to the form passed
        // to the subsolver. This is local to this call.
        let mut tmpConvertMap: HashMap<Node, Node> = HashMap::default();
        // list of fresh variables per type
        let mut freshVarType: BTreeMap<TypeNode, HashSet<Node>> = BTreeMap::new();
        // model values to the fresh variables
        let mut mvToFreshVar: BTreeMap<Node, Node> = BTreeMap::new();

        let nm = self.base.base.nodeManager();
        let fm = self.getTermRegistry().getModel();

        // allocate the skolem variables
        let skolems = Subs::default();
        for v in q[0].begin() {
            let v = Node::from(v);
            let k = self.mkMbqiSkolem(&v);
            skolems.add(&v, Some(&k));
            // do not take its model value (which does not exist) in conversion
            // below
            tmpConvertMap.insert(k.clone(), k);
        }
        // compute the skolemization in a separate traversal instead of mapping
        // bound variables to skolems. This is to ensure we avoid variable
        // shadowing for model values for functions
        let skq = skolems.apply(&Node::from(&q[1]));
        // convert to query
        let cbody = self.convertToQuery(&skq, &mut tmpConvertMap, &mut freshVarType);

        // check if there are any bad kinds
        if cbody.isNull() {
            return;
        }
        Assert!(!expr::hasSubtermKinds(&self.d_nonClosedKinds, &cbody));

        let mut constraints: Vec<Node> = Vec::new();

        // constraint: the negation of the skolemized body
        let bquery = self.base.base.rewrite(&cbody.negate());
        if !bquery.isConst() {
            // if no nested check, don't assert the subquery if it contains
            // quantifiers
            // eikon: --mbqi-nested-check is always on (see the header).
            constraints.push(bquery);
        } else if !*bquery.getConst::<bool>() {
            self.d_quantChecked.borrow_mut().insert(q.clone());
            return;
        }
        // ensure the entire domain of uninterpreted sorts are converted
        let skolemSubs: Vec<Node> = skolems.d_subs.borrow().clone();
        let mut processedUsort: HashSet<TypeNode> = HashSet::default();
        for k in &skolemSubs {
            let tn = k.getType(None);
            if !tn.isUninterpretedSort() || processedUsort.contains(&tn) {
                continue;
            }
            processedUsort.insert(tn.clone());
            // The sort may occur only in the quantifier. Give it a non-empty
            // domain even if evaluating the body did not encounter any values
            // of this sort. This also lets us map the subsolver's value back to
            // a term.
            fm.initializeRepresentativesForType(&tn);
            let treps: Option<Vec<Node>> = fm.getRepSet().getTypeRepsOrNull(&tn).cloned();
            if let Some(treps) = treps {
                for r in &treps {
                    let rv = fm.getValue(r);
                    Assert!(rv.getKind() == Kind::UNINTERPRETED_SORT_VALUE);
                    self.convertToQuery(&rv, &mut tmpConvertMap, &mut freshVarType);
                }
            }
        }
        // constraint: the skolems of the given type are equal to one of the
        // variables introduced for uninterpreted sorts
        for k in &skolemSubs {
            let tn = k.getType(None);
            if !tn.isUninterpretedSort() {
                // not an uninterpreted sort, continue
                continue;
            }
            let itk = freshVarType.get(&tn);
            let Some(itk) = itk.filter(|s| !s.is_empty()) else {
                // this should never happen but we explicitly guard for it,
                // since otherwise we would be model unsound below
                DebugUnhandled!();
                continue;
            };
            let mut disj: Vec<Node> = Vec::new();
            for fv in itk {
                disj.push(k.eqNode(fv));
            }
            let instCardCons = nm.mkOr(&disj);
            constraints.push(instCardCons);
        }

        // constraint: distinctness of variables introduced for uninterpreted
        // constants
        let mut allVars: Vec<Node> = Vec::new();
        for fv in freshVarType.values() {
            Assert!(!fv.is_empty());
            allVars.extend(fv.iter().cloned());
            if fv.len() > 1 {
                let fvars: Vec<Node> = fv.iter().cloned().collect();
                constraints.push(nm.mkNode(Kind::DISTINCT, &fvars));
            }
        }

        // make the query
        let mut query = nm.mkAnd(&constraints);
        query = self.base.base.extendedRewrite(&query, None);

        let mut mbqiChecker: Option<Rc<SolverEngine>> = None;
        let env = self.base.base.env();
        let ssi = SubsolverSetupInfo::new_env_opts(&env, &self.d_subOptions);
        initializeSubsolver(&env.getNodeManager(), &mut mbqiChecker, &ssi, None, None);
        let mbqiChecker = mbqiChecker.expect("made by initializeSubsolver");
        mbqiChecker.setOption("produce-models", "true", None);
        // set the time limit if applicable
        let mbqiCheckTimeout = self
            .base
            .base
            .options()
            .borrow()
            .quantifiers()
            .mbqiCheckTimeout;
        if mbqiCheckTimeout != 0 {
            mbqiChecker.setTimeLimit(mbqiCheckTimeout);
        }
        mbqiChecker.assertFormula(&query);
        let r = mbqiChecker.checkSat();
        if r.getStatus() == Status::UNSAT {
            self.d_quantChecked.borrow_mut().insert(q.clone());
            return;
        }

        // get the model values for all fresh variables
        for v in &allVars {
            let mv = mbqiChecker.getValue(v, None);
            mvToFreshVar.insert(mv, v.clone());
        }

        // get the model values for skolems
        let vars: Vec<Node> = skolemSubs;
        let mut mvs: Vec<Node> = Vec::new();
        getModelFromSubsolver(&mbqiChecker, &vars, &mut mvs);
        if let Some(msenum) = &self.d_msenum {
            let mut smvs: Vec<Node> = mvs.clone();
            if msenum.constructInstantiation(q, &query, &vars, &mut smvs, &mvToFreshVar) {
                // eikon: the auxiliary lemmas are left out (see the header of
                // mbqi_enum).
                return;
            }
        }
        self.tryInstantiation(q, &mvs, InferenceId::QUANTIFIERS_INST_MBQI, &mvToFreshVar);
    }

    /// Try instantiation. This attempts to add the instantiation mvs for q,
    /// where mvs may require post-processing, e.g. to map from uninterpreted
    /// sort values to canonical skolems.
    ///
    /// @param q The quantified formula.
    /// @param mvs The vector of terms to instantiate with.
    /// @param id The identifier (for stats, debugging).
    /// @param mvToFreshVar Maps from uninterpreted sort values to the skolems
    /// we should replace them with.
    /// @return true if we successfully converted mvs to a legal instantiation
    /// and successfully added it to the inference manager of this class.
    pub(crate) fn tryInstantiation(
        &self,
        q: &Node,
        mvs: &[Node],
        id: InferenceId,
        mvToFreshVar: &BTreeMap<Node, Node>,
    ) -> bool {
        let fm = self.getTermRegistry().getModel();
        let mut terms: Vec<Node> = Vec::new();
        // try to convert those terms to an instantiation
        let mut tmpConvertMap: HashMap<Node, Node> = HashMap::default();
        for v in mvs {
            let mut vc = self.convertFromModel(v, &mut tmpConvertMap, mvToFreshVar);
            if vc.isNull() {
                return false;
            }
            if expr::hasSubtermKinds(&self.d_nonClosedKinds, &vc) {
                vc = NodeManager::mkGroundTerm(&v.getType(None));
                // the arbitrary term may itself contain non-closed kinds, e.g.
                // a constant array when arraysExp is disabled
                if expr::hasSubtermKinds(&self.d_nonClosedKinds, &vc) {
                    return false;
                }
            }
            terms.push(vc);
        }

        // get a term that has the same model value as the value each fresh
        // variable represents
        let fvToInst = Subs::default();
        for v in mvToFreshVar.values() {
            let v = v.clone();
            // get a term that witnesses this variable
            let ov = SkolemManager::getOriginalForm(&v);
            let mut mvt = fm.getRepSet().getTermForRepresentative(&ov);
            // ensure that this term does not contain cex variables, in case
            // CEQGI is combined with MBQI
            if mvt.isNull() || !TermUtil::getInstConstAttr(&mvt).isNull() {
                mvt = NodeManager::mkGroundTerm(&ov.getType(None));
            }
            AssertEqual!(v.getType(None), mvt.getType(None));
            fvToInst.add(&v, Some(&mvt));
        }

        // now convert fresh variables into terms
        for v in terms.iter_mut() {
            *v = fvToInst.apply(v);
            // an arbitrary term used above may contain non-closed kinds, e.g. a
            // constant array when arraysExp is disabled. This matters only if
            // the variable it stands for occurs in the instantiation.
            if expr::hasSubtermKinds(&self.d_nonClosedKinds, v) {
                return false;
            }
        }

        // try to add instantiation
        let qinst = self.getInferenceManager().getInstantiate();
        qinst.addInstantiation(q, &mut terms, id, None, None)
    }

    /// Convert to query.
    ///
    /// This converts term t that is the body of a quantified
    /// formula into a term that can be sent to the subsolver. Its free
    /// constants are replaced by their model values. The map freshVarType
    /// maintains fresh variables that were introduced corresponding to values
    /// of uninterpreted sort constants.
    ///
    /// cmap caches the results of the conversion.
    pub(crate) fn convertToQuery(
        &self,
        t: &Node,
        cmap: &mut HashMap<Node, Node>,
        freshVarType: &mut BTreeMap<TypeNode, HashSet<Node>>,
    ) -> Node {
        let nm = self.base.base.nodeManager();
        let fm = self.getTermRegistry().getModel();
        let mut modelValue: BTreeMap<Node, Node> = BTreeMap::new();
        let mut processingChildren: HashSet<Node> = HashSet::default();
        let mut visit: Vec<TNode> = vec![TNode::from(t)];
        let mut cur = TNode::null();
        while let Some(c) = visit.pop() {
            cur = c;
            if cmap.contains_key(&cur) {
                // already computed
                continue;
            }
            if !processingChildren.contains(&cur) {
                let ck = cur.getKind();
                if ck == Kind::BOUND_VARIABLE {
                    cmap.insert(Node::from(&cur), Node::from(&cur));
                } else if ck == Kind::CONST_SEQUENCE
                    || ck == Kind::FUNCTION_ARRAY_CONST
                    || cur.isVar()
                {
                    // constant sequences and variables require two passes
                    if !cur.getType(None).isFirstClass() {
                        // can be e.g. tester/constructor/selector
                        cmap.insert(Node::from(&cur), Node::from(&cur));
                    } else {
                        let itm = modelValue.get(&cur).cloned();
                        match itm {
                            None => {
                                let curn = Node::from(&cur);
                                let mval = if ck == Kind::CONST_SEQUENCE {
                                    strings_utils::mkConcatForConstSequence(&curn)
                                } else if ck == Kind::FUNCTION_ARRAY_CONST {
                                    FunctionConst::toLambda(&cur)
                                } else {
                                    fm.getValue(&cur)
                                };
                                modelValue.insert(curn.clone(), mval.clone());
                                if expr::hasSubterm(&mval, &cur, None) {
                                    // failed to evaluate in model, keep itself
                                    cmap.insert(curn.clone(), curn);
                                } else {
                                    visit.push(cur.clone());
                                    // eikon: the model value is held by
                                    // modelValue, as in cvc5.
                                    visit.push(TNode::from(&modelValue[&curn]));
                                }
                            }
                            Some(itm) => {
                                Assert!(cmap.contains_key(&itm), "Missing {:?}", itm);
                                let v = cmap.get(&itm).cloned().unwrap_or_default();
                                cmap.insert(Node::from(&cur), v);
                            }
                        }
                    }
                } else if self.d_nonClosedKinds.contains(&ck) {
                    // if its a constant, we can continue, we will assume it is
                    // distinct from all others of its type
                    if cur.isConst() {
                        // return the fresh variable for this term
                        let k = SkolemManager::mkPurifySkolem(&Node::from(&cur));
                        freshVarType
                            .entry(cur.getType(None))
                            .or_default()
                            .insert(k.clone());
                        cmap.insert(Node::from(&cur), k);
                        continue;
                    }
                    // if this is a bad kind, fail immediately
                    return Node::null();
                } else if cur.getNumChildren() == 0 {
                    cmap.insert(Node::from(&cur), Node::from(&cur));
                } else {
                    processingChildren.insert(Node::from(&cur));
                    visit.push(cur.clone());
                    if cur.getMetaKind() == metakind::PARAMETERIZED {
                        visit.push(TNode::from(&cur.getOperator()));
                    }
                    for cn in cur.begin() {
                        visit.push(cn.clone());
                    }
                }
                continue;
            }
            processingChildren.remove(&cur);
            let mut childChanged = false;
            let mut children: Vec<Node> = Vec::new();
            if cur.getMetaKind() == metakind::PARAMETERIZED {
                children.push(cur.getOperator());
            }
            for cn in cur.begin() {
                children.push(Node::from(cn));
            }
            for cn in children.iter_mut() {
                let it = cmap.get(cn);
                Assert!(it.is_some());
                let it = it.cloned().unwrap_or_default();
                Assert!(!it.isNull());
                childChanged = childChanged || *cn != it;
                *cn = it;
            }
            let mut ret = Node::from(&cur);
            if childChanged {
                ret = self.base.base.rewrite(&nm.mkNode(cur.getKind(), &children));
            }
            cmap.insert(Node::from(&cur), ret);
        }

        Assert!(cmap.contains_key(&cur));
        cmap.get(&cur).cloned().unwrap_or_default()
    }

    /// Convert from model
    ///
    /// This converts a term t that was returned as a model
    /// value by a subsolver. We use the mapping mvToFreshVar to convert
    /// uninterpreted constants to the fresh variables that were used for
    /// that value in the model from the subsolver.
    ///
    /// cmap caches the results of the conversion.
    pub(crate) fn convertFromModel(
        &self,
        t: &Node,
        cmap: &mut HashMap<Node, Node>,
        mvToFreshVar: &BTreeMap<Node, Node>,
    ) -> Node {
        let nm = self.base.base.nodeManager();
        let mut processingChildren: HashSet<Node> = HashSet::default();
        let mut visit: Vec<TNode> = vec![TNode::from(t)];
        let mut cur = TNode::null();
        while let Some(c) = visit.pop() {
            cur = c;
            if cmap.contains_key(&cur) {
                // already computed
                continue;
            }
            if !processingChildren.contains(&cur) {
                let ck = cur.getKind();
                if ck == Kind::UNINTERPRETED_SORT_VALUE {
                    // converting from query, find the variable that it is
                    // equal to
                    let curn = Node::from(&cur);
                    match mvToFreshVar.get(&curn) {
                        Some(itmv) => {
                            cmap.insert(curn, itmv.clone());
                        }
                        None => {
                            // Just use the purification skolem if it does not
                            // exist. This can happen if our query involved
                            // parameteric types (e.g. functions, arrays) over
                            // uninterpreted sorts, where their models cannot
                            // be statically enforced to be in the finite
                            // domain.
                            let k = SkolemManager::mkPurifySkolem(&curn);
                            cmap.insert(curn, k);
                        }
                    }
                    continue;
                }
                // must convert to concat of sequence units
                // must convert function array constant to lambda
                let mut cconv = Node::null();
                // Note the empty sequence is not converted, since it converts
                // to itself.
                if ck == Kind::CONST_SEQUENCE && !cur.getConst::<Sequence>().empty() {
                    cconv = strings_utils::mkConcatForConstSequence(&Node::from(&cur));
                } else if ck == Kind::FUNCTION_ARRAY_CONST {
                    cconv = FunctionConst::toLambda(&cur);
                }
                // TODO (wishue #143): could convert RAN to witness term here
                if !cconv.isNull() {
                    let cconvRet = self.convertFromModel(&cconv, cmap, mvToFreshVar);
                    if cconvRet.isNull() {
                        return cconvRet;
                    }
                    cmap.insert(Node::from(&cur), cconvRet);
                    continue;
                } else if cur.getNumChildren() == 0 {
                    cmap.insert(Node::from(&cur), Node::from(&cur));
                    continue;
                }
                processingChildren.insert(Node::from(&cur));
                visit.push(cur.clone());
                if cur.getMetaKind() == metakind::PARAMETERIZED {
                    visit.push(TNode::from(&cur.getOperator()));
                }
                for cn in cur.begin() {
                    visit.push(cn.clone());
                }
                continue;
            }
            processingChildren.remove(&cur);
            let mut childChanged = false;
            let mut children: Vec<Node> = Vec::new();
            if cur.getMetaKind() == metakind::PARAMETERIZED {
                children.push(cur.getOperator());
            }
            for cn in cur.begin() {
                children.push(Node::from(cn));
            }
            for cn in children.iter_mut() {
                let it = cmap.get(cn);
                Assert!(it.is_some());
                let it = it.cloned().unwrap_or_default();
                Assert!(!it.isNull());
                childChanged = childChanged || *cn != it;
                *cn = it;
            }
            let mut ret = Node::from(&cur);
            if childChanged {
                ret = self.base.base.rewrite(&nm.mkNode(cur.getKind(), &children));
            }
            cmap.insert(Node::from(&cur), ret);
        }

        Assert!(cmap.contains_key(&cur));
        cmap.get(&cur).cloned().unwrap_or_default()
    }

    /// Make skolem for term. We use a separate skolem identifier MBQI_INPUT
    /// to refer to the variables of a quantified formula. While purification
    /// skolems could also suffice, this avoids further complications due to
    /// purification skolems for Boolean variables being treated as UF atoms,
    /// which can lead to logic exceptions in subsolvers.
    fn mkMbqiSkolem(&self, t: &Node) -> Node {
        let nm = self.base.base.nodeManager();
        let skm = nm.getSkolemManager();
        skm.mkInternalSkolemFunction(
            InternalSkolemId::MBQI_INPUT,
            &t.getType(None),
            Some(std::slice::from_ref(t)),
        )
    }

    /// Check with subsolver, which takes into account options
    pub(crate) fn checkWithSubsolverSimple(
        &self,
        query: &Node,
        info: &SubsolverSetupInfo,
    ) -> Result {
        let query = self.base.base.extendedRewrite(query, None);
        // eikon: --mbqi-nested-check is always on (see the header).
        let mbqiCheckTimeout = self
            .base
            .base
            .options()
            .borrow()
            .quantifiers()
            .mbqiCheckTimeout;
        checkWithSubsolver(
            &query,
            info,
            Some(mbqiCheckTimeout != 0),
            Some(mbqiCheckTimeout),
        )
    }
}

impl QuantifiersModule for InstStrategyMbqi {
    fn QuantifiersModule_data(&self) -> &QuantifiersModule_data {
        &self.base
    }

    /// For collecting global terms from all available assertions.
    fn ppNotifyAssertions(&self, assertions: &[Node]) {
        // collecting global symbols from all available assertions
        for a in assertions {
            let mut cur_syms: HashSet<Node> = HashSet::default();
            expr::getSymbols(a, &mut cur_syms);
            // Iterate over the symbols in the current assertion
            for s in &cur_syms {
                // Add the symbol to syms if it's not already present
                self.d_globalSyms.insert(s);
            }
            if a.getKind() == Kind::FORALL {
                continue;
            }
            // also consider skolems for (non-top-level) quantified formulas.
            let mut qs: HashSet<Node> = HashSet::default();
            expr::getSubtermsKind(Kind::FORALL, a, &mut qs, Some(false));
            for q in &qs {
                // eikon: cvc5 calls this static method through the inference
                // manager's Skolemize.
                let ks = Skolemize::getSkolemConstants(q);
                for s in &ks {
                    self.d_globalSyms.insert(s);
                }
            }
        }
    }

    /// reset round
    fn reset_round(&self, _e: Effort) {
        self.d_quantChecked.borrow_mut().clear();
    }

    /// needs check
    fn needsCheck(&self, e: Effort) -> bool {
        e >= EFFORT_LAST_CALL
    }

    /// needs model
    fn needsModel(&self, _e: Effort) -> QEffort {
        QEFFORT_MODEL
    }

    /// check
    fn check(&self, e: Effort, quant_e: QEffort) {
        if e != EFFORT_LAST_CALL || quant_e != QEFFORT_MODEL {
            return;
        }
        self.beginCallDebug();
        let fm = self.getTermRegistry().getModel();
        // see if the negation of each quantified formula is satisfiable in
        // the model
        // eikon: the unused locals disj and visit are left out (see the
        // header).
        let nquant = fm.getNumAssertedQuantifiers();
        for i in 0..nquant {
            let q = fm.getAssertedQuantifier(i, None);
            if !self.getQuantifiersRegistry().hasOwnership(&q, self) {
                continue;
            }
            self.process(&q);
        }
        self.endCallDebug();
    }

    /// Check was complete for quantified formula q
    fn checkCompleteFor(&self, q: &Node) -> bool {
        self.d_quantChecked.borrow().contains(q)
    }

    /// identify
    fn identify(&self) -> String {
        "mbqi".to_string()
    }
}
