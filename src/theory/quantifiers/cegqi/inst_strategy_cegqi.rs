//! Port of src/theory/quantifiers/cegqi/inst_strategy_cegqi.{h,cpp}.
//!
//! Counterexample-guided quantifier instantiation.
//!
//! eikon: InstStrategyCegqi is a QuantifiersModule, so it implements that
//! trait, holding `QuantifiersModule_data` as `base` (docs/porting.md,
//! "Inheritance and virtual methods"). It is made by `Rc::new_cyclic`, so
//! that it can give the quantifiers registry (as owner) and its
//! instantiation rewriter a `Weak` to itself (`d_this`); the rewriter is in
//! an `Rc`, as `Instantiate` keeps a `Weak` to it. Its maps and flags are in
//! `RefCell`s and `Cell`s; its instantiators are `Rc`s, which are taken out
//! of the map before they run, and its decision strategies are `Rc`s, as the
//! decision manager keeps `Weak`s to them. The formulas that a
//! counterexample lemma depends on, and the quantified formulas within it,
//! are taken in the order of a hash set, as cvc5 takes them in the order of
//! an `std::unordered_set` (docs/porting.md, "Hash tables iterate in their
//! own order").
//!
//! Left out, for an option that safe mode refuses: nested quantifier
//! elimination (`--cegqi-nested-qe` has no support for proofs, so it
//! cannot be set in safe mode, and cvc5 never sets it), with `d_nestedQe`,
//! the proof generator `d_nqetpg` of its lemmas, and `processNestedQe`,
//! which does nothing without them. Left out, for an option value that safe
//! mode never has: `--cegqi-all` (expert, never set) is off, so `doCbqi`
//! does not pass it on. Left out, as nothing reads them
//! (docs/cvc5-changes.md, "Code that nothing reaches"): the flag
//! `d_cbqi_set_quant_inactive` and the formula being processed,
//! `d_curr_quant`.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::base::pointer::Pointer;
use crate::context::cdhashset::CDHashSet;
use crate::context::cdo::CDO;
use crate::expr::kind::Kind;
use crate::expr::node::Node;
use crate::expr::node_algorithm as expr;
use crate::expr::node_manager::NodeManager;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::theory::decision_manager::StrategyId;
use crate::theory::decision_strategy::{DecisionStrategy, DecisionStrategySingleton};
use crate::theory::incomplete_id::IncompleteId;
use crate::theory::inference_id::InferenceId;
use crate::theory::inference_manager_buffered::InferenceManagerBuffered;
use crate::theory::quantifiers::cegqi::ceg_instantiator::CegInstantiator;
use crate::theory::quantifiers::cegqi::ceg_utils::{CEG_HANDLED, CEG_UNHANDLED, CegHandledStatus};
use crate::theory::quantifiers::instantiate::InstantiationRewriter;
use crate::theory::quantifiers::quant_module::{
    QEFFORT_NONE, QEFFORT_STANDARD, QEffort, QuantifiersModule, QuantifiersModule_data,
};
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_registry::QuantifiersRegistry;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::quantifiers::term_util::InstConstantAttribute;
use crate::theory::theory::{EFFORT_LAST_CALL, Effort};
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::theory::theory_state::TheoryState;
use crate::util::hash::HashSet;
use crate::util::rational::Rational;

/// An instantiation rewriter based on the counterexample-guided instantiation
/// quantifiers module below.
pub struct InstRewriterCegqi {
    /// pointer to the parent of this class
    d_parent: Weak<InstStrategyCegqi>,
}

impl InstRewriterCegqi {
    pub fn new(p: &Weak<InstStrategyCegqi>) -> Self {
        Self {
            d_parent: p.clone(),
        }
    }
}

impl InstantiationRewriter for InstRewriterCegqi {
    /// Rewrite the instantiation via d_parent, based on virtual term
    /// substitution and nested quantifier elimination. Returns a TrustNode of
    /// kind REWRITE, corresponding to the rewrite and its proof generator.
    fn rewriteInstantiation(
        &self,
        _q: &Node,
        _terms: &[Node],
        inst: &Node,
        doVts: bool,
    ) -> TrustNode {
        self.d_parent.get().rewriteInstantiation(inst, doVts)
    }
}

/// Counterexample-guided quantifier instantiation module.
///
/// This class manages counterexample-guided instantiation strategies for all
/// asserted quantified formulas.
pub struct InstStrategyCegqi {
    base: QuantifiersModule_data,
    /// eikon: this module, for the registry and the rewriter (see the header).
    d_this: Weak<InstStrategyCegqi>,
    /// The instantiation rewriter object
    d_irew: Rc<InstRewriterCegqi>,
    /// incomplete check
    ///
    /// This is set to true during a full effort check if this strategy could
    /// not find an instantiation for at least one asserted quantified formula.
    d_incomplete_check: Cell<bool>,
    /// whether we have added cbqi lemma
    d_added_cbqi_lemma: CDHashSet<Node>,
    /// parent guards
    d_parent_quant: RefCell<BTreeMap<Node, Vec<Node>>>,
    d_children_quant: RefCell<BTreeMap<Node, Vec<Node>>>,
    d_active_quant: RefCell<BTreeMap<Node, bool>>,
    /// Whether cegqi handles each quantified formula.
    d_do_cbqi: RefCell<BTreeMap<Node, CegHandledStatus>>,
    /// The instantiator for each quantified formula q registered to this class.
    /// This object is responsible for finding instantiatons for q.
    d_cinst: RefCell<BTreeMap<Node, Rc<CegInstantiator>>>,
    /// The decision strategy for each quantified formula q registered to this
    /// class.
    d_dstrat: RefCell<BTreeMap<Node, Rc<dyn DecisionStrategy>>>,
    //---------------------- for vts delta minimization
    /// Whether we will use vts delta minimization. If this flag is true, we
    /// add lemmas on demand of the form delta < c^1, delta < c^2, ... where c
    /// is a small (< 1) constant. This heuristic is used in strategies where
    /// vts delta cannot be fully eliminated from assertions (for example, when
    /// using nested quantifiers and a non-innermost instantiation strategy).
    /// The same strategy applies for vts infinity, which we add lemmas of the
    /// form inf > (1/c)^1, inf > (1/c)^2, ....
    d_check_vts_lemma_lc: Cell<bool>,
    /// a multiplier used to make d_small_const even smaller over time
    d_small_const_multiplier: Node,
    /// a small constant, used as a coefficient above
    d_small_const: RefCell<Node>,
    /// whether we have initialized the lower bound on the free delta
    d_freeDeltaLb: CDO<bool>,
    //---------------------- end for vts delta minimization
    /// map from universal quantifiers to their counterexample literals
    d_ce_lit: RefCell<BTreeMap<Node, Node>>,
}

impl InstStrategyCegqi {
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        qim: &Weak<QuantifiersInferenceManager>,
        qr: &Weak<QuantifiersRegistry>,
        tr: &Weak<TermRegistry>,
    ) -> Rc<Self> {
        let base = QuantifiersModule_data::new(env, qs, qim, qr, tr);
        let d_small_const_multiplier = base
            .base
            .nodeManager()
            .mkConstReal(&(Rational::from(1) / Rational::from(1000000)));
        let d_added_cbqi_lemma = CDHashSet::new(&base.base.userContext());
        let d_freeDeltaLb = CDO::new(&base.base.userContext(), Some(&false));
        // eikon: nested quantifier elimination is left out (see the header).
        Rc::new_cyclic(|w: &Weak<InstStrategyCegqi>| Self {
            base,
            d_this: w.clone(),
            d_irew: Rc::new(InstRewriterCegqi::new(w)),
            d_incomplete_check: Cell::new(false),
            d_added_cbqi_lemma,
            d_parent_quant: RefCell::new(BTreeMap::new()),
            d_children_quant: RefCell::new(BTreeMap::new()),
            d_active_quant: RefCell::new(BTreeMap::new()),
            d_do_cbqi: RefCell::new(BTreeMap::new()),
            d_cinst: RefCell::new(BTreeMap::new()),
            d_dstrat: RefCell::new(BTreeMap::new()),
            d_check_vts_lemma_lc: Cell::new(false),
            d_small_const: RefCell::new(d_small_const_multiplier.clone()),
            d_small_const_multiplier,
            d_freeDeltaLb,
            d_ce_lit: RefCell::new(BTreeMap::new()),
        })
    }

    /// whether to do counterexample-guided instantiation for quantifier q
    pub fn doCbqi(&self, q: &Node) -> bool {
        let it = self.d_do_cbqi.borrow().get(q).copied();
        match it {
            None => {
                // eikon: cegqiAll is off (see the header).
                let ret = CegInstantiator::isCbqiQuant(q);
                self.d_do_cbqi.borrow_mut().insert(q.clone(), ret);
                ret != CEG_UNHANDLED
            }
            Some(s) => s != CEG_UNHANDLED,
        }
    }

    /// get instantiator for quantifier
    pub fn getInstantiator(&self, q: &Node) -> Rc<CegInstantiator> {
        if let Some(ci) = self.d_cinst.borrow().get(q) {
            return ci.clone();
        }
        let ci = Rc::new(CegInstantiator::new(
            &self.base.base.env(),
            q,
            &self.base.d_qstate,
            &self.base.d_qim,
            &self.base.d_qreg,
            &self.base.d_treg,
        ));
        self.d_cinst.borrow_mut().insert(q.clone(), ci.clone());
        ci
    }

    /// Rewrite the instantiation inst of quantified formula q for terms; return
    /// the result.
    ///
    /// We rewrite inst based on virtual term substitution and nested quantifier
    /// elimination. For details, see "Solving Quantified Linear Arithmetic via
    /// Counterexample-Guided Instantiation" FMSD 2017, Reynolds et al.
    ///
    /// Returns a TrustNode of kind REWRITE, corresponding to the rewrite and its
    /// proof generator.
    pub fn rewriteInstantiation(&self, inst: &Node, doVts: bool) -> TrustNode {
        let prevInst = inst.clone();
        let mut inst = inst.clone();
        if doVts {
            // do virtual term substitution
            inst = self.base.base.rewrite(&inst);
            let vtc = self.getTermRegistry().getVtsTermCache();
            inst = vtc.rewriteVtsSymbols(&inst);
        }
        if prevInst != inst {
            // not proof producing yet
            return TrustNode::mkTrustRewrite(&prevInst, &inst, None);
        }
        TrustNode::null()
    }

    /// get the instantiation rewriter object
    pub fn getInstRewriter(&self) -> Weak<dyn InstantiationRewriter> {
        let irew: Rc<dyn InstantiationRewriter> = self.d_irew.clone();
        Rc::downgrade(&irew)
    }

    /// register ce lemma
    fn registerCbqiLemma(&self, q: &Node) -> bool {
        if !self.hasAddedCbqiLemma(q) {
            let nm = self.base.base.nodeManager();
            self.d_added_cbqi_lemma.insert(q);
            // add cbqi lemma
            // get the counterexample literal
            let ceLit = self.getCounterexampleLiteral(q);
            let ceBody = self.getQuantifiersRegistry().getInstConstantBody(q);
            if !ceBody.isNull() {
                let qim = self.getInferenceManager();
                // add counterexample lemma
                let mut lem = nm.mkNode(Kind::OR, &vec![ceLit.negate(), ceBody.negate()]);
                // require any decision on cel to be phase=true
                qim.addPendingPhaseRequirement(&ceLit, true);
                // add counterexample lemma
                lem = self.base.base.rewrite(&lem);
                self.registerCounterexampleLemma(q, &lem);

                // compute dependencies between quantified formulas
                let mut ics = HashSet::default();
                expr::getSubtermsKind(Kind::INST_CONSTANT, q, &mut ics, None);
                self.d_parent_quant
                    .borrow_mut()
                    .insert(q.clone(), Vec::new());
                self.d_children_quant
                    .borrow_mut()
                    .insert(q.clone(), Vec::new());
                let mut dep = Vec::new();
                for ic in &ics {
                    let qi: Node = ic.getAttribute(InstConstantAttribute);
                    let isNew = !self.d_parent_quant.borrow()[q].contains(&qi);
                    if isNew {
                        self.d_parent_quant
                            .borrow_mut()
                            .get_mut(q)
                            .expect("set above")
                            .push(qi.clone());
                        self.d_children_quant
                            .borrow_mut()
                            .entry(qi.clone())
                            .or_default()
                            .push(q.clone());
                        // may not have added the CEX lemma, but the literal is
                        // created by the following call regardless. One rare
                        // case where this can happen is if both sygus-inst and
                        // CEGQI are being run in parallel, and a parent
                        // quantified formula is not handled by CEGQI, but a
                        // child is.
                        let qicel = self.getCounterexampleLiteral(&qi);
                        dep.push(qi);
                        dep.push(qicel);
                    }
                }
                if !dep.is_empty() {
                    // This lemma states that if the child is active, then the
                    // parent must be asserted, in particular G => Q where G is
                    // the CEX literal for the child and Q is the parent.
                    let dep_lemma = nm.mkNode(Kind::IMPLIES, (&ceLit, &nm.mkNode(Kind::AND, &dep)));
                    qim.lemma(&dep_lemma, InferenceId::QUANTIFIERS_CEGQI_CEX_DEP, None);
                }

                // must register all sub-quantifiers of counterexample lemma,
                // register their lemmas
                let mut quants = HashSet::default();
                // do not get nested quantified formulas
                expr::getSubtermsKind(Kind::FORALL, &lem, &mut quants, Some(false));
                for ql in &quants {
                    if self.doCbqi(ql) {
                        self.registerCbqiLemma(ql);
                    }
                }
            }
            // The decision strategy for this quantified formula ensures that
            // its counterexample literal is decided on first. It is
            // user-context dependent.
            let itds = self.d_dstrat.borrow().get(q).cloned();
            let dlds = match itds {
                None => {
                    let qs = self.getState();
                    let ds: Rc<dyn DecisionStrategy> = Rc::new(DecisionStrategySingleton::new(
                        &self.base.base.env(),
                        "CexLiteral",
                        &ceLit,
                        qs.getValuation(),
                    ));
                    self.d_dstrat.borrow_mut().insert(q.clone(), ds.clone());
                    ds
                }
                Some(ds) => ds,
            };
            // it is appended to the list of strategies
            self.getInferenceManager()
                .getDecisionManager()
                .expect("a decision manager")
                .registerStrategy(StrategyId::STRAT_QUANT_CEGQI_FEASIBLE, &dlds, None);
            true
        } else {
            false
        }
    }

    /// register counterexample lemma
    ///
    /// This is called when we have constructed lem, the negation of the body of
    /// quantified formula q, skolemized with the instantiation constants of q.
    /// This function is used for setting up the proper information in the
    /// instantiator for q.
    fn registerCounterexampleLemma(&self, q: &Node, lem: &Node) {
        // must register with the instantiator
        // must explicitly remove ITEs so that we record dependencies
        let qreg = self.getQuantifiersRegistry();
        let mut ce_vars = Vec::new();
        for i in 0..qreg.getNumInstantiationConstants(q) {
            ce_vars.push(qreg.getInstantiationConstant(q, i));
        }
        // send the lemma
        let qim = self.getInferenceManager();
        qim.lemma(lem, InferenceId::QUANTIFIERS_CEGQI_CEX, None);
        // get the preprocessed form of the lemma we just sent
        let mut skolems = Vec::new();
        let mut skAsserts = Vec::new();
        let qs = self.getState();
        let mut ppLem =
            qs.getValuation()
                .getPreprocessedTerm(lem, Some(&mut skAsserts), Some(&mut skolems));
        let mut lemp = vec![ppLem];
        lemp.extend(skAsserts);
        ppLem = self.base.base.nodeManager().mkAnd(&lemp);
        let mut auxLems = Vec::new();
        let cinst = self.getInstantiator(q);
        cinst.registerCounterexampleLemma(&ppLem, &mut ce_vars, &mut auxLems);
        for auxLem in &auxLems {
            qim.addPendingLemma(
                auxLem,
                InferenceId::QUANTIFIERS_CEGQI_CEX_AUX,
                None,
                None,
                None,
            );
        }
    }

    /// has added cbqi lemma
    fn hasAddedCbqiLemma(&self, q: &Node) -> bool {
        self.d_added_cbqi_lemma.contains(q)
    }

    /// process functions
    fn process(&self, q: &Node, e: i32) {
        // eikon: nested quantifier elimination is left out (see the header).
        // run the check
        if e == 0 {
            let cinst = self.getInstantiator(q);
            // eikon: d_curr_quant, which nothing reads, is left out (see the
            // header).
            if !cinst.check() {
                self.d_incomplete_check.set(true);
            }
        }

        // now, process the bounding lemmas for virtual terms
        let nm = self.base.base.nodeManager();
        let vtc = self.getTermRegistry().getVtsTermCache();
        let qim = self.getInferenceManager();
        if e == 0 {
            // if the check was incomplete, process bounds at next effort level
            self.d_check_vts_lemma_lc.set(self.d_incomplete_check.get());
            // process the lower bound for free delta immediately
            let delta = vtc.getVtsDelta(Some(true), Some(false));
            if !delta.isNull() && !*self.d_freeDeltaLb.get() {
                self.d_freeDeltaLb.set(&true);
                let zero = nm.mkConstReal(&Rational::from(0));
                let delta_lem = nm.mkNode(Kind::GT, (&delta, &zero));
                qim.lemma(
                    &delta_lem,
                    InferenceId::QUANTIFIERS_CEGQI_VTS_LB_DELTA,
                    None,
                );
            }
        } else if e == 1 {
            // minimize the free delta heuristically on demand
            if self.d_check_vts_lemma_lc.get() {
                self.d_check_vts_lemma_lc.set(false);
                let sc = nm.mkNode(
                    Kind::MULT,
                    (
                        &*self.d_small_const.borrow(),
                        &self.d_small_const_multiplier,
                    ),
                );
                let sc = self.base.base.rewrite(&sc);
                *self.d_small_const.borrow_mut() = sc.clone();
                // heuristic for now, until we know how to do nested
                // quantification
                let delta = vtc.getVtsDelta(Some(true), Some(false));
                if !delta.isNull() {
                    let delta_lem_ub = nm.mkNode(Kind::LT, (&delta, &sc));
                    qim.lemma(
                        &delta_lem_ub,
                        InferenceId::QUANTIFIERS_CEGQI_VTS_UB_DELTA,
                        None,
                    );
                }
                let mut inf = Vec::new();
                vtc.getVtsTerms(&mut inf, Some(true), Some(false), Some(false));
                for i in &inf {
                    let inf_lem_lb = nm.mkNode(
                        Kind::GT,
                        (
                            i,
                            &nm.mkConstReal(&(Rational::from(1) / &*sc.getConst::<Rational>())),
                        ),
                    );
                    qim.lemma(&inf_lem_lb, InferenceId::QUANTIFIERS_CEGQI_VTS_LB_INF, None);
                }
            }
        }
    }

    /// Get counterexample literal. This is the fresh Boolean variable whose
    /// semantics is "there exists a set of values for which the body of
    /// quantified formula q does not hold". These literals are cached by this
    /// class.
    fn getCounterexampleLiteral(&self, q: &Node) -> Node {
        if let Some(l) = self.d_ce_lit.borrow().get(q) {
            return l.clone();
        }
        let nm = self.base.base.nodeManager();
        let g = NodeManager::mkDummySkolem("g", &nm.booleanType(), None);
        // ensure that it is a SAT literal
        let ceLit = self.getState().getValuation().ensureLiteral(&g);
        self.d_ce_lit.borrow_mut().insert(q.clone(), ceLit.clone());
        ceLit
    }
}

impl QuantifiersModule for InstStrategyCegqi {
    fn QuantifiersModule_data(&self) -> &QuantifiersModule_data {
        &self.base
    }

    /// needs check at effort
    fn needsCheck(&self, e: Effort) -> bool {
        e >= EFFORT_LAST_CALL
    }

    /// needs model at effort
    fn needsModel(&self, _e: Effort) -> QEffort {
        let fm = self.getTermRegistry().getModel();
        let nquant = fm.getNumAssertedQuantifiers();
        for i in 0..nquant {
            let q = fm.getAssertedQuantifier(i, None);
            if self.doCbqi(&q) {
                return QEFFORT_STANDARD;
            }
        }
        QEFFORT_NONE
    }

    /// reset round
    fn reset_round(&self, _effort: Effort) {
        // eikon: d_cbqi_set_quant_inactive, which nothing reads, is left out
        // (see the header).
        self.d_incomplete_check.set(false);
        self.d_active_quant.borrow_mut().clear();
        // check if any cbqi lemma has not been added yet
        let fm = self.getTermRegistry().getModel();
        let qs = self.getState();
        let nquant = fm.getNumAssertedQuantifiers();
        for i in 0..nquant {
            let q = fm.getAssertedQuantifier(i, None);
            // it is not active if it corresponds to a rewrite rule: we will
            // process in rewrite engine
            if self.doCbqi(&q) && fm.isQuantifierActive(&q) {
                self.d_active_quant.borrow_mut().insert(q.clone(), true);
                let cel = self.getCounterexampleLiteral(&q);
                let mut value = false;
                if qs.getValuation().hasSatValue(&cel, Some(&mut value))
                    && !value
                    && !qs.getValuation().isDecision(&cel)
                {
                    // eikon: cvc5 only traces a warning when the literal is
                    // false by a decision.
                    fm.setQuantifierActive(&q, false);
                    self.d_active_quant.borrow_mut().remove(&q);
                }
            }
        }

        // refinement: only consider innermost active quantified formulas
        if self
            .base
            .base
            .options()
            .borrow()
            .quantifiers()
            .cegqiInnermost
            && !self.d_children_quant.borrow().is_empty()
            && !self.d_active_quant.borrow().is_empty()
        {
            let mut ninner = Vec::new();
            {
                let active = self.d_active_quant.borrow();
                let children = self.d_children_quant.borrow();
                for q in active.keys() {
                    if let Some(cs) = children.get(q) {
                        if cs.iter().any(|c| active.contains_key(c)) {
                            ninner.push(q.clone());
                        }
                    }
                }
            }
            for q in &ninner {
                Assert!(self.d_active_quant.borrow().contains_key(q));
                self.d_active_quant.borrow_mut().remove(q);
            }
            Assert!(!self.d_active_quant.borrow().is_empty());
        }
        self.d_check_vts_lemma_lc.set(false);
    }

    /// check
    fn check(&self, _e: Effort, quant_e: QEffort) {
        if quant_e == QEFFORT_STANDARD {
            let qs = self.getState();
            Assert!(!qs.isInConflict());
            if self.d_active_quant.borrow().is_empty() {
                return;
            }
            self.beginCallDebug();
            let qim = self.getInferenceManager();
            let lastWaiting = qim.numPendingLemmas();
            let active: Vec<Node> = self.d_active_quant.borrow().keys().cloned().collect();
            for ee in 0..=1 {
                for q in &active {
                    if self
                        .getQuantifiersRegistry()
                        .getQuantAttributes()
                        .isQuantElimPartial(q)
                    {
                        self.d_incomplete_check.set(true);
                    }
                    self.process(q, ee);
                    if qs.isInConflict() {
                        break;
                    }
                }
                if qs.isInConflict() || qim.numPendingLemmas() > lastWaiting {
                    break;
                }
            }
            self.endCallDebug();
        }
    }

    /// check complete
    fn checkComplete(&self, incId: &mut IncompleteId) -> bool {
        if self.d_incomplete_check.get() {
            *incId = IncompleteId::QUANTIFIERS_CEGQI;
            false
        } else {
            true
        }
    }

    /// check complete for quantified formula
    fn checkCompleteFor(&self, q: &Node) -> bool {
        match self.d_do_cbqi.borrow().get(q) {
            Some(s) => *s != CEG_UNHANDLED,
            None => false,
        }
    }

    /// check ownership
    fn checkOwnership(&self, q: &Node) {
        let qreg = self.getQuantifiersRegistry();
        if qreg.getOwner(q).is_none() && self.doCbqi(q) && self.d_do_cbqi.borrow()[q] == CEG_HANDLED
        {
            // take full ownership of the quantified formula
            let m: Weak<dyn QuantifiersModule> = self.d_this.clone();
            qreg.setOwner(q, &m, None);
        }
    }

    /// identify
    fn identify(&self) -> String {
        "cegqi".to_owned()
    }

    /// pre-register quantifier
    fn preRegisterQuantifier(&self, q: &Node) {
        // eikon: nested quantifier elimination is left out (see the header).
        // register the cbqi lemma
        if self.doCbqi(q) {
            self.registerCbqiLemma(q);
        }
    }
}
