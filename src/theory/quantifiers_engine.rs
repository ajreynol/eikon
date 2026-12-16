//! Port of src/theory/quantifiers_engine.{h,cpp}.
//!
//! Theory instantiator, Instantiation Engine classes.
//!
//! The quantifiers state, inference manager and registries, which the
//! quantifiers theory owns, are `Weak`s, as is the theory engine. The model
//! builder is in an `Rc`, which this class owns; the model, which the model
//! builder owns, is a `Weak`. The utilities and modules, which others own,
//! are `Weak`s too. The calls that may come back into this class (sending
//! lemmas, checking the modules) are made with no borrow of its members
//! held.
//!
//! Left out:
//! - `d_pnm`, set and never read (see "Code that nothing reaches" in
//!   docs/cvc5-changes.md), and so the constructor's argument that sets it;
//! - in `ppNotifyAssertions`, the case of `--inst-max-level`, which is expert,
//!   so it is always -1;
//! - `declareOracleFun` and `getOracleFuns`, as `--oracles` is expert, so the
//!   oracle engine they ask for never exists;
//! - `debugPrintModel` of the instantiation module, which only traces;
//! - in the constructor, the test for `--fmf-mbqi=trust`: `--fmf-mbqi` is
//!   expert, and cvc5 sets it only to `none`, so it is `fmc` or `none`.
//!
//! Trace output is omitted, as in the safe build.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::context::cdhashmap::CDHashMap;
use crate::context::cdhashset::CDHashSet;
use crate::expr::node::{Node, TNode};
use crate::options::{FmfMbqiMode, TermDbMode};
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::incomplete_id::IncompleteId;
use crate::theory::inference_id::InferenceId;
use crate::theory::inference_manager_buffered::InferenceManagerBuffered;
use crate::theory::lemma_property::LemmaProperty;
use crate::theory::quantifiers::first_order_model::FirstOrderModel;
use crate::theory::quantifiers::fmf::full_model_check::FullModelChecker;
use crate::theory::quantifiers::fmf::model_builder::{QModelBuilder, QModelBuilder_data};
use crate::theory::quantifiers::quant_module::{
    QEFFORT_CONFLICT, QEFFORT_LAST_CALL, QEFFORT_MODEL, QEFFORT_NONE, QEffort, QuantifiersModule,
};
use crate::theory::quantifiers::quant_util::QuantifiersUtil;
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_modules::QuantifiersModules;
use crate::theory::quantifiers::quantifiers_registry::QuantifiersRegistry;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::sygus::term_database_sygus::TermDbSygus;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::theory::{EFFORT_FULL, EFFORT_LAST_CALL, EFFORT_STANDARD, Effort};
use crate::theory::theory_engine::TheoryEngine;
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::theory::theory_state::TheoryState;
use crate::theory::uf::equality_engine_iterator::{EqClassIterator, EqClassesIterator};
use crate::util::statistics_stats::CodeTimer;
use crate::{AlwaysAssert, Assert, DebugUnhandled, Kind};

/// The quantifiers engine, which is responsible for running the modules and
/// utilities of the quantifiers theory.
pub struct QuantifiersEngine {
    base: EnvObj,
    /// Reference to the state of the quantifiers engine
    d_qstate: Weak<QuantifiersState>,
    /// Reference to the quantifiers inference manager
    d_qim: Weak<QuantifiersInferenceManager>,
    /// Pointer to theory engine object
    d_te: RefCell<Option<Weak<TheoryEngine>>>,
    /// vector of utilities for quantifiers
    d_util: RefCell<Vec<Weak<dyn QuantifiersUtil>>>,
    /// vector of modules for quantifiers
    d_modules: RefCell<Vec<Weak<dyn QuantifiersModule>>>,
    //------------- quantifiers utilities
    /// The quantifiers registry
    d_qreg: Weak<QuantifiersRegistry>,
    /// The term registry
    d_treg: Weak<TermRegistry>,
    /// model builder
    d_builder: Rc<dyn QModelBuilder>,
    /// extended model object
    d_model: Weak<dyn FirstOrderModel>,
    //------------- end quantifiers utilities
    /// The modules utility, which contains all of the quantifiers modules.
    d_qmodules: RefCell<Option<QuantifiersModules>>,
    /// quantifiers that have been registered
    d_quants: RefCell<BTreeMap<Node, bool>>,
    /// The set of quantified formulas that have been pre-registered
    d_quants_prereg: CDHashSet<Node>,
    /// quantifiers reduced
    d_quants_red: CDHashMap<Node, bool>,
    /// Number of rounds we have instantiated
    d_numInstRoundsLemma: Cell<u32>,
}

impl QuantifiersEngine {
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        qr: &Weak<QuantifiersRegistry>,
        tr: &Weak<TermRegistry>,
        qim: &Weak<QuantifiersInferenceManager>,
    ) -> Self {
        let base = EnvObj::new(env);
        let (fmfBound, stringExp, finiteModelFind, mmode) = {
            let opts = base.options();
            let opts = opts.borrow();
            (
                opts.quantifiers().fmfBound,
                opts.strings().stringExp,
                opts.quantifiers().finiteModelFind,
                opts.quantifiers().fmfMbqiMode,
            )
        };
        // Finite model finding requires specialized ways of building the model.
        // We require constructing the model here, since it is required for
        // initializing the CombinationEngine and the rest of quantifiers engine.
        let d_builder: Rc<dyn QModelBuilder> =
            if fmfBound || stringExp || (finiteModelFind && mmode == FmfMbqiMode::FMC) {
                Rc::new(FullModelChecker::new(env, qs, qim, qr, tr))
            } else {
                Rc::new(QModelBuilder_data::new(env, qs, qim, qr, tr))
            };
        // set the model object
        d_builder.finishInit();
        let model = d_builder.getModel();

        // Finish initializing the term registry by hooking it up to the model and the
        // inference manager. The former is required since theories are not given
        // access to the model in their constructors currently.
        // The latter is required due to a cyclic dependency between the term
        // database and the instantiate module. Term database needs inference manager
        // since it sends out lemmas when term indexing is inconsistent, instantiate
        // needs term database for entailment checks.
        let treg = tr.get();
        treg.finishInit(&Rc::downgrade(&model), qim);

        // initialize the utilities
        let qimr = qim.get();
        let eq = model.getEqualityQuery();
        let d_util: Vec<Weak<dyn QuantifiersUtil>> = vec![
            Rc::downgrade(&eq) as Weak<dyn QuantifiersUtil>,
            // quantifiers registry must come before the remaining utilities
            qr.clone() as Weak<dyn QuantifiersUtil>,
            Rc::downgrade(&treg.getTermDatabase()) as Weak<dyn QuantifiersUtil>,
            Rc::downgrade(&qimr.getInstantiate()) as Weak<dyn QuantifiersUtil>,
            Rc::downgrade(&treg.getTermPools()) as Weak<dyn QuantifiersUtil>,
            Rc::downgrade(&treg.getInstEvaluatorManager()) as Weak<dyn QuantifiersUtil>,
        ];
        let userContext = base.userContext();
        Self {
            d_qstate: qs.clone(),
            d_qim: qim.clone(),
            d_te: RefCell::new(None),
            d_util: RefCell::new(d_util),
            d_modules: RefCell::new(Vec::new()),
            d_qreg: qr.clone(),
            d_treg: tr.clone(),
            d_model: Rc::downgrade(&model),
            d_builder,
            d_qmodules: RefCell::new(None),
            d_quants: RefCell::new(BTreeMap::new()),
            d_quants_prereg: CDHashSet::new(&userContext),
            d_quants_red: CDHashMap::new(&userContext),
            d_numInstRoundsLemma: Cell::new(0),
            base,
        }
    }

    fn qstate(&self) -> Rc<QuantifiersState> {
        self.d_qstate.get()
    }

    fn qim(&self) -> Rc<QuantifiersInferenceManager> {
        self.d_qim.get()
    }

    fn qreg(&self) -> Rc<QuantifiersRegistry> {
        self.d_qreg.get()
    }

    fn treg(&self) -> Rc<TermRegistry> {
        self.d_treg.get()
    }

    fn model(&self) -> Rc<dyn FirstOrderModel> {
        self.d_model.get()
    }

    fn te(&self) -> Rc<TheoryEngine> {
        self.d_te
            .borrow()
            .as_ref()
            .expect("QuantifiersEngine::finishInit")
            .get()
    }

    /// The utilities, which the engine lends for the call.
    fn utils(&self) -> Vec<Rc<dyn QuantifiersUtil>> {
        self.d_util.borrow().iter().map(Pointer::get).collect()
    }

    /// The modules, which the engine lends for the call.
    fn modules(&self) -> Vec<Rc<dyn QuantifiersModule>> {
        self.d_modules.borrow().iter().map(Pointer::get).collect()
    }

    /// Get the quantifiers registry
    pub fn getQuantifiersRegistry(&self) -> Rc<QuantifiersRegistry> {
        self.qreg()
    }

    //---------------------- utilities
    /// get the model builder
    pub fn getModelBuilder(&self) -> Rc<dyn QModelBuilder> {
        self.d_builder.clone()
    }
    //---------------------- end utilities

    // !!!!!!!!!!!!!! temporary (project #15)

    /// get the sygus term database, if there is one
    pub fn getTermDatabaseSygus(&self) -> Option<Rc<TermDbSygus>> {
        self.treg().getTermDatabaseSygus()
    }
    // !!!!!!!!!!!!!!

    /// presolve
    pub fn presolve(&self) {
        self.d_numInstRoundsLemma.set(0);
        self.qim().clearPending();
        for u in self.utils() {
            u.presolve();
        }
        for mdl in self.modules() {
            mdl.presolve();
        }
    }

    /// notify preprocessed assertion
    pub fn ppNotifyAssertions(&self, assertions: &[Node]) {
        // eikon: the case of --inst-max-level is left out (see the header).
        // notify all modules
        for mdl in self.modules() {
            mdl.ppNotifyAssertions(assertions);
        }
        if self.base.options().borrow().quantifiers().mbqi {
            // may need to be notified of assertions, for mbqi-enum
            // (the loop above has notified it already, and this second call
            // changes nothing: docs/cvc5-changes.md, "Code that nothing
            // reaches")
            let mi = self
                .d_qmodules
                .borrow()
                .as_ref()
                .and_then(|m| m.d_mbqi.clone())
                .expect("--mbqi makes the module");
            mi.ppNotifyAssertions(assertions);
        }
    }

    /// check at level
    pub fn check(&self, e: Effort) {
        let mut setModelUnsoundId = IncompleteId::NONE;
        self.checkInternal(e, &mut setModelUnsoundId);
        // SAT case
        if e == EFFORT_LAST_CALL && !self.qstate().getValuation().needCheck() {
            // if we are about to say "unknown", see if anything can be done as a last
            // resort to avoid this
            if setModelUnsoundId != IncompleteId::NONE && self.shouldRecheck(e, setModelUnsoundId) {
                // We simply mark the output channel is used, which will ensure we are
                // called again to check.
                // We do this instead of checking again here since some modules (e.g. fmf)
                // assume that models are only built once per last call effort check.
                self.qim().markUsed();
            } else if setModelUnsoundId != IncompleteId::NONE {
                self.qim().setModelUnsound(setModelUnsoundId);
            }
            // eikon: the debug print of the instantiations is left out (see the
            // header).
        }
        self.qim().clearPending();
    }

    /// Should we recheck? This is called when we are about to answer
    /// "unknown" for the given reason.
    fn shouldRecheck(&self, _e: Effort, setModelUnsoundId: IncompleteId) -> bool {
        // special case: IncompleteId::QUANTIFIERS_RECORDED_INST indicates we wish
        // to intentionally answer unknown for partial quantifier elimination
        if setModelUnsoundId == IncompleteId::QUANTIFIERS_RECORDED_INST {
            return false;
        }
        let (sygus, termDbMode) = {
            let opts = self.base.options();
            let opts = opts.borrow();
            (opts.quantifiers().sygus, opts.quantifiers().termDbMode)
        };
        // do not recheck with sygus
        if sygus {
            return false;
        }
        // If the term database mode is relevant, we instead now mark all terms
        // as relevant.
        if termDbMode == TermDbMode::RELEVANT_ALL_DELAY {
            let tdb = self.treg().getTermDatabase();
            let ee = self
                .qstate()
                .getEqualityEngine()
                .expect("the quantifiers state has an equality engine");
            Assert!(ee.consistent());
            let mut recheck = false;
            for eqc in EqClassesIterator::new(&ee) {
                for n in EqClassIterator::new(&TNode::from(&eqc), &ee) {
                    // to ensure we saturate, we only recheck if at least one new term
                    // was added to the term database
                    if !tdb.hasTermCurrent(&n, None) {
                        tdb.setHasTerm(&n);
                        recheck = true;
                    }
                }
            }
            return recheck;
        }
        false
    }

    /// check internal, which returns the reason for model unsoundness in
    /// setModelUnsoundId, if any.
    fn checkInternal(&self, e: Effort, setModelUnsoundId: &mut IncompleteId) {
        let qstate = self.qstate();
        let qim = self.qim();
        let stats = qstate.getStats();
        let _codeTimer = CodeTimer::new(&stats.d_time, None);
        let ee = qstate.getEqualityEngine();
        Assert!(ee.is_some());
        if ee.is_some_and(|ee| !ee.consistent()) {
            return;
        }
        if qstate.isInConflict() {
            if e < EFFORT_LAST_CALL {
                // this can happen in rare cases when quantifiers is the first to realize
                // there is a quantifier-free conflict, for example, when it discovers
                // disequal and congruent terms in the master equality engine during
                // term indexing. In such cases, quantifiers reports a "conflicting lemma"
                // that is, one that is entailed to be false by the current assignment.
                // If this lemma is not a SAT conflict, we may get another call to full
                // effort check and the quantifier-free solvers still haven't realized
                // there is a conflict. In this case, we return, trusting that theory
                // combination will do the right thing (split on equalities until there is
                // a conflict at the quantifier-free level).
                return;
            }
            // we reported what we thought was a conflicting lemma, but now we have
            // gotten a check at LAST_CALL effort, indicating that the lemma we reported
            // was not conflicting. This should never happen, but in production mode, we
            // proceed with the check.
            DebugUnhandled!();
        }
        let mut needsCheck = qim.hasPendingLemma();
        let mut needsModelE = QEFFORT_NONE;
        let mut qm: Vec<Rc<dyn QuantifiersModule>> = Vec::new();
        let model = self.model();
        if model.checkNeeded() {
            // always need to check at or above last call
            needsCheck = needsCheck || e >= EFFORT_LAST_CALL;
            for mdl in self.modules() {
                if mdl.needsCheck(e) {
                    needsCheck = true;
                    // can only request model at last call since theory combination can find
                    // inconsistencies
                    if e >= EFFORT_LAST_CALL {
                        let me = mdl.needsModel(e);
                        needsModelE = if me < needsModelE { me } else { needsModelE };
                    }
                    qm.push(mdl);
                }
            }
        }

        qim.reset();
        let instMaxRounds = self.base.options().borrow().quantifiers().instMaxRounds;
        if instMaxRounds >= 0 && i64::from(self.d_numInstRoundsLemma.get()) >= instMaxRounds {
            needsCheck = false;
            *setModelUnsoundId = IncompleteId::QUANTIFIERS_MAX_INST_ROUNDS;
        }

        if needsCheck {
            // flush previous lemmas (for instance, if was interrupted), or other lemmas
            // to process
            qim.doPending();
            if qim.hasSentLemma() {
                return;
            }

            // reset utilities
            for util in self.utils() {
                if !util.reset(e) {
                    qim.doPending();
                    if qim.hasSentLemma() {
                        return;
                    } else {
                        // should only fail reset if added a lemma
                        DebugUnhandled!();
                    }
                }
            }

            // reset the model
            model.reset_round();

            // Reset the modules. At standard effort, we only reset the modules that
            // are checked in this round. Otherwise, we reset all modules, since some
            // modules compute information in their reset that is used by others, e.g.
            // cegqi marks quantified formulas whose counterexample literal is false as
            // inactive.
            let rqm = if e == EFFORT_STANDARD {
                qm.clone()
            } else {
                self.modules()
            };
            for mdl in &rqm {
                mdl.reset_round(e);
            }
            // reset may have added lemmas
            qim.doPending();
            if qim.hasSentLemma() {
                return;
            }

            if e == EFFORT_LAST_CALL {
                stats.d_instantiation_rounds_lc.inc();
            } else if e == EFFORT_FULL {
                stats.d_instantiation_rounds.inc();
            }
            for qef in (QEFFORT_CONFLICT as u32)..=(QEFFORT_LAST_CALL as u32) {
                let quant_e = QEffort::from_u32(qef);
                // Force the theory engine to build the model if any module requested it.
                if needsModelE == quant_e && !self.te().buildModel() {
                    // If we failed to build the model, flush all pending lemmas and
                    // finish.
                    qim.doPending();
                    break;
                }
                if !qim.hasSentLemma() {
                    // check each module
                    for mdl in &qm {
                        mdl.check(e, quant_e);
                        if qstate.isInConflict() {
                            break;
                        }
                    }
                    // flush all current lemmas
                    qim.doPending();
                }
                // If we have added a lemma, stop. We also stop if we are in conflict.
                // In very rare cases, it may be the case that quantifiers knows there
                // is a conflict without adding a lemma, e.g. if it sent a duplicate
                // QUANTIFIERS_TDB_DEQ_CONG lemma, which can occur if it has detected
                // a quantifier-free conflict during term indexing but the quantifier
                // free theories haven't caused a backtrack yet. This should never happen
                // at LAST_CALL effort.
                if qim.hasSentLemma() || qstate.isInConflict() {
                    Assert!(qim.hasSentLemma() || e != EFFORT_LAST_CALL);
                    break;
                } else if quant_e == QEFFORT_CONFLICT {
                    // increment the instantiation round counter only if we did not find a
                    // conflict or lemma at QEFFORT_CONFLICT above.
                    qstate.incrementInstRoundCounters(e);
                } else if quant_e == QEFFORT_MODEL && e == EFFORT_LAST_CALL {
                    // sources of incompleteness
                    for util in self.utils() {
                        util.checkComplete(setModelUnsoundId);
                    }
                    if qstate.isInConflict() {
                        // we reported a conflicting lemma, should return
                        *setModelUnsoundId = IncompleteId::QUANTIFIERS;
                    }
                    // if we have a chance not to set incomplete
                    if *setModelUnsoundId == IncompleteId::NONE {
                        // check if we should set the incomplete flag
                        for mdl in self.modules() {
                            if !mdl.checkComplete(setModelUnsoundId) {
                                break;
                            }
                        }
                        if *setModelUnsoundId == IncompleteId::NONE {
                            // look at individual quantified formulas, one module must claim
                            // completeness for each one
                            let qreg = self.qreg();
                            for i in 0..model.getNumAssertedQuantifiers() {
                                let mut hasCompleteM = false;
                                let q = model.getAssertedQuantifier(i, None);
                                if let Some(qmd) = qreg.getOwner(&q) {
                                    hasCompleteM = qmd.checkCompleteFor(&q);
                                } else {
                                    for mdl in self.modules() {
                                        if mdl.checkCompleteFor(&q) {
                                            hasCompleteM = true;
                                            break;
                                        }
                                    }
                                }
                                if !hasCompleteM {
                                    *setModelUnsoundId = IncompleteId::QUANTIFIERS;
                                    break;
                                }
                            }
                        }
                    }
                    // if setModelUnsoundId is not set, we will answer SAT, otherwise we
                    // will run at quant_e QEFFORT_LAST_CALL
                    if *setModelUnsoundId == IncompleteId::NONE {
                        break;
                    }
                }
            }
            if qim.hasSentLemma() {
                qim.getInstantiate().notifyEndRound();
                self.d_numInstRoundsLemma
                    .set(self.d_numInstRoundsLemma.get() + 1);
            }
        } else {
            // increment counter
            qstate.incrementInstRoundCounters(e);
        }
    }

    /// Notify that theories were combined
    pub fn notifyCombineTheories(&self) {
        // If allowing theory combination to happen at most once between instantiation
        // rounds, this would reset d_ierCounter to 1 and d_ierCounterLastLc to -1
        // in quantifiers state.
    }

    /// preRegister quantifier
    ///
    /// This function is called after registerQuantifier for quantified formulas
    /// that are pre-registered to the quantifiers theory.
    pub fn preRegisterQuantifier(&self, q: &Node) {
        if self.d_quants_prereg.contains(q) {
            return;
        }
        self.d_quants_prereg.insert(q);
        // try to reduce
        if self.reduceQuantifier(q) {
            // if we can reduce it, nothing left to do
            return;
        }
        // ensure that it is registered
        self.registerQuantifierInternal(q);
        // register with each module
        for mdl in self.modules() {
            mdl.preRegisterQuantifier(q);
        }
        // flush the lemmas
        self.qim().doPending();
    }

    /// assert universal quantifier
    pub fn assertQuantifier(&self, f: &Node, pol: bool) {
        if self.reduceQuantifier(f) {
            // if we can reduce it, nothing left to do
            return;
        }
        if !pol {
            // do skolemization
            let qim = self.qim();
            let lem = qim.getSkolemize().process(f);
            if !lem.isNull() {
                qim.trustedLemma(
                    &lem,
                    InferenceId::QUANTIFIERS_SKOLEMIZE,
                    Some(LemmaProperty::NEEDS_JUSTIFY),
                );
            }
            return;
        }
        // ensure the quantified formula is registered
        self.registerQuantifierInternal(f);
        // assert it to each module
        self.model().assertQuantifier(f);
        for mdl in self.modules() {
            mdl.assertNode(f);
        }
        // add term to the registry
        let body = self.qreg().getInstConstantBody(f);
        self.treg().addQuantifierBody(&TNode::from(&body));
    }

    /// notification when master equality engine is updated
    pub fn eqNotifyNewClass(&self, t: &TNode) {
        self.treg().eqNotifyNewClass(t);
    }

    /// Notify that a fact was asserted internally by a theory (e.g. from
    /// the equality engine); its terms become relevant to the term database.
    pub fn notifyInternalFact(&self, atom: &TNode) {
        self.treg().getTermDatabase().setHasTerm(&Node::from(atom));
    }

    /// mark relevant quantified formula, this will indicate it should be checked
    /// before the others
    pub fn markRelevant(&self, q: &Node) {
        self.model().markRelevant(q);
    }

    /// Get the name of quantified formula q, which is the name it was given
    /// by the user, or a fresh one if it has none.
    pub fn getNameForQuant(&self, q: &Node) -> Node {
        self.qreg().getNameForQuant(q)
    }

    /// Get name for the quantified formula q, which returns true if the
    /// quantified formula has a name or if req is false.
    pub fn getNameForQuant_out(&self, q: &Node, name: &mut Node, req: Option<bool>) -> bool {
        self.qreg().getNameForQuant_out(q, name, req)
    }

    //----------user interface for instantiations (see quantifiers/instantiate.h)
    /// get list of quantified formulas that were instantiated
    pub fn getInstantiatedQuantifiedFormulas(&self, qs: &mut Vec<Node>) {
        self.qim()
            .getInstantiate()
            .getInstantiatedQuantifiedFormulas(qs);
    }

    /// get instantiation term vectors
    pub fn getInstantiationTermVectors(&self, q: &Node, tvecs: &mut Vec<Vec<Node>>) {
        self.qim()
            .getInstantiate()
            .getInstantiationTermVectors(q, tvecs);
    }

    pub fn getInstantiationTermVectors_all(&self, insts: &mut BTreeMap<Node, Vec<Vec<Node>>>) {
        self.qim()
            .getInstantiate()
            .getInstantiationTermVectors_all(insts);
    }

    /// Get instantiations for quantified formula q. If q is (forall ((x T)) (P
    /// x)), this is a list of the form (P t1) ... (P tn) for ground terms ti.
    pub fn getInstantiations(&self, q: &Node, insts: &mut Vec<Node>) {
        self.qim().getInstantiate().getInstantiations(q, insts);
    }

    /// get skolemization vectors, where for each quantified formula that was
    /// skolemized, this is the list of skolems that were used to witness the
    /// negation of that quantified formula.
    pub fn getSkolemTermVectors(&self, sks: &mut BTreeMap<Node, Vec<Node>>) {
        self.qim().getSkolemize().getSkolemTermVectors(sks);
    }

    /// get synth solutions
    ///
    /// This method returns true if there is a synthesis solution available.
    /// This is the case if the last call to check satisfiability originated
    /// in a check-synth call, and the synthesis engine module of this class
    /// successfully found a solution for all active synthesis conjectures.
    ///
    /// This method adds entries to sol_map that map functions-to-synthesize
    /// with their solutions, for all active conjectures. This should be
    /// called immediately after the solver answers unsat for sygus input.
    ///
    /// For details on what is added to sol_map, see
    /// SynthConjecture::getSynthSolutions.
    pub fn getSynthSolutions(&self, sol_map: &mut BTreeMap<Node, BTreeMap<Node, Node>>) -> bool {
        let synth_e = self
            .d_qmodules
            .borrow()
            .as_ref()
            .and_then(|m| m.d_synth_e.clone())
            .expect("the synthesis engine");
        synth_e.getSynthSolutions(sol_map)
    }

    /// Declare pool p with initial value initValue.
    pub fn declarePool(&self, p: &Node, initValue: &[Node]) {
        self.treg().declarePool(p, initValue);
    }
    //----------end user interface for instantiations

    //---------------------- private initialization
    /// Finish initialize, which passes pointers to the objects that quantifiers
    /// engine needs but were not available when it was created. This is
    /// called after theories have been created but before they have finished
    /// initialization.
    ///
    /// @param te The theory engine
    pub fn finishInit(&self, te: &Rc<TheoryEngine>) {
        // connect the quantifiers model to the underlying theory model
        self.model().finishInit(&te.getModel());
        *self.d_te.borrow_mut() = Some(Rc::downgrade(te));
        // Initialize the modules and the utilities here.
        let mut qmodules = QuantifiersModules::new();
        let mut modules: Vec<Weak<dyn QuantifiersModule>> = Vec::new();
        qmodules.initialize(
            &self.base.env(),
            &self.d_qstate,
            &self.d_qim,
            &self.d_qreg,
            &self.d_treg,
            &Rc::downgrade(&self.d_builder),
            &mut modules,
        );
        *self.d_qmodules.borrow_mut() = Some(qmodules);
        *self.d_modules.borrow_mut() = modules;
        for mdl in self.modules() {
            mdl.finishInit(te);
        }
        let rel_dom = self
            .d_qmodules
            .borrow()
            .as_ref()
            .and_then(|m| m.d_rel_dom.clone());
        if let Some(rel_dom) = rel_dom {
            let u: Rc<dyn QuantifiersUtil> = rel_dom;
            self.d_util.borrow_mut().push(Rc::downgrade(&u));
        }

        // handle any circular dependencies

        // quantifiers bound inference needs to be informed of the bounded integers
        // module, which has information about which quantifiers have finite bounds
        //
        let bint = self
            .d_qmodules
            .borrow()
            .as_ref()
            .and_then(|m| m.d_bint.clone());
        self.qreg()
            .getQuantifiersBoundInference()
            .finishInit(bint.as_ref());
    }
    //---------------------- end private initialization

    /// Register quantified formula q, which (context-independently) initializes
    /// the modules for q.
    fn registerQuantifierInternal(&self, f: &Node) {
        if self.d_quants.borrow().contains_key(f) {
            return;
        }
        let qim = self.qim();
        let prev_lemma_waiting = qim.numPendingLemmas();
        self.qstate().getStats().d_num_quant.inc();
        Assert!(f.getKind() == Kind::FORALL);
        // register with utilities
        for util in self.utils() {
            util.registerQuantifier(f);
        }

        for mdl in self.modules() {
            mdl.checkOwnership(f);
        }
        // register with each module
        for mdl in self.modules() {
            mdl.registerQuantifier(f);
            // since this is context-independent, we should not add any lemmas during
            // this call
            Assert!(qim.numPendingLemmas() == prev_lemma_waiting);
        }
        self.d_quants.borrow_mut().insert(f.clone(), true);
        AlwaysAssert!(qim.numPendingLemmas() == prev_lemma_waiting);
    }

    /// Reduce quantifier q, returns true if q was reduced, and a lemma was
    /// sent that justifies the reduction.
    fn reduceQuantifier(&self, q: &Node) -> bool {
        // TODO: this can be unified with preregistration: AlphaEquivalence takes
        // ownership of reducable quants
        if let Some(it) = self.d_quants_red.find(q) {
            return *it.get();
        }
        let mut tlem = TrustNode::null();
        let mut id = InferenceId::UNKNOWN;
        let alphaEquiv = self
            .d_qmodules
            .borrow()
            .as_ref()
            .and_then(|m| m.d_alpha_equiv.clone());
        if let Some(alphaEquiv) = alphaEquiv {
            // add equivalence with another quantified formula
            tlem = alphaEquiv.reduceQuantifier(q);
            id = InferenceId::QUANTIFIERS_REDUCE_ALPHA_EQ;
            if !tlem.isNull() {
                self.qstate().getStats().d_red_alpha_equiv.inc();
            }
        }
        if !tlem.isNull() {
            self.qim().trustedLemma(&tlem, id, None);
        }
        self.d_quants_red.insert(q, &!tlem.isNull());
        !tlem.isNull()
    }
}
