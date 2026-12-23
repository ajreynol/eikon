//! Port of src/theory/arith/theory_arith.{h,cpp}.
//!
//! Arithmetic theory.
//!
//! TheoryArith owns its theory state, inference manager and solvers, as in
//! cvc5; they are in `Rc`s so that Theory and the solvers can point to them
//! (docs/porting.md, "Inheritance and virtual methods"). The model cache
//! is a pair of `BTreeMap`s, as cvc5's `std::map`s, taken out of their cells
//! while the linear solver fills them.
//!
//! The nonlinear extension (`d_nonlinearExtension`) is created in
//! `finishInit` for logics with non-linear arithmetic, in an `Rc` in a cell,
//! which callers clone out before calling it; it points back to TheoryArith
//! through `d_this`.
//!
//! eikon leaves out what safe mode excludes (docs/porting.md, "Safe mode
//! decides the scope"): the liastar extension, which only Normaliz builds
//! have, and with it the cases for `STAR_CONTAINS`, a kind eikon does not
//! have; the transcendental kinds that `finishInit` sets unevaluated (it
//! still sets `WITNESS`, as a logic with transcendentals is accepted) and the
//! checks on transcendental kinds in `preRegisterTerm`, as eikon has no
//! transcendental kinds; the checks of `--arith-exp`, which safe mode turns
//! off, so that `POW2` always raises its error; and CoCoA's initialization.
//! The check for `POW`, a kind eikon does not have, is left out with them.
//! The error for `POW2` keeps its reason and omits the hint
//! (docs/cvc5-changes.md, "Safe-mode errors suggest options that safe mode
//! refuses").
//!
//! The maps of nodes have not been audited for their order of destruction
//! (docs/porting.md, "Order of destruction").

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::{Rc, Weak};

use crate::base::configuration::Configuration;
use crate::expr::node::{Node, TNode};
use crate::proof::proof_rule_checker::ProofRuleChecker;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::smt::logic_exception::{LogicException, SafeLogicException};
use crate::theory::arith::arith_evaluator::isExpressionZero;
use crate::theory::arith::arith_rewriter::ArithRewriter;
use crate::theory::arith::arith_subs::ArithSubs;
use crate::theory::arith::arith_utilities::{castToReal, isExtendedNonLinearKind};
use crate::theory::arith::branch_and_bound::BranchAndBound;
use crate::theory::arith::equality_solver::EqualitySolver;
use crate::theory::arith::inference_manager::InferenceManager;
use crate::theory::arith::linear::linear_solver::LinearSolver;
use crate::theory::arith::nl::nonlinear_extension::NonlinearExtension;
use crate::theory::arith::operator_elim::OperatorElim;
use crate::theory::arith::pp_rewrite_eq::PreprocessRewriteEq;
use crate::theory::arith::proof_checker::ArithProofRuleChecker;
use crate::theory::ee_setup_info::EeSetupInfo;
use crate::theory::inference_id::InferenceId;
use crate::theory::inference_manager_buffered::InferenceManagerBuffered;
use crate::theory::output_channel::OutputChannel;
use crate::theory::skolem_lemma::SkolemLemma;
use crate::theory::theory::{Effort, Theory, Theory_data};
use crate::theory::theory_engine::TheoryClass;
use crate::theory::theory_id::THEORY_ARITH;
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::theory::theory_model::TheoryModel;
use crate::theory::theory_rewriter::TheoryRewriter;
use crate::theory::theory_state::{TheoryState, TheoryState_data};
use crate::theory::trust_substitutions::TrustSubstitutionMap;
use crate::theory::valuation::{EqualityStatus, Valuation};
use crate::util::statistics_stats::{CodeTimer, TimerStat};
use crate::{AlwaysAssert, Assert, AssertEqual, DebugUnhandled, Kind, Rational, throw};

/// Implementation of linear and non-linear integer and real arithmetic.
/// The linear arithmetic solver is based upon:
/// http://research.microsoft.com/en-us/um/people/leonardo/cav06.pdf
pub struct TheoryArith {
    base: Theory_data,
    /// Timer for ppRewrite
    d_ppRewriteTimer: TimerStat,
    /// The state object.
    /// eikon: owned here, and read through the `Weak`s of Theory and the
    /// solvers.
    #[allow(dead_code)]
    d_astate: Rc<TheoryState_data>,
    /// The arith::InferenceManager.
    d_im: Rc<InferenceManager>,
    /// The preprocess rewriter for equality
    d_ppre: Rc<PreprocessRewriteEq>,
    /// The branch and bound utility
    d_bab: Rc<BranchAndBound>,
    /// The equality solver
    d_eqSolver: Rc<EqualitySolver>,
    /// The (old) linear arithmetic solver
    d_internal: Rc<LinearSolver>,
    /// The non-linear extension, responsible for all approaches for
    /// non-linear arithmetic.
    d_nonlinearExtension: RefCell<Option<Rc<NonlinearExtension>>>,
    /// The operator elimination utility
    d_opElim: Rc<OperatorElim>,
    /// The theory rewriter for this theory.
    d_rewriter: Rc<ArithRewriter>,
    /// Caches the current arithmetic model with the following life cycle:
    /// postCheck retrieves the model from arith_private and puts it into the
    /// cache. If nonlinear reasoning is enabled, the cache is used for (and
    /// possibly updated by) model-based refinement in postCheck.
    /// In collectModelValues, the cache is filtered for the termSet and then
    /// used to augment the TheoryModel.
    d_arithModelCache: RefCell<BTreeMap<Node, Node>>,
    /// The ill-typed values of the model cache.
    d_arithModelCacheIllTyped: RefCell<BTreeMap<Node, Node>>,
    /// The substitution of the model cache, for getEqualityStatus.
    d_arithModelCacheSubs: ArithSubs,
    /// Is the above map computed?
    d_arithModelCacheSet: Cell<bool>,
    /// Checks the proof rules of arithmetic
    d_checker: Rc<ArithProofRuleChecker>,
    /// eikon: this theory, which the nonlinear extension points to.
    d_this: Weak<TheoryArith>,
}

impl TheoryArith {
    pub fn new(env: &Rc<Env>, out: &Rc<dyn OutputChannel>, valuation: Valuation) -> Rc<Self> {
        Rc::new_cyclic(|this: &Weak<TheoryArith>| {
            let base = Theory_data::new(THEORY_ARITH, env, out, &valuation, None);
            let nm = env.getNodeManager();
            let d_ppRewriteTimer = base
                .base
                .statisticsRegistry()
                .registerTimer("theory::arith::ppRewriteTimer", None);
            let d_astate = Rc::new(TheoryState_data::new(env, &valuation));
            let theory: Weak<dyn Theory> = this.clone();
            let state: Weak<dyn TheoryState> = Rc::downgrade(&d_astate) as Weak<dyn TheoryState>;
            let d_im = Rc::new(InferenceManager::new(env, &theory, &state));
            let d_ppre = Rc::new(PreprocessRewriteEq::new(env));
            let d_bab = Rc::new(BranchAndBound::new(
                env,
                &state,
                &Rc::downgrade(&d_im),
                &Rc::downgrade(&d_ppre),
            ));
            let d_internal =
                LinearSolver::new(env, &state, &Rc::downgrade(&d_im), &Rc::downgrade(&d_bab));
            let d_opElim = OperatorElim::new(env);
            let d_rewriter = Rc::new(ArithRewriter::new(&nm, &Rc::downgrade(&d_opElim)));
            let d_checker = Rc::new(ArithProofRuleChecker::new(&nm));
            // indicate we are using the theory state object and inference
            // manager
            base.setTheoryState(state.clone());
            let im: Weak<dyn TheoryInferenceManager> =
                Rc::downgrade(&d_im) as Weak<dyn TheoryInferenceManager>;
            base.setInferenceManager(im);
            // construct the equality solver
            let d_eqSolver = EqualitySolver::new(env, &state, &Rc::downgrade(&d_im));
            Self {
                base,
                d_ppRewriteTimer,
                d_astate,
                d_im,
                d_ppre,
                d_bab,
                d_eqSolver,
                d_internal,
                d_nonlinearExtension: RefCell::new(None),
                d_opElim,
                d_rewriter,
                d_arithModelCache: RefCell::new(BTreeMap::new()),
                d_arithModelCacheIllTyped: RefCell::new(BTreeMap::new()),
                d_arithModelCacheSubs: ArithSubs::default(),
                d_arithModelCacheSet: Cell::new(false),
                d_checker,
                d_this: this.clone(),
            }
        })
    }

    /// eikon: the nonlinear extension, if any (see the header).
    fn nonlinearExtension(&self) -> Option<Rc<NonlinearExtension>> {
        self.d_nonlinearExtension.borrow().clone()
    }

    pub fn getInferenceManager(&self) -> &Rc<InferenceManager> {
        &self.d_im
    }

    /// Update d_arithModelCache (if it is empty right now) and compute the
    /// termSet by calling collectAssertedTerms.
    fn updateModelCache(&self, termSet: &mut BTreeSet<Node>) {
        if !self.d_arithModelCacheSet.get() {
            self.collectAssertedTermsForModel(termSet, None);
            self.updateModelCacheInternal(termSet);
        }
    }

    /// Update d_arithModelCache (if it is empty right now) using the given
    /// termSet.
    fn updateModelCacheInternal(&self, termSet: &BTreeSet<Node>) {
        if !self.d_arithModelCacheSet.get() {
            self.d_arithModelCacheSet.set(true);
            // eikon: the maps are taken out of their cells while the linear
            // solver fills them.
            let mut cache = std::mem::take(&mut *self.d_arithModelCache.borrow_mut());
            let mut illTyped = std::mem::take(&mut *self.d_arithModelCacheIllTyped.borrow_mut());
            self.d_internal
                .collectModelValues(termSet, &mut cache, &mut illTyped);
            *self.d_arithModelCache.borrow_mut() = cache;
            *self.d_arithModelCacheIllTyped.borrow_mut() = illTyped;
        }
    }

    /// Finalized model cache. Called after d_arithModelCache is finalized
    /// during a full effort check. It computes d_arithModelCacheSubs/Vars,
    /// which are used during theory combination, for getEqualityStatus.
    fn finalizeModelCache(&self) {
        // make into substitution
        let cache: Vec<(Node, Node)> = self
            .d_arithModelCache
            .borrow()
            .iter()
            .map(|(n, r)| (n.clone(), r.clone()))
            .collect();
        for (node, repl) in &cache {
            Assert!(repl.getType(None).isRealOrInt());
            // we only keep the domain of the substitution that is for leafs
            // of arithmetic; otherwise we are using the value of the
            // abstraction of non-linear term from the linear solver, which
            // can be incorrect.
            if <dyn Theory>::isLeafOf(&TNode::from(node), THEORY_ARITH, None) {
                self.d_arithModelCacheSubs.add(node, Some(repl));
            }
        }
    }

    /// Perform a sanity check on the model that all integer variables are
    /// assigned to integer values. If an integer variables is assigned to a
    /// non-integer value, but the respective lemma can not be added (i.e. it
    /// has already been added) an assertion triggers. Otherwise teturns true
    /// if a lemma was added, false otherwise.
    fn sanityCheckIntegerModel(&self) -> bool {
        // Double check that the model from the linear solver respects integer
        // types, if it does not, add a branch and bound lemma. This typically
        // should never be necessary, but is needed in rare cases.
        if Configuration::isAssertionBuild() {
            for (first, second) in self.d_arithModelCache.borrow().iter() {
                AssertEqual!(first.getType(None), second.getType(None));
            }
        }
        let mut addedLemma = false;
        let mut badAssignment = false;
        let illTyped: Vec<(Node, Node)> = self
            .d_arithModelCacheIllTyped
            .borrow()
            .iter()
            .map(|(n, v)| (n.clone(), v.clone()))
            .collect();
        for (first, second) in &illTyped {
            Assert!(first.getType(None).isInteger() && !second.getType(None).isInteger());
            {
                let warning = self.base.base.warning();
                crate::stream!(
                    &mut *warning.borrow_mut(),
                    "TheoryArithPrivate generated a bad model value for integer variable ",
                    first,
                    " : ",
                    second,
                    "\n"
                );
            }
            // must branch and bound
            let lems = self
                .d_bab
                .branchIntegerVariable(&TNode::from(first), &second.getConst::<Rational>());
            for lem in &lems {
                if self
                    .d_im
                    .trustedLemma(lem, InferenceId::ARITH_BB_LEMMA, None)
                {
                    addedLemma = true;
                }
            }
            badAssignment = true;
        }
        if addedLemma {
            // we had to add a branch and bound lemma since the linear solver
            // assigned a non-integer value to an integer variable.
            return true;
        }
        // this would imply that linear arithmetic's model failed to satisfy a
        // branch and bound lemma
        AlwaysAssert!(
            !badAssignment,
            "Bad assignment from TheoryArithPrivate::collectModelValues, and no branching \
             lemma was sent"
        );
        false
    }
}

/// eikon: the constructor that `TheoryEngine::addTheory` calls.
impl TheoryClass for TheoryArith {
    fn new(env: &Rc<Env>, out: &Rc<dyn OutputChannel>, valuation: Valuation) -> Rc<Self> {
        TheoryArith::new(env, out, valuation)
    }
}

impl Theory for TheoryArith {
    fn Theory_data(&self) -> &Theory_data {
        &self.base
    }

    //--------------------------------- initialization
    /// Get the rewriter of this theory.
    fn getTheoryRewriter(&self) -> Option<Rc<dyn TheoryRewriter>> {
        Some(self.d_rewriter.clone())
    }

    /// Get the proof checker of this theory.
    fn getProofChecker(&self) -> Option<Rc<dyn ProofRuleChecker>> {
        Some(self.d_checker.clone())
    }

    /// Returns true if this theory needs an equality engine, which is
    /// assigned to it (d_equalityEngine) by the equality engine manager
    /// during TheoryEngine::finishInit, prior to calling finishInit for this
    /// theory. If this method returns true, it stores instructions for the
    /// notifications this Theory wishes to receive from its equality engine.
    fn needsEqualityEngine(&self, esi: &mut EeSetupInfo) -> bool {
        // if the equality solver is enabled, then it is responsible for
        // setting up the equality engine
        self.d_eqSolver.needsEqualityEngine(esi)
    }

    /// finish initialization
    fn finishInit(&self) {
        let logic = self.base.base.logicInfo();
        if logic.isTheoryEnabled(THEORY_ARITH) && logic.areTranscendentalsUsed() {
            // witness is used to eliminate square root
            self.base.d_valuation.setUnevaluatedKind(Kind::WITNESS);
            // eikon: cvc5 also sets EXPONENTIAL, SINE and PI unevaluated,
            // kinds that eikon does not have (see the header).
        }
        // eikon: cvc5 sets STAR_CONTAINS irrelevant and unevaluated here
        // (see the header).
        // only need to create nonlinear extension if non-linear logic
        if logic.isTheoryEnabled(THEORY_ARITH) && !logic.isLinear() {
            *self.d_nonlinearExtension.borrow_mut() =
                Some(NonlinearExtension::new(&self.base.base.env(), &self.d_this));
        }
        self.d_eqSolver.finishInit();
        // finish initialize in the old linear solver
        let ee = self.getEqualityEngine();
        self.d_internal.finishInit(ee.as_ref());
        // Set the congruence manager on the equality solver. If the
        // congruence manager exists, it is responsible for managing the
        // notifications from the equality engine, which the equality solver
        // forwards to it.
        self.d_eqSolver
            .setCongruenceManager(self.d_internal.getCongruenceManager().as_ref());
    }
    //--------------------------------- end initialization

    /// Does non-context dependent setup for a node connected to a theory.
    fn preRegisterTerm(&self, n: &TNode) {
        // handle logic exceptions
        let k = n.getKind();
        // note that we don't throw an exception for non-linear multiplication
        // in linear logics, since this is caught in the linear solver with a
        // more informative error message
        if isExtendedNonLinearKind(k) {
            // eikon: --arith-exp is off in safe mode (see the header).
            throw!(SafeLogicException::new(format!(
                "Support for arithmetic extensions (required for {}) not available in this \
                 configuration.",
                k.toString()
            )));
        }
        // eikon: cvc5 raises an error for a term of an extended kind in a
        // linear logic here, which --arith-exp, off in safe mode, reaches
        // first (above).
        if let Some(nl) = self.nonlinearExtension() {
            nl.preRegisterTerm(&Node::from(n));
        } else if n.getKind() == Kind::NONLINEAR_MULT {
            throw!(LogicException::new(
                "A non-linear term was asserted to arithmetic in a linear logic."
            ));
        }
        self.d_internal.preRegisterTerm(n);
    }

    fn notifySharedTerm(&self, n: &TNode) {
        let n = if n.getKind() == Kind::TO_REAL {
            n[0].clone()
        } else {
            n.clone()
        };
        self.d_internal.notifySharedTerm(&n);
    }

    /// Preprocess rewrite terms, return the trust node encapsulating the
    /// preprocessed form of n, and the proof generator that can provide the
    /// proof for the equivalence of n and this term.
    ///
    /// This calls the operator elimination utility to eliminate extended
    /// symbols.
    fn ppRewrite(&self, atom: &TNode, lems: &mut Vec<SkolemLemma>) -> TrustNode {
        let _timer = CodeTimer::new(&self.d_ppRewriteTimer, Some(true));
        Assert!(self.base.base.env().theoryOf_node(atom) == THEORY_ARITH);
        // Eliminate operators. Notice we must do this here since other
        // theories may generate lemmas that involve non-standard operators.
        // For example, quantifier instantiation may use TO_INTEGER terms;
        // SyGuS may introduce non-standard arithmetic terms appearing in
        // grammars.
        // call eliminate operators. In contrast to expandDefinitions, we
        // eliminate *all* extended arithmetic operators here, including total
        // ones.
        self.d_opElim.eliminate(&Node::from(atom), lems, false)
    }

    fn ppStaticRewrite(&self, atom: &TNode) -> TrustNode {
        let k = atom.getKind();
        // eikon: cvc5 checks STAR_CONTAINS here first (see the header).
        if k == Kind::EQUAL {
            return self.d_ppre.ppRewriteEq(atom);
        } else if k == Kind::GEQ {
            // try to eliminate bv2nat from inequalities
            let atom = Node::from(atom);
            let atomr = self.d_rewriter.rewriteIneqToBv(&atom);
            if atomr != atom {
                return TrustNode::mkTrustRewrite(&atom, &atomr, None);
            }
        }
        TrustNode::null()
    }

    fn ppAssert(&self, tin: &TrustNode, outSubstitutions: &TrustSubstitutionMap) -> bool {
        self.d_internal.ppAssert(tin, outSubstitutions)
    }

    fn ppStaticLearn(&self, n: &TNode, learned: &mut Vec<TrustNode>) {
        if self
            .base
            .base
            .options()
            .borrow()
            .arith()
            .arithStaticLearning
        {
            self.d_internal.ppStaticLearn(n, learned);
        }
    }

    //--------------------------------- standard check
    /// Pre-check, called before the fact queue of the theory is processed.
    fn preCheck(&self, _level: Effort) -> bool {
        let newFacts = !self.done();
        self.d_internal.preCheck(newFacts)
    }

    /// Post-check, called after the fact queue of the theory is processed.
    fn postCheck(&self, level: Effort) {
        self.d_im.reset();
        if <dyn Theory>::fullEffort(level) {
            // Make sure we don't have old lemmas floating around. This can
            // happen if we didn't actually reach a last call effort check,
            // but backtracked for some other reason. In such a case, these
            // lemmas are likely to be irrelevant and possibly even harmful.
            // If we produce proofs, their proofs have most likely been
            // deallocated already as well.
            self.d_im.clearPending();
            self.d_im.clearWaitingLemmas();
        }
        // we don't check at last call
        Assert!(level != Effort::EFFORT_LAST_CALL);
        // otherwise, check with the linear solver
        if self.d_internal.postCheck(level) {
            // linear solver emitted a conflict or lemma, return
            return;
        }
        if self.d_im.hasSent() {
            return;
        }

        if <dyn Theory>::fullEffort(level) {
            self.d_arithModelCache.borrow_mut().clear();
            self.d_arithModelCacheIllTyped.borrow_mut().clear();
            self.d_arithModelCacheSubs.clear();
            self.d_arithModelCacheSet.set(false);
            let mut termSet: BTreeSet<Node> = BTreeSet::new();
            let nl = self.nonlinearExtension();
            if let Some(nl) = &nl {
                self.updateModelCache(&mut termSet);
                // Check at full effort. This may either send lemmas or
                // otherwise buffer lemmas that we send at last call.
                // eikon: the model cache is taken out of its cell while the
                // extension repairs it.
                let mut cache = std::mem::take(&mut *self.d_arithModelCache.borrow_mut());
                nl.checkFullEffort(&mut cache, &termSet);
                *self.d_arithModelCache.borrow_mut() = cache;
                // if we already sent a lemma, we are done
                if self.d_im.hasSent() {
                    return;
                }
            } else if self.d_internal.foundNonlinear() {
                // set incomplete
                self.d_im
                    .setModelUnsound(crate::theory::incomplete_id::IncompleteId::ARITH_NL_DISABLED);
            }
            // If we won't be doing a last call effort check (which implies
            // that models will be computed), we must sanity check the integer
            // model from the linear solver now. We also must update the model
            // cache if we did not do so above.
            if nl.is_none() {
                self.updateModelCache(&mut termSet);
            }
            self.sanityCheckIntegerModel();
            // Now, finalize the model cache, which constructs a substitution
            // to be used for getEqualityStatus.
            self.finalizeModelCache();
        }
    }

    fn preNotifyFact(
        &self,
        atom: &TNode,
        pol: bool,
        fact: &TNode,
        isPrereg: bool,
        isInternal: bool,
    ) -> bool {
        // eikon: cvc5 handles STAR_CONTAINS here first (see the header).
        // We do not assert to the equality engine of arithmetic in the
        // standard way, hence we return "true" to indicate we are finished
        // with this fact.
        let mut ret = true;
        if self.base.base.options().borrow().arith().arithEqSolver {
            // the equality solver may indicate ret = false, after which the
            // assertion will be asserted to the equality engine in the
            // default way.
            ret = self
                .d_eqSolver
                .preNotifyFact(atom, pol, fact, isPrereg, isInternal);
        }
        // we also always also notify the internal solver
        self.d_internal.preNotifyFact(fact);
        ret
    }

    fn needsCheckLastEffort(&self) -> bool {
        if self.nonlinearExtension().is_some() {
            // If we computed lemmas in the last FULL_EFFORT check, send them
            // now.
            if self.d_im.hasPendingLemma() {
                self.d_im.doPendingFacts();
                self.d_im.doPendingLemmas();
                self.d_im.doPendingPhaseRequirements();
            }
        }
        false
    }

    /// Propagation
    fn propagate(&self, _e: Effort) {
        self.d_internal.propagate();
    }

    /// Explain
    fn explain(&self, n: &TNode) -> TrustNode {
        // if the equality solver has an explanation for it, use it
        let texp = self.d_eqSolver.explain(n);
        if !texp.isNull() {
            return texp;
        }
        self.d_internal.explain(n)
    }
    //--------------------------------- end standard check

    fn collectModelInfo(&self, m: &dyn TheoryModel, termSet: &BTreeSet<Node>) -> bool {
        // If we have a buffered lemma (from the non-linear extension), then
        // we do not assert model values, since those values are likely
        // incorrect. Moreover, the model does not need to satisfy the
        // assertions, so arbitrary values can be used for arithmetic terms.
        // Hence, we just return false here. The buffered lemmas will be sent
        // immediately when asking if a LAST_CALL effort should be performed
        // (see needsCheckLastEffort).
        if self.d_im.hasPendingLemma() {
            return false;
        }
        // this overrides behavior to not assert equality engine
        self.collectModelValues(m, termSet)
    }

    /// Collect model values in m based on the relevant terms given by
    /// termSet.
    fn collectModelValues(&self, m: &dyn TheoryModel, termSet: &BTreeSet<Node>) -> bool {
        self.updateModelCacheInternal(termSet);

        // We are now ready to assert the model.
        let cache: Vec<(Node, Node)> = self
            .d_arithModelCache
            .borrow()
            .iter()
            .map(|(n, v)| (n.clone(), v.clone()))
            .collect();
        for (first, second) in &cache {
            if !termSet.contains(first) {
                continue;
            }
            // do not assert non-leafs e.g. non-linear multiplication terms,
            // transcendental functions, etc.
            if !<dyn Theory>::isLeafOf(&TNode::from(first), THEORY_ARITH, None) {
                continue;
            }
            // maps to constant of same type
            AssertEqual!(first.getType(None), second.getType(None));
            if m.assertEquality(&TNode::from(first), &TNode::from(second), true) {
                continue;
            } else if self.base.d_valuation.needCheck() {
                // If a theory solver has already sent a lemma in this
                // context, we know that theory engine will be called to
                // recheck, so we can safely return unsuccessfully here. Note
                // that the arithmetic solver itself may be the one that sent
                // the lemma, for instance if we had buffered lemmas during
                // the call to needsCheckLastEffort.
                return false;
            }
            DebugUnhandled!(
                "A model equality could not be asserted: {:?} == {:?}",
                first,
                second
            );
            // If we failed to assert an equality, it is likely due to theory
            // combination, namely the repaired model for non-linear changed
            // an equality status that was agreed upon by both (linear)
            // arithmetic and another theory. In this case, we must add a
            // lemma, or otherwise we would terminate with an invalid model.
            // Thus, we add a splitting lemma of the form ( x = v V x != v )
            // where v is the model value assigned by the non-linear solver to
            // x.
            if self.nonlinearExtension().is_some() {
                let eq = first.eqNode(second);
                let lem = self
                    .base
                    .base
                    .nodeManager()
                    .mkNode(Kind::OR, (&eq, &eq.negate()));
                let added = self
                    .d_im
                    .lemma(&lem, InferenceId::ARITH_SPLIT_FOR_NL_MODEL, None);
                AlwaysAssert!(
                    added,
                    "The lemma was already in cache. Probably there is something wrong with \
                     theory combination..."
                );
            }
            return false;
        }
        // eikon: cvc5 collects the values of STAR_CONTAINS literals here
        // (see the header).
        true
    }

    fn presolve(&self) {
        // Clear lemmas that were buffered in a previous call to check-sat but
        // never sent, e.g. since we backtracked before reaching a last call
        // effort check. Their proofs may have been deallocated by a user pop,
        // and the presolve of the non-linear extension below sends all
        // pending lemmas.
        self.d_im.clearPending();
        self.d_im.clearWaitingLemmas();
        self.d_internal.presolve();
        if let Some(nl) = self.nonlinearExtension() {
            nl.presolve();
        }
    }

    fn notifyRestart(&self) {
        self.d_internal.notifyRestart();
    }

    fn identify(&self) -> String {
        String::from("TheoryArith")
    }

    fn getEqualityStatus(&self, a: &TNode, b: &TNode) -> EqualityStatus {
        if a == b {
            return EqualityStatus::EQUALITY_TRUE_IN_MODEL;
        }
        if self.d_arithModelCache.borrow().is_empty() {
            return self.d_internal.getEqualityStatus(a, b);
        }
        let nm = self.base.base.nodeManager();
        let diff = nm.mkNode(Kind::SUB, (a, b));
        // do not traverse non-linear multiplication here, since the value of
        // multiplication in this method should consider the value of the
        // non-linear multiplication term, and not its evaluation.
        let isZero = isExpressionZero(
            &self.base.base.env(),
            &diff,
            &self.d_arithModelCacheSubs,
            false,
        );
        match isZero {
            Some(true) => EqualityStatus::EQUALITY_TRUE_IN_MODEL,
            Some(false) => EqualityStatus::EQUALITY_FALSE_IN_MODEL,
            None => EqualityStatus::EQUALITY_UNKNOWN,
        }
    }

    fn getCandidateModelValue(&self, var: &TNode) -> Node {
        // If var is a TO_REAL term, we get the model value of its (integer)
        // argument, which is cast to a real constant below. This is required
        // since the value we return must have the same type as var, as it may
        // be compared to the values of other shared terms of the same type
        // (e.g. when computing care pairs for array indices).
        let isToReal = var.getKind() == Kind::TO_REAL;
        let v = if isToReal {
            var[0].clone()
        } else {
            var.clone()
        };
        let cached = self
            .d_arithModelCache
            .borrow()
            .get(&Node::from(&v))
            .cloned();
        let mut ret = match cached {
            Some(r) => r,
            None => self.d_internal.getCandidateModelValue(&v),
        };
        if isToReal && !ret.isNull() {
            Assert!(ret.isConst());
            ret = castToReal(&self.base.base.nodeManager(), &ret);
        }
        ret
    }

    fn entailmentCheck(&self, lit: &TNode) -> (bool, Node) {
        self.d_internal.entailmentCheck(lit)
    }
}
