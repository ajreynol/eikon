//! Port of src/theory/arith/nl/nonlinear_extension.{h,cpp}: the extension
//! of TheoryArith for nonlinear arithmetic.
//!
//! NonlinearExtension is owned by TheoryArith, in an `Rc`; it holds
//! TheoryArith, its state and its inference manager by `Weak` (cvc5's
//! references), and owns in `Rc`s what its checks point to: the model, the
//! state shared by the checks and the ExtTheory with its callback
//! (docs/porting.md, "Ownership").
//!
//! Safe mode decides the scope (docs/porting.md, "Safe mode decides the
//! scope"; theory/arith/nl/mod.rs): there are no coverings, ICP,
//! transcendental, IAND, PIAND or POW2 solvers, nor the split-zero check,
//! which only the expert `--nl-ext-split-zero` runs. What is left of them:
//! - The transcendental solver, with no transcendental terms, does nothing
//!   but drop the assertions that are `true` from those `checkModel`
//!   checks with nl-ext=full; eikon does that in `checkModel`. Its Taylor
//!   degree, which `NlModel::checkModel` took, goes, as does
//!   `postProcessModel`, which does nothing without transcendental terms,
//!   and `processSideEffect`, which only `NlLemma::processLemma` calls, and
//!   that never runs (docs/cvc5-changes.md).
//! - Only the transcendental solver makes the model approximate, so the
//!   refinement loop of `modelBasedRefinement` runs once, and the branch
//!   that raises the Taylor degree goes.
//! - The constructors of the left-out solvers make constants and keep them
//!   alive with the extension. eikon makes and keeps those that later code
//!   can make again, at the same points (`d_trSlvNodes`,
//!   `d_iandPow2SlvNodes`), so that the terms made later keep cvc5's
//!   relative order (docs/porting.md, "Nodes that left-out code makes").
//!   The nodes of kinds eikon does not have (`PI` and the products with
//!   it) and the Taylor generator's bound variable are unique and made by
//!   nothing else, so leaving them out keeps that order. The coverings
//!   solver's skolem (`__z`) is unique too, but making it advances the
//!   counter that numbers the names of skolems, which output shows
//!   (`@div_by_zero_2`): eikon makes and keeps it (`d_covSlvRanVariable`).
//! - `--nl-rlv` is expert and its default is `none`, so `getAssertions`
//!   does not ask relevance, `computeRelevantAssertions` (which nothing
//!   calls) goes, and so does `d_checkCounter`, which only the interleaved
//!   relevance mode reads.
//! - `STAR_CONTAINS` is a kind eikon does not have (the liastar extension,
//!   Normaliz builds only), and `ExtTheory` is told only the function kinds
//!   eikon has (`NONLINEAR_MULT`; `POW2` is refused before it reaches the
//!   extension, theory_arith.rs).
//!
//! `getAssertions` adds the bounds it derived in the order of a hash set,
//! and `checkFullEffort` makes its splits of shared terms in the order of a
//! hash map, as cvc5 does; eikon's order differs from cvc5's
//! (docs/porting.md, "Hash tables iterate in their own order").
//!
//! Trace output is omitted, as in the safe build.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::context::cdo::CDO;
use crate::expr::node_manager::NodeManager;
use crate::options::NlExtMode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::arith::bound_inference::BoundInference;
use crate::theory::arith::inference_manager::InferenceManager;
use crate::theory::arith::nl::ext::ext_state::ExtState;
use crate::theory::arith::nl::ext::factoring_check::FactoringCheck;
use crate::theory::arith::nl::ext::flatten_monomial_check::FlattenMonomialCheck;
use crate::theory::arith::nl::ext::monomial_bounds_check::MonomialBoundsCheck;
use crate::theory::arith::nl::ext::monomial_check::{MagnitudeCompareMode, MonomialCheck};
use crate::theory::arith::nl::ext::tangent_plane_check::TangentPlaneCheck;
use crate::theory::arith::nl::ext_theory_callback::NlExtTheoryCallback;
use crate::theory::arith::nl::nl_lemma_utils::NlLemma;
use crate::theory::arith::nl::nl_model::NlModel;
use crate::theory::arith::nl::stats::NlStats;
use crate::theory::arith::nl::strategy::{InferStep, Strategy};
use crate::theory::arith::theory_arith::TheoryArith;
use crate::theory::ext_theory::{ExtTheory, ExtTheoryCallback};
use crate::theory::incomplete_id::IncompleteId;
use crate::theory::inference_id::InferenceId;
use crate::theory::inference_manager_buffered::InferenceManagerBuffered;
use crate::theory::lemma_property::LemmaProperty;
use crate::theory::theory::Theory;
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::theory::theory_state::TheoryState;
use crate::util::hash::{HashMap, HashSet};
use crate::util::result::Status;
use crate::{Assert, Kind, Node, Rational};

/// Non-linear extension class
///
/// This class implements model-based refinement schemes
/// for non-linear arithmetic, described in:
///
/// - "Invariant Checking of NRA Transition Systems
///   via Incremental Reduction to LRA with EUF" by
///   Cimatti et al., TACAS 2017.
///
/// - Section 5 of "Desiging Theory Solvers with
///   Extensions" by Reynolds et al., FroCoS 2017.
///
/// - "Satisfiability Modulo Transcendental
///   Functions via Incremental Linearization" by Cimatti
///   et al., CADE 2017.
///
/// It's main functionality is a check(...) method,
/// which is called by TheoryArithPrivate either:
/// (1) at full effort with no conflicts or lemmas emitted, or
/// (2) at last call effort.
/// In this method, this class calls d_im.lemma(...)
/// for valid arithmetic theory lemmas, based on the current set of
/// assertions, where d_im is the inference manager of TheoryArith.
pub struct NonlinearExtension {
    base: EnvObj,
    /// commonly used terms
    d_true: Node,
    /// The theory of arithmetic containing this extension.
    d_containing: Weak<TheoryArith>,
    /// The state of the theory of arithmetic.
    d_astate: Weak<dyn TheoryState>,
    /// The inference manager that we push conflicts and lemmas to.
    d_im: Weak<InferenceManager>,
    /// The statistics class
    d_stats: NlStats,
    /// Whether we have terms that the extension handles; set by
    /// preRegisterTerm.
    d_hasNlTerms: CDO<bool>,
    /// Extended theory, responsible for context-dependent simplification.
    #[allow(dead_code)]
    d_extTheoryCb: Rc<NlExtTheoryCallback>,
    d_extTheory: Rc<ExtTheory>,
    /// The non-linear model object, which stores the current model in the
    /// arithmetic theory, and has utilities for computing its value.
    d_model: Rc<NlModel>,
    /// eikon: the constants that the transcendental solver's constructor
    /// makes and keeps (see the header).
    #[allow(dead_code)]
    d_trSlvNodes: Vec<Node>,
    /// Holds common state for extended solvers.
    d_extState: Rc<ExtState>,
    /// Solver for factoring lemmas.
    d_factoringSlv: FactoringCheck,
    /// Solver for lemmas about monomial bounds.
    d_monomialBoundsSlv: MonomialBoundsCheck,
    /// Solver for lemmas about monomials.
    d_monomialSlv: MonomialCheck,
    /// Solver for flattening monomials.
    d_fmSlv: FlattenMonomialCheck,
    /// Solver for tangent plane lemmas.
    d_tangentPlaneSlv: TangentPlaneCheck,
    /// eikon: the skolem that the coverings solver's constructor makes and
    /// keeps (see the header).
    #[allow(dead_code)]
    d_covSlvRanVariable: Node,
    /// eikon: the constants that the constructors of the IAND, PIAND and
    /// POW2 solvers make and keep (see the header).
    #[allow(dead_code)]
    d_iandPow2SlvNodes: Vec<Node>,
    /// The strategy for the nonlinear extension.
    d_strategy: RefCell<Strategy>,
}

impl NonlinearExtension {
    pub fn new(env: &Rc<Env>, containing: &Weak<TheoryArith>) -> Rc<Self> {
        let base = EnvObj::new(env);
        let nm = base.nodeManager();
        let arith = containing.get();
        let astate = arith
            .getTheoryState()
            .expect("arithmetic has a theory state");
        let im = arith.getInferenceManager().clone();
        let d_stats = NlStats::new(&base.statisticsRegistry());
        let d_hasNlTerms = CDO::new(&base.context(), Some(&false));
        let d_extTheoryCb = Rc::new(NlExtTheoryCallback::new(
            &astate
                .getEqualityEngine()
                .expect("arithmetic has an equality engine"),
        ));
        let cb: Weak<dyn ExtTheoryCallback> =
            Rc::downgrade(&d_extTheoryCb) as Weak<dyn ExtTheoryCallback>;
        let tim: Weak<dyn TheoryInferenceManager> =
            Rc::downgrade(&im) as Weak<dyn TheoryInferenceManager>;
        let d_extTheory = ExtTheory::new(env, &cb, &tim);
        let d_model = Rc::new(NlModel::new(env));
        // eikon: the constants of TranscendentalState and SineSolver.
        let d_trSlvNodes = vec![
            nm.mkConst(&true),
            nm.mkConst(&false),
            nm.mkConstInt(&Rational::from(0)),
            nm.mkConstInt(&Rational::from(1)),
            nm.mkConstInt(&Rational::from(-1)),
            nm.mkConstReal(&Rational::from(0)),
            nm.mkConstReal(&Rational::from(1)),
            nm.mkConstReal(&Rational::from(-1)),
            nm.mkConstReal(&Rational::new_frac(1, 2)),
            nm.mkConstReal(&Rational::new_frac(-1, 2)),
        ];
        let d_extState = Rc::new(ExtState::new(
            env,
            &Rc::downgrade(&im),
            &Rc::downgrade(&d_model),
        ));
        let wstate = Rc::downgrade(&d_extState);
        let d_factoringSlv = FactoringCheck::new(env, &wstate);
        let d_monomialBoundsSlv = MonomialBoundsCheck::new(env, &d_extState);
        let d_monomialSlv = MonomialCheck::new(env, &d_extState);
        let d_fmSlv = FlattenMonomialCheck::new(env, &Rc::downgrade(&astate), &Rc::downgrade(&im));
        let d_tangentPlaneSlv = TangentPlaneCheck::new(env, &wstate);
        // eikon: the skolem of CoveringsSolver.
        let d_covSlvRanVariable = NodeManager::mkDummySkolem("__z", &nm.realType(), None);
        // eikon: the constants of IAndUtils, IAndSolver, PIAndSolver and
        // Pow2Solver.
        let d_iandPow2SlvNodes = vec![
            nm.mkConstInt(&Rational::from(0)),
            nm.mkConstInt(&Rational::from(1)),
            nm.mkConstInt(&Rational::from(2)),
            nm.mkConst(&false),
            nm.mkConst(&true),
        ];
        d_extTheory.addFunctionKind(Kind::NONLINEAR_MULT);
        let d_true = nm.mkConst(&true);
        Rc::new(Self {
            base,
            d_true,
            d_containing: containing.clone(),
            d_astate: Rc::downgrade(&astate),
            d_im: Rc::downgrade(&im),
            d_stats,
            d_hasNlTerms,
            d_extTheoryCb,
            d_extTheory,
            d_model,
            d_trSlvNodes,
            d_extState,
            d_factoringSlv,
            d_monomialBoundsSlv,
            d_monomialSlv,
            d_fmSlv,
            d_tangentPlaneSlv,
            d_covSlvRanVariable,
            d_iandPow2SlvNodes,
            d_strategy: RefCell::new(Strategy::default()),
        })
    }

    /// Does non-context dependent setup for a node connected to a theory.
    pub fn preRegisterTerm(&self, n: &Node) {
        // register terms with extended theory, to find extended terms that
        // can be eliminated by context-dependent simplification.
        if self.d_extTheory.hasFunctionKind(n.getKind()) {
            self.d_hasNlTerms.set(&true);
            self.d_extTheory.registerTerm(n);
        }
    }

    /// Presolve: sends the initial sign lemmas of the monomials that were
    /// preregistered (--nl-ext-initial-sign-lemmas).
    pub fn presolve(&self) {
        let opts = self.base.options();
        {
            let opts = opts.borrow();
            let arith = opts.arith();
            if !arith.nlExtInitialSignLemmas {
                return;
            }
            if arith.nlExt != NlExtMode::FULL && arith.nlExt != NlExtMode::LIGHT {
                return;
            }
        }
        // Collect all nonlinear multiplications that were preregistered. At
        // this point preprocessing is complete, so these cover every monomial
        // that will ever be asserted from the input (monomials introduced
        // later by waiting lemmas are handled by NL_MONOMIAL_SIGN_INITIAL
        // during runStrategy).
        let mut xtsAll: Vec<Node> = Vec::new();
        self.d_extTheory.getTerms(&mut xtsAll);
        let mut monomials: Vec<Node> = Vec::new();
        for x in &xtsAll {
            if x.getKind() == Kind::NONLINEAR_MULT {
                self.d_extState.d_mdb.registerMonomial(x);
                monomials.push(x.clone());
            }
        }
        if monomials.is_empty() {
            return;
        }
        self.d_monomialSlv.checkInitialRefine(&monomials);
        self.d_im.get().doPendingLemmas();
    }

    /// Check at full effort.
    ///
    /// This method runs the model-based refinement, and may add lemmas, or
    /// buffer them as pending lemmas, which TheoryArith sends at last call.
    /// If no lemma is added and the check succeeds, it repairs arithModel
    /// with the values found by NlModel::checkModel.
    pub fn checkFullEffort(&self, arithModel: &mut BTreeMap<Node, Node>, termSet: &BTreeSet<Node>) {
        let nlExtRewrites = self.base.options().borrow().arith().nlExtRewrites;
        if nlExtRewrites {
            let mut nred: Vec<Node> = Vec::new();
            // note that even if the extended theory thinks there are no terms
            // left to reduce (nred.empty()), we still have to check with the
            // non-linear extension, since the substitutions ExtTheory uses
            // come from the equality engine, which may disagree with the
            // arithmetic model (arithModel), since the equality engine does
            // congruence over extended operators, and the linear solver does
            // not take this into account.
            self.d_extTheory.doInferences(0, &mut nred);
        }

        if !self.hasNlTerms() {
            // no non-linear constraints, we are done
            return;
        }

        // For the purposes of ensuring we do not introduce inconsistencies
        // for theory combination, we first record the model values for all
        // shared terms, if they exist.
        let sts: Vec<Node> = self
            .d_astate
            .get()
            .getSharedTerms()
            .begin()
            .map(|t| Node::from(&*t))
            .collect();
        // Reset the model now, as it is used to compute model values for
        // shared terms in the loop below.
        self.d_model.reset(arithModel);
        // A mapping from shared terms to their model value, prior to
        // processing the model below.
        let mut revSharedTermsPre: HashMap<Node, Node> = HashMap::default();
        for st in &sts {
            let stv = self.d_model.computeAbstractModelValue(st);
            revSharedTermsPre.insert(st.clone(), stv);
        }

        // run a last call effort check
        let res = self.modelBasedRefinement(termSet);
        if res == Status::SAT {
            // modify the model values
            self.d_model.getModelValueRepair(arithModel);
        }
        // eikon: cvc5 post-processes the model with the transcendental solver
        // here (see the header).

        if res == Status::SAT {
            let im = self.d_im.get();
            self.d_model.reset(arithModel);
            // Go back and see if we made two shared terms equal that were
            // disequal prior to modifying the model. If we did so for two
            // terms t and s, then we must split on t = s.
            let mut sharedTermsPost: HashMap<Node, Vec<Node>> = HashMap::default();
            let mut factorsSplit: HashSet<Node> = HashSet::default();
            for st in &sts {
                let stv = self.d_model.computeAbstractModelValue(st);
                sharedTermsPost.entry(stv).or_default().push(st.clone());
                // Corner case: if a multiplication term, need to ensure that
                // each of our variables are assigned in the model. If not, to
                // force this to be the case, we split on that variable and
                // zero.
                if st.getKind() == Kind::NONLINEAR_MULT {
                    for stf in st.begin().map(Node::from) {
                        if !arithModel.contains_key(&stf) && factorsSplit.insert(stf.clone()) {
                            let zero = NodeManager::mkConstRealOrInt_type(
                                &stf.getType(None),
                                &Rational::from(0),
                            );
                            let eq = stf.eqNode(&zero);
                            let split = eq.orNode(&eq.negate());
                            let nlem = NlLemma::new(
                                InferenceId::ARITH_NL_SHARED_TERM_FACTOR_SPLIT,
                                &split,
                                LemmaProperty::NONE,
                                None,
                            );
                            im.addPendingLemma_ref(&nlem, None);
                        }
                    }
                }
            }
            for stp in sharedTermsPost.values() {
                let mut cv = Node::null();
                for st in stp {
                    let itrs = revSharedTermsPre.get(st);
                    Assert!(itrs.is_some());
                    let stv = itrs.cloned().unwrap_or_else(Node::null);
                    if cv.isNull() {
                        cv = stv;
                    } else if stv != cv {
                        let eq = st.eqNode(&stp[0]);
                        let split = eq.orNode(&eq.negate());
                        let nlem = NlLemma::new(
                            InferenceId::ARITH_NL_SHARED_TERM_SPLIT,
                            &split,
                            LemmaProperty::NONE,
                            None,
                        );
                        im.addPendingLemma_ref(&nlem, None);
                    }
                }
            }
        }
    }

    /// Does this extension have nonlinear terms?
    pub fn hasNlTerms(&self) -> bool {
        *self.d_hasNlTerms.get()
    }

    /// Model-based refinement
    ///
    /// This is the main entry point of this class for generating lemmas on
    /// the output channel of the theory of arithmetic.
    ///
    /// It is currently run at last call effort. It applies lemma schemas
    /// described in Reynolds et al. FroCoS 2017 that are based on ruling out
    /// the current candidate model.
    ///
    /// This function returns whether we found a satisfying assignment
    /// (Result::Status::SAT), or not (Result::Status::UNSAT). Note that
    /// UNSAT does not necessarily means the whole query is UNSAT, but that
    /// the linear model was refuted by a lemma.
    fn modelBasedRefinement(&self, termSet: &BTreeSet<Node>) -> Status {
        self.d_stats.d_mbrRuns.inc();

        // get the assertions
        let mut assertions: Vec<Node> = Vec::new();
        self.getAssertions(&mut assertions);

        // get the assertions that are false in the model
        let false_asserts = self.getUnsatisfiedAssertions(&assertions);

        // get the extended terms belonging to this theory
        let mut xtsAll: Vec<Node> = Vec::new();
        self.d_extTheory.getTerms(&mut xtsAll);
        // only consider those that are currently relevant based on the
        // current assertions, i.e. those contained in termSet
        let xts: Vec<Node> = xtsAll.into_iter().filter(|x| termSet.contains(x)).collect();

        let im = self.d_im.get();
        // eikon: cvc5 repeats what follows while the transcendental solver
        // asks for more precision (see the header).
        self.d_model.resetCheck();
        let mut complete = true;
        // We require a check either if an assertion is false or a shared term
        // has a wrong value
        if !false_asserts.is_empty() {
            complete = false;
            self.runStrategy(&assertions, &false_asserts, &xts);
            if im.hasSentLemma() || im.hasPendingLemma() {
                im.clearWaitingLemmas();
                return Status::UNSAT;
            }
        }

        // if we did not add a lemma during check and there is a chance for
        // SAT
        if !complete {
            // check the model based on simple solving of equalities and using
            // error bounds on the Taylor approximation of transcendental
            // functions.
            if self.checkModel(&assertions) {
                complete = true;
            }
            if im.hasUsed() {
                im.clearWaitingLemmas();
                return Status::UNSAT;
            }
        }

        // if we have not concluded SAT
        if !complete {
            // flush the waiting lemmas
            if im.hasWaitingLemma() {
                im.flushWaitingLemmas();
                return Status::UNSAT;
            }
            // we are incomplete
            self.d_containing
                .get()
                .getOutputChannel()
                .setModelUnsound(IncompleteId::ARITH_NL);
            return Status::UNKNOWN;
        }
        im.clearWaitingLemmas();

        // did not add lemmas
        Status::SAT
    }

    /// Get the assertions of the theory of arithmetic, for the check. With
    /// --nl-rlv-assert-bounds, the bounds among them are replaced by the
    /// tightest bounds they give (BoundInference).
    fn getAssertions(&self, assertions: &mut Vec<Node>) {
        let containing = self.d_containing.get();
        let facts: Vec<Node> = containing
            .facts_begin()
            .map(|a| a.d_assertion.clone())
            .collect();
        let nlRlvAssertBounds = self.base.options().borrow().arith().nlRlvAssertBounds;
        let mut bounds = BoundInference::new(&self.base.env());
        let mut init_assertions: HashSet<Node> = HashSet::default();
        for lit in &facts {
            // eikon: cvc5 skips STAR_CONTAINS literals here (see the
            // header), and literals that are not relevant, under a relevance
            // mode that safe mode does not set.
            // if using the bound inference utility
            if nlRlvAssertBounds && bounds.add(lit, Some(false)) {
                continue;
            }
            init_assertions.insert(lit.clone());
        }

        for b in bounds.get_all().values() {
            if !b.lower_bound.isNull() {
                init_assertions.insert(b.lower_bound.clone());
            }
            if !b.upper_bound.isNull() {
                init_assertions.insert(b.upper_bound.clone());
            }
        }

        // Try to be "more deterministic" by adding assertions in the order
        // they were given
        for lit in &facts {
            if init_assertions.remove(lit) {
                assertions.push(lit.clone());
            }
        }

        // Now add left over assertions that have been newly created within
        // this function by the code above.
        for a in init_assertions {
            assertions.push(a);
        }
    }

    /// Check assertions for consistency in the effort LAST_CALL with a
    /// subset of the assertions, false_asserts, that evaluate to false in
    /// the current model.
    fn getUnsatisfiedAssertions(&self, assertions: &[Node]) -> Vec<Node> {
        let mut false_asserts: Vec<Node> = Vec::new();
        for lit in assertions {
            let litv = self.d_model.computeConcreteModelValue(lit);
            if litv != self.d_true {
                false_asserts.push(lit.clone());
            }
        }
        false_asserts
    }

    /// Potentially adds lemmas to the set out and clears lemmas. Returns
    /// true if the model check succeeds: it is a model of the assertions
    /// after solving simple equalities (NlModel::checkModel).
    fn checkModel(&self, assertions: &[Node]) -> bool {
        // get the presubstitution
        // Notice that we do not consider relevance here, since assertions
        // were already filtered based on relevance. It is incorrect to filter
        // based on relevance here, since we may have discarded literals that
        // are relevant that are entailed based on the techniques in
        // getAssertions.
        let mut passertions: Vec<Node> = assertions.to_vec();
        if self.base.options().borrow().arith().nlExt == NlExtMode::FULL {
            // preprocess the assertions with the trancendental solver
            // eikon: with no transcendental terms, this drops the assertions
            // that are true (see the header).
            passertions.retain(|pa| !pa.isConst() || !*pa.getConst::<bool>());
        }

        let mut lemmas: Vec<NlLemma> = Vec::new();
        let ret = self.d_model.checkModel(&passertions, &mut lemmas);
        let im = self.d_im.get();
        for al in &lemmas {
            im.addPendingLemma_ref(al, None);
        }
        ret
    }

    /// run check strategy
    ///
    /// Check assertions for consistency in the effort LAST_CALL with a
    /// subset of the assertions, false_asserts, that evaluate to false in
    /// the current model.
    ///
    /// xts : the list of (non-reduced) extended terms in the current
    /// context.
    ///
    /// This method adds lemmas to d_im directly.
    fn runStrategy(&self, assertions: &[Node], false_asserts: &[Node], xts: &[Node]) {
        self.d_stats.d_checkRuns.inc();

        if !self.d_strategy.borrow().isStrategyInit() {
            let opts = self.base.options();
            self.d_strategy
                .borrow_mut()
                .initializeStrategy(&opts.borrow());
        }
        let mut steps = self.d_strategy.borrow_mut().getStrategy();
        let im = self.d_im.get();
        let mut stop = false;
        while !stop && steps.hasNext() {
            let step = steps.next();
            match step {
                InferStep::BREAK => stop = im.hasPendingLemma(),
                InferStep::FLUSH_WAITING_LEMMAS => im.flushWaitingLemmas(),
                InferStep::NL_FACTORING => self.d_factoringSlv.check(assertions, false_asserts),
                InferStep::NL_INIT => {
                    self.d_extState.init(xts);
                    self.d_monomialBoundsSlv.init();
                    self.d_monomialSlv.init(xts);
                }
                InferStep::NL_FLATTEN_MON => {
                    let mvec = self.d_extState.d_ms_vars.borrow().clone();
                    self.d_fmSlv.check(&mvec);
                }
                InferStep::NL_MONOMIAL_INFER_BOUNDS => self
                    .d_monomialBoundsSlv
                    .checkBounds(assertions, false_asserts),
                InferStep::NL_MONOMIAL_MAGNITUDE0 => {
                    self.d_monomialSlv.checkMagnitude(MagnitudeCompareMode::ONE)
                }
                InferStep::NL_MONOMIAL_MAGNITUDE1 => self
                    .d_monomialSlv
                    .checkMagnitude(MagnitudeCompareMode::VARIABLE),
                InferStep::NL_MONOMIAL_MAGNITUDE2 => self
                    .d_monomialSlv
                    .checkMagnitude(MagnitudeCompareMode::MONOMIAL),
                InferStep::NL_MONOMIAL_SIGN => self.d_monomialSlv.checkSign(),
                InferStep::NL_TANGENT_PLANES => self.d_tangentPlaneSlv.check(false),
                InferStep::NL_TANGENT_PLANES_WAITING => self.d_tangentPlaneSlv.check(true),
                InferStep::NONE | InferStep::UNKNOWN => {}
            }
        }
    }
}
