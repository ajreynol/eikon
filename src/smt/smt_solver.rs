//! Port of src/smt/smt_solver.{h,cpp}.
//!
//! The solver for SMT queries in an SolverEngine.
//!
//! eikon: without what safe mode cannot reach (docs/porting.md, "Safe mode
//! decides the scope"): proof logging (`--proof-log` is expert, and cvc5
//! sets it only off) and the deep restart mode in
//! `trackPreprocessedAssertions` (`--deep-restart` is expert).
//!
//! The theory engine and prop engine are `Rc`s, which the other components
//! point to with `Weak`s; the statistics, which cvc5's solver refers to
//! without owning, are a `Weak`. The assertions are in a `RefCell`, as their
//! methods change them, and so is the illegal checker, which finishInit
//! makes. A `catch (...)` that records a failure and throws again catches
//! the exceptions (`catch`), and lets other panics, which are not
//! exceptions, unwind. eikon adds `getIllegalChecker`, for the checks of the
//! terms of `simplify` and `get-value` (smt/solver_engine).

use std::cell::{Cell, Ref, RefCell, RefMut};
use std::rc::{Rc, Weak};

use crate::base::exception::{Exception, catch, rethrow};
use crate::base::modal_exception::ModalException;
use crate::base::pointer::Pointer;
use crate::context::cdhashmap::CDHashMap;
use crate::context::cdlist::CDList;
use crate::context::context::ScopedPush;
use crate::expr::node::{Node, TNode};
use crate::preprocessing::assertion_pipeline::AssertionPipeline;
use crate::prop::prop_engine::PropEngine;
use crate::smt::assertions::Assertions;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::illegal_checker::IllegalChecker;
use crate::smt::preprocess_proof_generator::PreprocessProofGenerator;
use crate::smt::preprocessor::Preprocessor;
use crate::smt::solver_engine_stats::SolverEngineStatistics;
use crate::theory::incomplete_id::IncompleteId;
use crate::theory::quantifiers_engine::QuantifiersEngine;
use crate::theory::theory_engine::TheoryEngine;
use crate::theory::theory_id::{THEORY_FIRST, THEORY_LAST, TheoryId};
use crate::theory::theory_traits::TheoryConstructor;
use crate::util::resource_manager::Resource;
use crate::util::result::Result;
use crate::util::statistics_stats::CodeTimer;
use crate::{Assert, stream, throw};

/// A solver for SMT queries.
///
/// This class manages the initialization of the theory engine and
/// propositional engines and implements the method for checking
/// satisfiability of the current set of assertions.
///
/// Notice that this class is only conceptually responsible for running
/// check-sat commands and an interface for sending formulas to the
/// underlying classes. It does not implement any query techniques beyond
/// getting the result (unsat/sat/unknown) of check-sat calls. More detailed
/// information (e.g. models) can be queries using other classes that examine
/// the state of the TheoryEngine directly, which can be accessed via
/// getTheoryEngine.
pub struct SmtSolver {
    base: EnvObj,
    /// The preprocessor of this SMT solver
    d_pp: Preprocessor,
    /// Assertions manager
    d_asserts: RefCell<Assertions>,
    /// Validates the assertions for the active logic and options.
    d_illegalChecker: RefCell<Option<IllegalChecker>>,
    /// Whether processing or solving failed after changing internal state.
    d_failed: Cell<bool>,
    /// Reference to the statistics of SolverEngine
    d_stats: Weak<SolverEngineStatistics>,
    /// The theory engine
    d_theoryEngine: RefCell<Option<Rc<TheoryEngine>>>,
    /// The propositional engine
    d_propEngine: RefCell<Option<Rc<PropEngine>>>,
    /// The (preprocessed) assertions, in the user context. They are only
    /// recorded if trackPreprocessedAssertions is true.
    d_ppAssertions: CDList<Node>,
    /// The (preprocessed) skolem map, in the user context.
    d_ppSkolemMap: CDHashMap<usize, Node>,
}

impl SmtSolver {
    pub fn new(env: &Rc<Env>, stats: &Rc<SolverEngineStatistics>) -> Self {
        let base = EnvObj::new(env);
        let d_ppAssertions = CDList::new(&base.userContext(), None, None);
        let d_ppSkolemMap = CDHashMap::new(&base.userContext());
        Self {
            base,
            d_pp: Preprocessor::new(env, stats),
            d_asserts: RefCell::new(Assertions::new(env)),
            d_illegalChecker: RefCell::new(None),
            d_failed: Cell::new(false),
            d_stats: Rc::downgrade(stats),
            d_theoryEngine: RefCell::new(None),
            d_propEngine: RefCell::new(None),
            d_ppAssertions,
            d_ppSkolemMap,
        }
    }

    /// Create theory engine, prop engine based on the environment.
    pub fn finishInit(&self) {
        let env = self.base.env();
        if self.d_illegalChecker.borrow().is_none() {
            *self.d_illegalChecker.borrow_mut() = Some(IllegalChecker::new(&env));
        }
        // We have mutual dependency here, so we add the prop engine to the
        // theory engine later (it is non-essential there)
        let te = TheoryEngine::new(&env);
        *self.d_theoryEngine.borrow_mut() = Some(te.clone());

        // Add the theories
        for id in THEORY_FIRST.0..THEORY_LAST.0 {
            TheoryConstructor::addTheory(&te, TheoryId(id));
        }
        // Add the proof checkers for each theory
        if let Some(pnm) = env.getProofNodeManager() {
            // reset the rule checkers
            pnm.getChecker().reset();
            // add rule checkers from the theory engine
            te.initializeProofChecker(&pnm.getChecker());
        }
        // force destruction of referenced PropEngine to enforce that
        // statistics are unregistered by the obsolete PropEngine object
        // before registered again by the new PropEngine object
        *self.d_propEngine.borrow_mut() = None;
        let pe = PropEngine::new(&env, &te);
        *self.d_propEngine.borrow_mut() = Some(pe.clone());

        te.setPropEngine(&pe);
        te.finishInit();
        pe.finishInit();
        self.finishInitPreprocessor();
    }

    /// Reset the assertions, which creates a new prop engine.
    pub fn resetAssertions(&self) {
        // Create new PropEngine.
        // First force destruction of referenced PropEngine to enforce that
        // statistics are unregistered by the obsolete PropEngine object
        // before registered again by the new PropEngine object
        *self.d_propEngine.borrow_mut() = None;
        let te = self.getTheoryEngine();
        let pe = PropEngine::new(&self.base.env(), &te);
        *self.d_propEngine.borrow_mut() = Some(pe.clone());
        te.setPropEngine(&pe);
        // Notice that we do not reset TheoryEngine, nor does it require
        // calling finishInit again. In particular, TheoryEngine::finishInit
        // does not depend on knowing the associated PropEngine.
        pe.finishInit();
        // must reset the preprocessor as well
        self.finishInitPreprocessor();
    }

    /// Interrupt a running query. This can be called from another thread or
    /// from a signal handler. Throws a ModalException if the SolverEngine
    /// isn't currently in a query.
    pub fn interrupt(&self) {
        if let Some(pe) = self.d_propEngine.borrow().as_ref() {
            pe.interrupt();
        }
        if let Some(te) = self.d_theoryEngine.borrow().as_ref() {
            te.interrupt();
        }
    }

    /// Validate the active inputs and install the assumptions of the new
    /// query.
    pub fn setAssumptions(&self, assumptions: &[Node]) {
        self.checkUsable();
        let mut asserts = self.d_asserts.borrow_mut();
        asserts.refresh();
        self.illegalChecker().checkAssertions(&asserts);
        if !assumptions.is_empty() {
            // A rejected assumption must leave both the assertion list and the
            // legality cache unchanged for the next query.
            let _validationScope = ScopedPush::new(&self.base.userContext());
            asserts.setAssumptions(assumptions);
            self.illegalChecker().checkAssertions(&asserts);
        }
        asserts.setAssumptions(assumptions);
    }

    /// Check satisfiability (used to check satisfiability and entailment)
    /// in SolverEngine. This is done via adding assumptions (when necessary)
    /// to assertions as, preprocessing and pushing assertions into the prop
    /// engine of this class, and checking for satisfiability via the prop
    /// engine.
    pub fn checkSatInternal(&self) -> Result {
        self.checkUsable();
        match catch(|| self.getPropEngine().checkSat()) {
            Ok(r) => r,
            Err(t) => {
                if t.is::<Exception>() {
                    // Other exceptions, e.g. from a user plugin, only
                    // interrupt the search, since the trail is reset before
                    // the next call.
                    self.recordFailure();
                }
                rethrow(t)
            }
        }
    }

    /// Preprocess the assertions. This calls the preprocessor on the
    /// assertions and sets the flag that the assertions have been
    /// preprocessed.
    pub fn preprocess(&self, ap: &mut AssertionPipeline) {
        self.checkUsable();
        // A push or another operation may preprocess assertions without
        // starting a query. Validate the inputs before such an operation can
        // mutate the solver.
        self.illegalChecker()
            .checkAssertions(&self.d_asserts.borrow());
        let stats = self.d_stats.get();
        let _paTimer = CodeTimer::new(&stats.d_processAssertionsTime, None);
        self.base
            .env()
            .getResourceManager()
            .spendResource(Resource::PreprocessStep);

        if let Err(t) = catch(|| self.d_pp.process(ap)) {
            // The assertions in ap were already taken from the assertion
            // list, so after any error they would be missing from later
            // queries.
            self.recordFailure();
            rethrow(t);
        }

        // end: INVARIANT to maintain: no reordering of assertions or
        // introducing new ones
    }

    /// Push the assertions to the prop engine. Assumes that ap has been
    /// preprocessed.
    pub fn assertToInternal(&self, ap: &mut AssertionPipeline, isAssumptions: Option<bool>) {
        let isAssumptions = isAssumptions.unwrap_or(false);
        self.checkUsable();
        // carry information about soundness to the theory engine we are
        // sending to
        if ap.isRefutationUnsound() {
            self.getTheoryEngine()
                .setRefutationUnsound(IncompleteId::PREPROCESSING);
        }
        // get the assertions
        // eikon: copied, as the prop engine takes the skolem map mutably.
        let assertions: Vec<Node> = ap.r#ref().to_vec();
        // assert to prop engine, which will convert to CNF
        let verbose = self.base.env().verbose(2);
        stream!(&mut *verbose.borrow_mut(), "converting to CNF...\n");
        if let Err(t) = catch(|| {
            self.getPropEngine().assertInputFormulas(
                &assertions,
                ap.getIteSkolemMap_mut(),
                Some(isAssumptions),
            )
        }) {
            // As in preprocess, the assertions in ap would otherwise be lost.
            self.recordFailure();
            rethrow(t);
        }

        // It is important to distinguish the input assertions from the skolem
        // definitions, as the decision justification heuristic treates the
        // latter specially. Note that we don't pass the preprocess learned
        // literals d_pp.getLearnedLiterals() here, since they may not exactly
        // correspond to the actual preprocessed learned literals, as the input
        // may have undergone further preprocessing.
        // if we can deep restart, we always remember the preprocessed
        // formulas, which are the basis for the next check-sat.
        if self.trackPreprocessedAssertions() {
            let tls = self.base.env().getTopLevelSubstitutions();
            let sm = tls.get();
            let startIndex = self.d_ppAssertions.size();
            // remember the assertions and Skolem mapping
            for a in &assertions {
                self.d_ppAssertions.push_back(a);
            }
            for (k, v) in ap.getIteSkolemMap().iter() {
                // optimization: skip skolems that were eliminated in
                // preprocessing
                if sm.hasSubstitution(&TNode::from(v)) {
                    continue;
                }
                let newIndex = *k + startIndex;
                self.d_ppSkolemMap.insert(&newIndex, v);
            }
        }
    }

    /// Get the list of preprocessed assertions. Only valid if
    /// trackPreprocessedAssertions is true.
    pub fn getPreprocessedAssertions(&self) -> &CDList<Node> {
        &self.d_ppAssertions
    }

    /// Get the skolem map corresponding to the preprocessed assertions. Only
    /// valid if trackPreprocessedAssertions is true.
    pub fn getPreprocessedSkolemMap(&self) -> &CDHashMap<usize, Node> {
        &self.d_ppSkolemMap
    }

    /// Performs a push on the underlying prop engine.
    pub fn pushPropContext(&self) {
        let stats = self.d_stats.get();
        let _pushPopTimer = CodeTimer::new(&stats.d_pushPopTime, None);
        Assert!(self.d_propEngine.borrow().is_some());
        self.getPropEngine().push();
    }

    /// Performs a pop on the underlying prop engine.
    pub fn popPropContext(&self) {
        let stats = self.d_stats.get();
        let _pushPopTimer = CodeTimer::new(&stats.d_pushPopTime, None);
        Assert!(self.d_propEngine.borrow().is_some());
        self.getPropEngine().pop();
    }

    /// Reset the prop engine trail.
    pub fn resetTrail(&self) {
        Assert!(self.d_propEngine.borrow().is_some());
        self.getPropEngine().resetTrail();
    }

    //------------------------------------------ access methods

    /// Get a pointer to the TheoryEngine owned by this solver.
    pub fn getTheoryEngine(&self) -> Rc<TheoryEngine> {
        self.d_theoryEngine
            .borrow()
            .clone()
            .expect("SmtSolver::finishInit was called")
    }

    /// Get a pointer to the PropEngine owned by this solver.
    pub fn getPropEngine(&self) -> Rc<PropEngine> {
        self.d_propEngine
            .borrow()
            .clone()
            .expect("SmtSolver::finishInit was called")
    }

    /// Get a pointer to the QuantifiersEngine owned by this solver.
    pub fn getQuantifiersEngine(&self) -> Option<Rc<QuantifiersEngine>> {
        Assert!(self.d_theoryEngine.borrow().is_some());
        self.getTheoryEngine().getQuantifiersEngine()
    }

    /// Get a pointer to the preprocessor
    pub fn getPreprocessor(&self) -> &Preprocessor {
        &self.d_pp
    }

    /// Get the assertions maintained by this SMT solver
    pub fn getAssertions(&self) -> RefMut<'_, Assertions> {
        self.d_asserts.borrow_mut()
    }

    /// eikon: the illegal checker, which finishInit makes, for the checks of
    /// the terms of `simplify` and `get-value` (docs/cvc5-changes.md,
    /// "`simplify` and `get-value` accept operators safe mode refuses").
    pub fn getIllegalChecker(&self) -> Ref<'_, IllegalChecker> {
        self.illegalChecker()
    }

    //------------------------------------------ end access methods

    /// Reject work after an error may have left the solver partially updated.
    pub fn checkUsable(&self) {
        if self.d_failed.get() {
            throw!(ModalException::new(
                "Cannot use this solver, since a previous call failed with an error that is not recoverable."
            ));
        }
    }

    /// Whether we track information necessary for deep restarts and proofs
    fn trackPreprocessedAssertions(&self) -> bool {
        self.base.options().borrow().smt().produceProofs
    }

    /// Record a failure and unwind the decision trail.
    fn recordFailure(&self) {
        self.d_failed.set(true);
        self.resetTrail();
    }

    /// `*d_illegalChecker`, which finishInit makes.
    fn illegalChecker(&self) -> Ref<'_, IllegalChecker> {
        Ref::map(self.d_illegalChecker.borrow(), |c| {
            c.as_ref().expect("SmtSolver::finishInit was called")
        })
    }

    /// Finish initialize the preprocessor
    fn finishInitPreprocessor(&self) {
        // determine if we are assigning a preprocess proof generator here
        let pm = self.base.env().getProofManager();
        let pppg: Option<Rc<PreprocessProofGenerator>> =
            pm.map(|pm| pm.getPreprocessProofGenerator());
        self.d_pp.finishInit(
            &self.getTheoryEngine(),
            &self.getPropEngine(),
            pppg.as_ref(),
        );
    }
}
