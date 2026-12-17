//! Port of src/smt/smt_driver.{h,cpp}.
//!
//! The solver for SMT queries in an SolverEngine.
//!
//! eikon: SmtDriver declares virtual methods, so it is a trait whose members
//! are in `SmtDriver_data` (docs/porting.md, "Inheritance and virtual
//! methods"); its non-virtual methods are on `dyn SmtDriver`. The SMT solver
//! and the context manager, which cvc5's driver points to without owning,
//! are `Weak`s; the pipeline is in a `RefCell`, borrowed while a check runs.
//!
//! Left out, as safe mode cannot reach it (docs/porting.md, "Safe mode
//! decides the scope"): in `SmtDriverSingleCall::checkSatNext`, the
//! handling of a negated pipeline, which only global negation makes
//! (`--global-negate` is expert, and cvc5 sets it only off); in
//! `verifyUnknownModel`, the test of `--assign-function-values` (expert, and
//! set only true). The driver for
//! deep restarts (smt_driver_deep_restarts) is not ported, as
//! `--deep-restart` is expert. Tracing is not built (docs/porting.md, "Not
//! built").

use std::cell::{Cell, RefCell};
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::base::exception::{catch, rethrow};
use crate::base::pointer::Pointer;
use crate::context::cdo::CDO;
use crate::expr::node::{Node, TypeCheckingExceptionPrivate};
use crate::include::cvc5::cvc5_types::UnknownExplanation;
use crate::preprocessing::assertion_pipeline::AssertionPipeline;
use crate::smt::context_manager::ContextManager;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::illegal_checker::IllegalChecker;
use crate::smt::logic_exception::LogicException;
use crate::smt::model_verifier::ModelVerifier;
use crate::smt::smt_solver::SmtSolver;
use crate::util::result::{Result, Status};

/// The members of an SmtDriver.
pub struct SmtDriver_data {
    pub base: EnvObj,
    /// The underlying SMT solver
    pub d_smt: Weak<SmtSolver>,
    /// The underlying context manager. This is only required to be provided
    /// if the checkSatNext method ever sets checkAgain to true.
    pub d_ctx: Option<Weak<ContextManager>>,
    /// The assertions to be checked next.
    pub d_ap: RefCell<AssertionPipeline>,
    /// The utility used for checking for illegal inputs
    pub d_illegalChecker: IllegalChecker,
    /// Whether the current call to checkSat has assumptions. If so, the
    /// assertions given to checkSatNext in incremental mode are exactly the
    /// assumptions of that call, since all other assertions were pushed to
    /// the SAT solver when the context was pushed (see notifyPushPre).
    pub d_hasAssumptions: Cell<bool>,
    /// The utility used for verifying candidate models, when the option
    /// modelVerify is enabled.
    pub d_modelVerifier: ModelVerifier,
    /// Whether the last call to checkSat was "sat" due to strengthening an
    /// "unknown" result via verifying the candidate model (see modelVerify).
    pub d_satFromModelVerify: Cell<bool>,
}

impl SmtDriver_data {
    pub fn new(env: &Rc<Env>, smt: &Rc<SmtSolver>, ctx: Option<&Rc<ContextManager>>) -> Self {
        let mut d_ap = AssertionPipeline::new(env);
        // set up proofs, this is done after options are finalized, so the
        // preprocess proof has been setup
        if let Some(pppg) = smt.getPreprocessor().getPreprocessProofGenerator() {
            d_ap.enableProofs(&pppg);
        }
        Self {
            base: EnvObj::new(env),
            d_smt: Rc::downgrade(smt),
            d_ctx: ctx.map(Rc::downgrade),
            d_ap: RefCell::new(d_ap),
            d_illegalChecker: IllegalChecker::new(env),
            d_hasAssumptions: Cell::new(false),
            d_modelVerifier: ModelVerifier::new(env),
            d_satFromModelVerify: Cell::new(false),
        }
    }

    /// The underlying SMT solver, which the solver engine owns.
    pub fn smt(&self) -> Rc<SmtSolver> {
        self.d_smt.get()
    }
}

/// A solver for SMT queries.
///
/// This class manages the initialization of the theory engine and
/// propositional engines and implements the method for checking
/// satisfiability of the current set of assertions.
pub trait SmtDriver {
    fn SmtDriver_data(&self) -> &SmtDriver_data;

    /// Check satisfiability next, return the result.
    ///
    /// If the result is unknown with UnknownExplanation REQUIRES_CHECK_AGAIN,
    /// then this driver will be called to getNextAssertions as described
    /// below and another call to checkSatNext will be made.
    ///
    /// Otherwise, the returned result is the final one returned by the
    /// checkSatisfiability method above.
    fn checkSatNext(&self, ap: &mut AssertionPipeline) -> Result;

    /// Get the next assertions. This is called:
    /// (1) immediately before calls to checkSatNext, where we populate ap
    /// with those that will be checked on the next call to checkSatNext.
    /// (2) in calls to refreshAssertions, where we populate ap with all
    /// assertions that require being pushed to the SAT solver.
    fn getNextAssertions(&self, ap: &mut AssertionPipeline);
}

impl dyn SmtDriver {
    /// Check satisfiability. This invokes the algorithm given by this driver
    /// for checking satisfiability.
    ///
    /// @param assumptions The assumptions for this check-sat call, which are
    /// temporary assertions.
    pub fn checkSat(&self, assumptions: &[Node]) -> Result {
        let d = self.SmtDriver_data();
        let hasAssumptions = !assumptions.is_empty();
        d.d_satFromModelVerify.set(false);
        if let Some(ctx) = &d.d_ctx {
            ctx.get().notifyCheckSat(hasAssumptions);
        }
        d.d_hasAssumptions.set(hasAssumptions);
        let caught = catch(|| {
            {
                let smt = d.smt();
                let mut r#as = smt.getAssertions();
                // then, initialize the assertions
                r#as.setAssumptions(assumptions);
                // eikon: the illegal checker runs in getNextAssertionsInternal,
                // after the global definitions join the assertions, where cvc5
                // calls it here (docs/cvc5-changes.md, "Safe mode checks the
                // assertions before global definitions join them").
            }

            // make the check, where notice smt engine should be fully inited
            // by now

            let rm = d.base.env().getResourceManager();
            // if we are already out of (cumulative) resources, or termination
            // has been requested
            if rm.out() {
                let mut why = UnknownExplanation::INTERRUPTED;
                if rm.outOfResources() {
                    why = UnknownExplanation::RESOURCEOUT;
                } else if rm.outOfTime() {
                    why = UnknownExplanation::TIMEOUT;
                }
                Result::new_unknown(Status::UNKNOWN, why, None)
            } else {
                loop {
                    let result = {
                        let mut ap = d.d_ap.borrow_mut();
                        // get the next assertions, store in d_ap
                        self.getNextAssertionsInternal(&mut ap);
                        // check sat based on the driver strategy
                        self.checkSatNext(&mut ap)
                    };
                    // if we were asked to check again
                    if result.getStatus() == Status::UNKNOWN
                        && result.getUnknownExplanation()
                            == UnknownExplanation::REQUIRES_CHECK_AGAIN
                    {
                        // finish init to construct new theory/prop engine
                        d.smt().finishInit();
                    } else {
                        break result;
                    }
                }
            }
        });
        let mut result = match caught {
            Ok(result) => result,
            Err(t) => {
                if t.is::<LogicException>() {
                    // The exception may have been throw during solving,
                    // backtrack to reset the decision level to the level
                    // expected after this method finishes
                    d.smt().getPropEngine().resetTrail();
                } else if t.is::<TypeCheckingExceptionPrivate>() {
                    // The exception has been throw during solving, backtrack
                    // to reset the decision level to the level expected after
                    // this method finishes. Note that we do not expect type
                    // checking exceptions to occur during solving. However,
                    // if they occur due to a bug, we don't want to
                    // additionally cause an assertion failure.
                    d.smt().getPropEngine().resetTrail();
                }
                rethrow(t)
            }
        };
        // Check whether an unknown result can be strengthened to "sat", which
        // is the case if the candidate model can be verified to satisfy the
        // input assertions. Note this is done before the context is popped
        // below, so that the assumptions of this call are taken into account.
        if d.base.options().borrow().smt().modelVerify
            && result.getStatus() == Status::UNKNOWN
            && self.verifyUnknownModel(&result)
        {
            result = Result::new(Status::SAT, None);
            d.d_satFromModelVerify.set(true);
        }
        if let Some(ctx) = &d.d_ctx {
            ctx.get().notifyCheckSatResult(hasAssumptions);
        }
        result
    }

    /// Refresh the assertions that have been asserted to the underlying SMT
    /// solver. This gets the set of unprocessed assertions of the underlying
    /// SMT solver, preprocesses them, pushes them into the SMT solver.
    ///
    /// We ensure that assertions are refreshed eagerly during user pushes to
    /// ensure that assertions are only preprocessed in one context.
    pub fn refreshAssertions(&self) {
        let d = self.SmtDriver_data();
        let mut ap = d.d_ap.borrow_mut();
        // get the next assertions, store in d_ap
        self.getNextAssertionsInternal(&mut ap);
        // preprocess
        d.smt().preprocess(&mut ap);
        // assert to internal
        d.smt().assertToInternal(&mut ap, None);
    }

    /// Debug check the model of the last call to checkSat, which checks that
    /// the model satisfies all facts asserted to the theory engine.
    ///
    /// @param hardFailure Whether to throw an internal error on failure.
    pub fn debugCheckModels(&self, hardFailure: bool) {
        let d = self.SmtDriver_data();
        // If the result was obtained by verifying a candidate model after an
        // "unknown" result, the theory engine may have asserted facts (e.g.
        // quantified formulas) that are not satisfied by the model, so we skip
        // the check.
        if d.d_satFromModelVerify.get() {
            return;
        }
        let te = d.smt().getTheoryEngine();
        te.checkTheoryAssertionsWithModel(hardFailure);
    }

    // --------------------------------------- callbacks from the context
    // manager

    /// Notify push pre, which is called just before the user context of the
    /// state pushes. This processes all pending assertions.
    pub fn notifyPushPre(&self) {
        // must preprocess the assertions and push them to the SAT solver, to
        // make the state accurate prior to pushing
        self.refreshAssertions();
    }

    /// Notify push post, which is called just after the user context of the
    /// state pushes. This performs a push on the underlying prop engine.
    pub fn notifyPushPost(&self) {
        self.SmtDriver_data().smt().pushPropContext();
    }

    /// Notify pop pre, which is called just before the user context of the
    /// state pops. This performs a pop on the underlying prop engine.
    pub fn notifyPopPre(&self) {
        self.SmtDriver_data().smt().popPropContext();
    }

    /// Notify post solve, which is called once per check-sat query. It is
    /// triggered when the first d_state.doPendingPops() is issued after the
    /// check-sat. This calls the postsolve method of the underlying
    /// TheoryEngine.
    pub fn notifyPostSolve(&self) {
        self.SmtDriver_data().smt().resetTrail();
    }

    // ----------------------------------- end callbacks from the context
    // manager

    /// Get the next assertions, store in ap. Refreshes the SMT solver's
    /// assertions and calls the driver-specific getNextAssertions method.
    fn getNextAssertionsInternal(&self, ap: &mut AssertionPipeline) {
        ap.clear();
        let d = self.SmtDriver_data();
        {
            let smt = d.smt();
            let mut r#as = smt.getAssertions();
            // must first refresh the assertions, in the case global
            // declarations is true
            r#as.refresh();
            // eikon: the assertions are now finalized, with the global
            // definitions among them, we call the illegal checker to verify
            // that any new assertions are legal. cvc5 calls it in checkSat,
            // before the refresh, and refreshAssertions not at all
            // (docs/cvc5-changes.md, "Safe mode checks the assertions before
            // global definitions join them").
            d.d_illegalChecker.checkAssertions(&r#as);
        }
        // get the next assertions based on the implementation of this driver
        self.getNextAssertions(ap);
    }

    /// Called when the result of a check-sat was unknown. This attempts to
    /// verify that the candidate model of the underlying SMT solver satisfies
    /// the input assertions.
    ///
    /// @param r The (unknown) result of the check-sat.
    /// @return true if we successfully verified that the candidate model
    /// satisfies the input assertions, in which case the response of the
    /// check-sat can be strengthened to "sat".
    fn verifyUnknownModel(&self, r: &Result) -> bool {
        let d = self.SmtDriver_data();
        Assert!(r.getStatus() == Status::UNKNOWN);
        // We require having a model, which additionally requires that
        // functions are assigned values.
        {
            let opts = d.base.options();
            let opts = opts.borrow();
            // eikon: cvc5 also tests `--assign-function-values`, which is
            // expert and set only true.
            if !opts.smt().produceModels {
                return false;
            }
        }
        // Do not attempt this if we were interrupted or ran out of resources,
        // since in this case the user asked us to stop spending resources on
        // this query.
        let uexp = r.getUnknownExplanation();
        if uexp != UnknownExplanation::INCOMPLETE
            && uexp != UnknownExplanation::UNKNOWN_REASON
            && uexp != UnknownExplanation::OTHER
        {
            return false;
        }
        // This is the candidate model that would be returned by a call to
        // get-model if we responded unknown for this query.
        let smt = d.smt();
        let m = smt.getTheoryEngine().getModel();
        let r#as = smt.getAssertions();
        let al = r#as.getAssertionList();
        // We disable the resource manager while verifying the model, similar
        // to what is done when building or getting models.
        let rm = d.base.env().getResourceManager();
        rm.setEnabled(false);
        let ret = d.d_modelVerifier.verify(&*m, al);
        rm.setEnabled(true);
        ret
    }
}

/// The default driver, which checks satisfiability of all assertions in a
/// single call.
pub struct SmtDriverSingleCall {
    pub base: SmtDriver_data,
    /// The first index in the assertion list of the underlying SMT solver
    /// that we have not processed yet. The call to getNextAssertions gets all
    /// assertions starting from this index onward.
    d_assertionListIndex: CDO<usize>,
}

impl SmtDriverSingleCall {
    pub fn new(env: &Rc<Env>, smt: &Rc<SmtSolver>, ctx: Option<&Rc<ContextManager>>) -> Self {
        let base = SmtDriver_data::new(env, smt, ctx);
        let d_assertionListIndex = CDO::new(&base.base.userContext(), Some(&0));
        Self {
            base,
            d_assertionListIndex,
        }
    }
}

impl SmtDriver for SmtDriverSingleCall {
    fn SmtDriver_data(&self) -> &SmtDriver_data {
        &self.base
    }

    fn checkSatNext(&self, ap: &mut AssertionPipeline) -> Result {
        let smt = self.base.smt();
        // preprocess
        smt.preprocess(ap);

        if self.base.base.options().borrow().base().preprocessOnly {
            return Result::new_unknown(
                Status::UNKNOWN,
                UnknownExplanation::REQUIRES_FULL_CHECK,
                None,
            );
        }

        // assert to internal
        smt.assertToInternal(ap, Some(self.base.d_hasAssumptions.get()));
        // get result
        smt.checkSatInternal()
    }

    fn getNextAssertions(&self, ap: &mut AssertionPipeline) {
        let smt = self.base.smt();
        let r#as = smt.getAssertions();
        let al = r#as.getAssertionList();
        let alsize = al.size();
        for i in *self.d_assertionListIndex.get()..alsize {
            let a = al.index(i).clone();
            ap.push_back(&a, true, None, None, false);
        }
        self.d_assertionListIndex.set(&alsize);
    }
}
