//! Port of src/smt/solver_engine_state.{h,cpp}.
//!
//! Utility for maintaining the state of the SMT engine.
//!
//! eikon: `notifyFullyInited`, which cvc5 declares and never defines or
//! calls, is left out (docs/cvc5-changes.md, "Code that nothing reaches").
//! `notifyQuantElim` (eikon only) counts a `get-qe` query as a query, which
//! cvc5 does not (docs/cvc5-changes.md, "A get-qe query stays asserted
//! without `--incremental`"). The status solver, which cvc5's state points
//! to without owning, is a `Weak`. The members that change are in `Cell`s and `RefCell`s, so that
//! the methods take `&self`.

use std::cell::{Cell, RefCell};
use std::rc::{Rc, Weak};

use crate::base::exception::Exception;
use crate::base::modal_exception::ModalException;
use crate::base::ostream::stringstream;
use crate::base::pointer::Pointer;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::smt_mode::SmtMode;
use crate::smt::solver_engine::SolverEngine;
use crate::util::result::{Result, Status};
use crate::util::synth_result::{SynthResult, SynthResultStatus};
use crate::{Assert, stream, throw};

/// This utility is responsible for maintaining the basic state of the
/// SolverEngine.
///
/// It has no concept of anything related to the assertions of the
/// SolverEngine, or more generally it does not depend on Node.
///
/// This class has three sets of interfaces:
/// (1) notification methods that are used by SolverEngine to notify when an
/// event occurs (e.g. the beginning of a check-sat call), (2) general
/// information queries, including the mode that the SolverEngine is in,
/// based on the notifications it has received.
pub struct SolverEngineState {
    base: EnvObj,
    /// Whether or not the SolverEngine is fully initialized
    /// (post-construction). This post-construction initialization is
    /// automatically triggered by the use of the SolverEngine which calls the
    /// finishInit method above; e.g. when the first formula is asserted, a
    /// call to simplify() is issued, a scope is pushed, etc.
    d_fullyInited: Cell<bool>,
    /// Whether or not a notifyCheckSat call has been made, which corresponds
    /// to when a checkSatisfiability() has already been made through the
    /// SolverEngine.  If true, and incrementalSolving is false, then
    /// attempting an additional checks for satisfiability will fail with a
    /// ModalException during notifyCheckSat.
    d_queryMade: Cell<bool>,
    /// Most recent result of last checkSatisfiability in the SolverEngine.
    d_status: RefCell<Result>,
    /// The solver engine that is responsible for the checkSatisfiability
    /// result.
    d_statusSolver: RefCell<Option<Weak<SolverEngine>>>,
    /// The expected status of the next satisfiability check.
    d_expectedStatus: RefCell<Result>,
    /// The SMT mode, for details see enumeration above.
    d_smtMode: Cell<SmtMode>,
}

impl SolverEngineState {
    pub fn new(env: &Rc<Env>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_fullyInited: Cell::new(false),
            d_queryMade: Cell::new(false),
            d_status: RefCell::new(Result::default()),
            d_statusSolver: RefCell::new(None),
            d_expectedStatus: RefCell::new(Result::default()),
            d_smtMode: Cell::new(SmtMode::START),
        }
    }

    /// Notify that the expected status of the next check-sat is given by the
    /// string status, which should be one of "sat", "unsat" or "unknown".
    pub fn notifyExpectedStatus(&self, status: &str) {
        Assert!(
            status == "sat" || status == "unsat" || status == "unknown",
            "SolverEngineState::notifyExpectedStatus: unexpected status string {}",
            status
        );
        let filename = self.base.options().borrow().driver().filename.clone();
        *self.d_expectedStatus.borrow_mut() = Result::new_str(status, Some(filename));
        Assert!(self.d_expectedStatus.borrow().getStatus() != Status::NONE);
    }

    /// Notify there was a declaration
    pub fn notifyDeclaration(&self) {
        // go to ASSERT
        self.d_smtMode.set(SmtMode::ASSERT);
    }

    /// Notify there was a function definition. Invalidates the previous
    /// check-sat result without interrupting synthesis, abduction or
    /// interpolation enumeration.
    pub fn notifyDefinition(&self) {
        let mode = self.d_smtMode.get();
        if mode == SmtMode::SAT || mode == SmtMode::SAT_UNKNOWN || mode == SmtMode::UNSAT {
            self.d_smtMode.set(SmtMode::ASSERT);
        }
    }

    /// Notify there was an assertion. Invalidates the previous check-sat
    /// result in the same way as notifyDefinition.
    pub fn notifyAssertion(&self) {
        // asserting a formula is treated the same as a definition
        self.notifyDefinition();
    }

    /// Notify that we are about to call check-sat. This call is made prior to
    /// initializing the assertions.
    pub fn notifyCheckSat(&self) {
        // process the pending pops
        if self.d_queryMade.get() && !self.base.options().borrow().base().incrementalSolving {
            throw!(ModalException::new(
                "Cannot make multiple queries unless incremental solving is enabled (try --incremental)"
            ));
        }

        // Note we are in assert mode
        self.d_smtMode.set(SmtMode::ASSERT);
    }

    /// Called when the user of SolverEngine issues a push. This corresponds
    /// to the SMT-LIB command push.
    pub fn notifyUserPush(&self) {
        if !self.base.options().borrow().base().incrementalSolving {
            throw!(ModalException::new(
                "Cannot push when not solving incrementally (use --incremental)"
            ));
        }
        // The problem isn't really "extended" yet, but this disallows
        // get-model after a push, simplifying our lives somewhat and
        // staying symmetric with pop.
        self.d_smtMode.set(SmtMode::ASSERT);
    }

    /// Called when the user of SolverEngine issues a pop. This corresponds to
    /// the SMT-LIB command pop.
    pub fn notifyUserPop(&self) {
        if !self.base.options().borrow().base().incrementalSolving {
            throw!(ModalException::new(
                "Cannot pop when not solving incrementally (use --incremental)"
            ));
        }
        // The problem isn't really "extended" yet, but this disallows
        // get-model after a pop, simplifying our lives somewhat.  It might
        // not be strictly necessary to do so, since the pops occur lazily,
        // but also it would be weird to have a legally-executed (get-model)
        // that only returns a subset of the assignment (because the rest
        // is no longer in scope!).
        self.d_smtMode.set(SmtMode::ASSERT);
    }

    /// Notify that the result of the last check-sat was r. This should be
    /// called once immediately following notifyCheckSat() if the check-sat
    /// call returned normal (i.e. it was not interupted).
    ///
    /// @param r The result of the check-sat call.
    pub fn notifyCheckSatResult(&self, r: &Result, solver: Option<&Rc<SolverEngine>>) {
        // Note that a query has been made
        self.d_queryMade.set(true);
        // Remember the status
        *self.d_status.borrow_mut() = r.clone();
        // Check against expected status, if it is set
        let expected = self.d_expectedStatus.borrow().clone();
        if expected.getStatus() != Status::NONE {
            let status = self.d_status.borrow().clone();
            // unknown results don't give an error
            if !expected.isUnknown() && !status.isUnknown() && status != expected {
                let mut ss = stringstream::new();
                stream!(&mut ss, "Expected result ", &expected, " but got ", &status);
                throw!(Exception::new(ss.str()));
            }
        }
        // clear expected status
        *self.d_expectedStatus.borrow_mut() = Result::default();
        // Update the SMT mode
        match self.d_status.borrow().getStatus() {
            Status::UNSAT => self.d_smtMode.set(SmtMode::UNSAT),
            Status::SAT => self.d_smtMode.set(SmtMode::SAT),
            _ => self.d_smtMode.set(SmtMode::SAT_UNKNOWN),
        }
        // store the status solver
        *self.d_statusSolver.borrow_mut() = solver.map(Rc::downgrade);
    }

    /// eikon: notify that a quantifier elimination query was made, which
    /// counts as a query as check-sat does, but changes neither the status
    /// nor the mode. cvc5 does not count it (docs/cvc5-changes.md, "A get-qe
    /// query stays asserted without `--incremental`").
    pub fn notifyQuantElim(&self) {
        self.d_queryMade.set(true);
    }

    /// Notify that the result of the last check-synth or check-synth-next was
    /// r.
    /// @param r The result of the check-synth or check-synth-next call.
    pub fn notifyCheckSynthResult(&self, r: &SynthResult) {
        self.d_queryMade.set(true);
        if r.getStatus() == SynthResultStatus::SOLUTION {
            // successfully generated a synthesis solution, update to synth
            // state
            self.d_smtMode.set(SmtMode::SYNTH);
        } else {
            // failed, we revert to the assert state
            self.d_smtMode.set(SmtMode::ASSERT);
        }
    }

    /// Notify that we finished an abduction query, where success is whether
    /// the command was successful. This is managed independently of the
    /// above calls for notifying check-sat. In other words, if a get-abduct
    /// command is issued to an SolverEngine, it may use a satisfiability call
    /// (if desired) to solve the abduction query. This method is called *in
    /// addition* to the above calls to notifyCheckSat / notifyCheckSatResult
    /// in this case. In particular, it is called after these two methods are
    /// completed. This overwrites the SMT mode to the "ABDUCT" mode if the
    /// call to abduction was successful.
    pub fn notifyGetAbduct(&self, success: bool) {
        if success {
            // successfully generated an abduct, update to abduct state
            self.d_smtMode.set(SmtMode::ABDUCT);
        } else {
            // failed, we revert to the assert state
            self.d_smtMode.set(SmtMode::ASSERT);
        }
    }

    /// Notify that we finished an interpolation query, where success is
    /// whether the command was successful. This is managed independently of
    /// the above calls for notifying check-sat. In other words, if a
    /// get-interpolant command is issued to an SolverEngine, it may use a
    /// satisfiability call (if desired) to solve the interpolation query.
    /// This method is called *in addition* to the above calls to
    /// notifyCheckSat / notifyCheckSatResult in this case. In particular, it
    /// is called after these two methods are completed. This overwrites the
    /// SMT mode to the "INTERPOL" mode if the call to interpolation was
    /// successful.
    pub fn notifyGetInterpol(&self, success: bool) {
        if success {
            // successfully generated an interpolant, update to interpol state
            self.d_smtMode.set(SmtMode::INTERPOL);
        } else {
            // failed, we revert to the assert state
            self.d_smtMode.set(SmtMode::ASSERT);
        }
    }

    /// Notify that we finished a find-synth or find-synth-next query, where
    /// success is whether the command was successful.
    pub fn notifyFindSynth(&self, success: bool) {
        if success {
            self.d_smtMode.set(SmtMode::FIND_SYNTH);
        } else {
            // failed, we revert to the assert state
            self.d_smtMode.set(SmtMode::ASSERT);
        }
    }

    /// Set that we are in a fully initialized state.
    pub fn markFinishInit(&self) {
        // set the flag to remember that we are fully initialized
        self.d_fullyInited.set(true);
    }

    //---------------------------- queries

    /// Return true if the SolverEngine is fully initialized
    /// (post-construction). This post-construction initialization is
    /// automatically triggered by the use of the SolverEngine; e.g. when the
    /// first formula is asserted, a call to simplify() is issued, a scope is
    /// pushed, etc.
    pub fn isFullyInited(&self) -> bool {
        self.d_fullyInited.get()
    }

    /// @return True if a call to check-sat or check-synth has been made and
    /// completed. Other calls (e.g., get-interpolant, get-abduct, get-qe) do
    /// not impact this, since they are handled independently via subsolvers.
    pub fn isQueryMade(&self) -> bool {
        self.d_queryMade.get()
    }

    /// Get the status of the last check-sat
    pub fn getStatus(&self) -> Result {
        self.d_status.borrow().clone()
    }

    /// Get the solver engine that is responsible for the checkSatisfiability
    /// result. If null, then the parent solver engine is assumed.
    pub fn getStatusSolver(&self) -> Option<Rc<SolverEngine>> {
        self.d_statusSolver.borrow().as_ref().map(|s| s.get())
    }

    /// Get the SMT mode we are in
    pub fn getMode(&self) -> SmtMode {
        self.d_smtMode.get()
    }
    //---------------------------- end queries
}
