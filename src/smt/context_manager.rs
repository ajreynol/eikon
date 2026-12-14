//! Port of src/smt/context_manager.{h,cpp}.
//!
//! Utility for maintaining the state of the SAT and user contexts.
//!
//! eikon: a user push notifies the state of a push, and a user pop of a pop,
//! where cvc5 swaps the two notifications (docs/cvc5-changes.md, "The
//! context manager notifies a push as a pop, and a pop as a push"). The
//! state and the driver, which cvc5's manager points to without owning, are
//! `Weak`s; the counters and the levels are in `Cell`s and a `RefCell`, so
//! that the methods take `&self`. Tracing is not built (docs/porting.md,
//! "Not built"). The private `pop`, which nothing calls, is left out
//! (docs/cvc5-changes.md, "Code that nothing reaches").

use std::cell::{Cell, RefCell};
use std::rc::{Rc, Weak};

use crate::base::modal_exception::ModalException;
use crate::base::pointer::Pointer;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::smt_driver::SmtDriver;
use crate::smt::solver_engine_state::SolverEngineState;
use crate::{AlwaysAssert, Assert, throw};

/// This class is a helper for the SolverEngine for managing the user and SAT
/// context levels.
///
/// It maintains a reference to the SolverEngineState for updating the state
/// of the solver. It also maintains a pointer to the SmtDriver, which it
/// notifies when the context is pushed or popped.
///
/// It is not concerned with the assertions; this is handled by the
/// SolverEngine via the SmtDriver.
pub struct ContextManager {
    base: EnvObj,
    /// Reference to the SolverEngineState
    d_state: Weak<SolverEngineState>,
    /// Pointer to the SmtDriver
    d_smt: RefCell<Option<Weak<dyn SmtDriver>>>,
    /// The context levels of user pushes
    d_userLevels: RefCell<Vec<u32>>,
    /// Number of internal pops that have been deferred.
    d_pendingPops: Cell<u32>,
    /// Internal status flag to indicate whether we have been issued a
    /// notifyCheckSat call and have yet to process the "postsolve" methods of
    /// SolverEngine via SolverEngine::notifyPostSolve().
    d_needPostsolve: Cell<bool>,
}

impl ContextManager {
    pub fn new(env: &Rc<Env>, state: &Rc<SolverEngineState>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_state: Rc::downgrade(state),
            d_smt: RefCell::new(None),
            d_userLevels: RefCell::new(Vec::new()),
            d_pendingPops: Cell::new(0),
            d_needPostsolve: Cell::new(false),
        }
    }

    /// Notify that we are resetting the assertions, called when a
    /// reset-assertions command is issued by the user.
    pub fn notifyResetAssertions(&self) {
        self.doPendingPops();
        while !self.d_userLevels.borrow().is_empty() {
            self.userPop();
        }
        // Remember the global push/pop around everything when beyond Start
        // mode (see solver execution modes in the SMT-LIB standard)
        Assert!(self.d_userLevels.borrow().is_empty() && self.base.userContext().getLevel() == 1);
        self.popto(0);
        // push the state to maintain global context around everything
        self.push();
    }

    /// Notify that we are about to call check-sat. This call is made prior to
    /// initializing the assertions. It processes pending pops and pushes a
    /// (user) context if necessary.
    ///
    /// @param hasAssumptions Whether the call to check-satisfiability has
    /// assumptions.
    pub fn notifyCheckSat(&self, hasAssumptions: bool) {
        // push if there are assumptions
        if hasAssumptions {
            self.internalPush();
        }
    }

    /// Notify that the result of the last check-sat was r. This should be
    /// called once immediately following notifyCheckSat() if the check-sat
    /// call returned normal (i.e. it was not interupted).
    ///
    /// @param hasAssumptions Whether the prior call to check-satisfiability
    /// had assumptions. If so, we pop a context.
    pub fn notifyCheckSatResult(&self, hasAssumptions: bool) {
        self.d_needPostsolve.set(true);
        // Pop the context
        if hasAssumptions {
            self.internalPop(None);
        }
    }

    /// Setup the context, which makes a single push to maintain a global
    /// context around everything.
    ///
    /// @param smt The driver that handles notifications from this context
    /// manager
    pub fn setup(&self, smt: &Rc<dyn SmtDriver>) {
        *self.d_smt.borrow_mut() = Some(Rc::downgrade(smt));
        // push the state to maintain global context around everything
        self.push();
    }

    /// Last call to the context manager, which pops all contexts that have
    /// been pushed to the level of the global context.
    pub fn shutdown(&self) {
        self.doPendingPops();

        while self.base.options().borrow().base().incrementalSolving
            && self.base.userContext().getLevel() > 1
        {
            self.internalPop(Some(true));
        }
    }

    /// Cleanup, which pops all contexts to level zero.
    pub fn cleanup(&self) {
        // pop to level zero
        self.popto(0);
    }

    /// Called when the user of SolverEngine issues a push. This corresponds
    /// to the SMT-LIB command push.
    pub fn userPush(&self) {
        // notify the state
        // eikon: notifyUserPush, where cvc5 calls notifyUserPop
        // (docs/cvc5-changes.md, "The context manager notifies a push as a
        // pop, and a pop as a push").
        self.state().notifyUserPush();

        let level = self.base.userContext().getLevel();
        self.d_userLevels.borrow_mut().push(level);
        self.internalPush();
    }

    /// Called when the user of SolverEngine issues a pop. This corresponds to
    /// the SMT-LIB command pop.
    pub fn userPop(&self) {
        // notify the state
        // eikon: notifyUserPop, where cvc5 calls notifyUserPush (as above).
        self.state().notifyUserPop();

        if self.d_userLevels.borrow().is_empty() {
            throw!(ModalException::new(
                "Cannot pop beyond the first user frame"
            ));
        }

        AlwaysAssert!(self.base.userContext().getLevel() > 0);
        AlwaysAssert!(self.lastUserLevel() < self.base.userContext().getLevel());
        while self.lastUserLevel() < self.base.userContext().getLevel() {
            self.internalPop(Some(true));
        }
        self.d_userLevels.borrow_mut().pop();
    }

    /// Get the number of user levels
    pub fn getNumUserLevels(&self) -> usize {
        self.d_userLevels.borrow().len()
    }

    /// Process the pending pops and pushes, if any. This is called before
    /// any query or command to the context.
    pub fn doPendingPops(&self) {
        Assert!(
            self.d_pendingPops.get() == 0 || self.base.options().borrow().base().incrementalSolving
        );
        // check to see if a postsolve() is pending
        if self.d_needPostsolve.get() {
            self.smt().notifyPostSolve();
            self.d_needPostsolve.set(false);
        }
        while self.d_pendingPops.get() > 0 {
            // the context pop is done inside of the SAT solver
            self.smt().notifyPopPre();
            // pop the context
            self.base.userContext().pop();
            self.d_pendingPops.set(self.d_pendingPops.get() - 1);
            // no need for pop post (for now)
        }
    }

    /// Push both the SAT and user contexts
    fn push(&self) {
        self.base.userContext().push();
        self.base.context().push();
    }

    /// Pop the SAT and user contexts to the given level
    fn popto(&self, toLevel: u32) {
        self.base.context().popto(toLevel);
        self.base.userContext().popto(toLevel);
    }

    /// Internal push, which processes the assertions and pushes the context.
    fn internalPush(&self) {
        self.doPendingPops();
        if self.base.options().borrow().base().incrementalSolving {
            // notifies the SolverEngine to process the assertions immediately
            self.smt().notifyPushPre();
            self.base.userContext().push();
            // the context push is done inside of the SAT solver
            self.smt().notifyPushPost();
        }
    }

    /// Internal pop. If immediate is true, this processes any pending pops,
    /// and pops the context. Otherwise, the pop is deferred.
    fn internalPop(&self, immediate: Option<bool>) {
        if self.base.options().borrow().base().incrementalSolving {
            self.d_pendingPops.set(self.d_pendingPops.get() + 1);
        }
        if immediate.unwrap_or(false) {
            self.doPendingPops();
        }
    }

    /// The state, which the solver engine owns.
    fn state(&self) -> Rc<SolverEngineState> {
        self.d_state.get()
    }

    /// The driver, which setup must have given.
    fn smt(&self) -> Rc<dyn SmtDriver> {
        self.d_smt
            .borrow()
            .as_ref()
            .expect("ContextManager::setup was called")
            .get()
    }

    /// `d_userLevels.back()`
    fn lastUserLevel(&self) -> u32 {
        *self.d_userLevels.borrow().last().expect("a user level")
    }
}
