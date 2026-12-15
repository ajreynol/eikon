//! Port of src/theory/sets/strategy.{h,cpp}.
//!
//! The sets solver that owns this strategy is a `Weak`, as are the state and
//! inference manager that StrategyBase holds.
//!
//! The steps that run only with what safe mode excludes are left out
//! (docs/porting.md, "Safe mode decides the scope"; theory/step.rs):
//! SETS_CHECK_RELATIONS, SETS_CHECK_TRANSITIVE_CLOSURE_DOWN and _UP,
//! SETS_CHECK_FILTER, SETS_CHECK_MAP, SETS_CHECK_GROUP, SETS_CHECK_CARDINALITY
//! and SETS_CHECK_COMPREHENSION. In safe mode their methods neither send nor
//! leave pending anything, and the BREAK after each of them breaks only if
//! something was sent or is pending, so leaving them out changes nothing.
//! Trace output is omitted, as in the safe build.

use std::rc::Weak;

use crate::base::pointer::Pointer;
use crate::theory::inference_manager_buffered::InferenceManagerBuffered;
use crate::theory::sets::theory_sets_private::TheorySetsPrivate;
use crate::theory::step::Step;
use crate::theory::strategy::{StrategyBase, StrategyBase_data, StrategyBase_postCheck};
use crate::theory::theory::{EFFORT_FULL, Effort};
use crate::theory::theory_id::THEORY_SETS;
use crate::theory::theory_state::TheoryState;
use crate::{Assert, Unreachable};

/// The strategy of theory of sets.
/// This class supplies the sets-specific step ordering in
/// initializeStrategy() and dispatches each step (via runStep) to the
/// corresponding check method on the owning TheorySetsPrivate.
pub struct Strategy {
    base: StrategyBase_data,
    /// The sets solver that owns this strategy and implements the steps.
    d_setsSolver: Weak<TheorySetsPrivate>,
}

impl Strategy {
    pub fn new(
        parent: &Weak<TheorySetsPrivate>,
        state: &Weak<dyn TheoryState>,
        im: &Weak<dyn InferenceManagerBuffered>,
    ) -> Self {
        Self {
            base: StrategyBase_data::new(THEORY_SETS, state, im),
            d_setsSolver: parent.clone(),
        }
    }
}

impl StrategyBase for Strategy {
    fn StrategyBase_data(&self) -> &StrategyBase_data {
        &self.base
    }

    /// initialize the strategy
    ///
    /// This makes a series of calls to addStrategyStep (inherited from
    /// StrategyBase) to build the sets strategy.
    fn initializeStrategy(&self) {
        // initialize the strategy if not already done so
        if self.isStrategyInit() {
            return;
        }
        // the full-effort strategy
        self.markStartEffort(EFFORT_FULL);
        // add the ence steps
        self.addStrategyStep(Step::SETS_CHECK_RESET, None, None);
        self.addStrategyStep(Step::SETS_CHECK_BASIC, None, None);
        self.addStrategyStep(Step::SETS_CHECK_DISEQUALITY, None, None);
        self.markEndEffort(EFFORT_FULL);
        // set the beginning/ending ranges and mark the strategy as initialized
        self.finishInit();
    }

    /// Execute a single inference step by dispatching to the matching check
    /// method on the owning TheorySetsPrivate.
    fn runStep(&self, s: Step, _e: Effort, _effort: Effort) {
        let setsSolver = self.d_setsSolver.upgrade();
        Assert!(setsSolver.is_some());
        let setsSolver = setsSolver.expect("the sets solver of the strategy");
        match s {
            Step::SETS_CHECK_RESET => setsSolver.fullEffortReset(),
            Step::SETS_CHECK_BASIC => setsSolver.checkBasic(),
            Step::SETS_CHECK_DISEQUALITY => setsSolver.checkDisequalities(),
            _ => Unreachable!(),
        }
    }

    /// Flush the facts that sets buffered before this check, then run the
    /// standard check loop of StrategyBase::postCheck.
    fn postCheck(&self, e: Effort) {
        // Flush any facts that were buffered before this check so that the
        // strategy runs on an up-to-date equality engine. Note this is
        // currently a no-op: sets asserts its internal facts eagerly and never
        // buffers pending facts.
        self.base.d_im.get().doPendingFacts();
        StrategyBase_postCheck(self, e);
    }
}
