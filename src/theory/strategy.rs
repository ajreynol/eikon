//! Port of src/theory/strategy.{h,cpp}.
//!
//! StrategyBase declares virtual methods, so it is a trait whose members are
//! in `StrategyBase_data` (docs/porting.md, "Inheritance and virtual
//! methods"); its theory state and inference manager, which the theory owns,
//! are `Weak`s. Its members are in `RefCell`s and `Cell`s, as its methods
//! take `&self`. Trace output is omitted, as in the safe build.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::Weak;

use crate::Assert;
use crate::base::pointer::Pointer;
use crate::theory::inference_manager_buffered::InferenceManagerBuffered;
use crate::theory::step::Step;
use crate::theory::theory::Effort;
use crate::theory::theory_id::TheoryId;
use crate::theory::theory_state::TheoryState;

/// The members of StrategyBase.
pub struct StrategyBase_data {
    // eikon: read only by the trace output of postCheck in cvc5.
    #[allow(dead_code)]
    d_theoryId: TheoryId,
    pub d_state: Weak<dyn TheoryState>,
    pub d_im: Weak<dyn InferenceManagerBuffered>,
    /// Whether the strategy has been initialized.
    d_strategyInit: Cell<bool>,
    /// The flat ordered list of steps, with BREAK markers interleaved.
    d_steps: RefCell<Vec<(Step, Effort)>>,
    /// For each effort, the [begin,end] index range into d_inferSteps.
    d_stratSteps: RefCell<BTreeMap<Effort, (usize, usize)>>,
    /// Scratch: per-effort begin indices recorded by markStartEffort.
    d_stepBegin: RefCell<BTreeMap<Effort, usize>>,
    /// Scratch: per-effort end indices recorded by markEndEffort.
    d_stepEnd: RefCell<BTreeMap<Effort, usize>>,
}

impl StrategyBase_data {
    pub fn new(
        id: TheoryId,
        state: &Weak<dyn TheoryState>,
        im: &Weak<dyn InferenceManagerBuffered>,
    ) -> Self {
        Self {
            d_theoryId: id,
            d_state: state.clone(),
            d_im: im.clone(),
            d_strategyInit: Cell::new(false),
            d_steps: RefCell::new(Vec::new()),
            d_stratSteps: RefCell::new(BTreeMap::new()),
            d_stepBegin: RefCell::new(BTreeMap::new()),
            d_stepEnd: RefCell::new(BTreeMap::new()),
        }
    }
}

/// Generic base class for a theory "strategy".
///
/// A strategy is an ordered list of inference steps that a theory runs during
/// its standard, full or last-call effort check.
///
/// A new theory can add a strategy with only a few lines of theory-specific
/// code. A theory specializes it by:
///   1. adding enum `Step` with its own inference steps.
///   2. deriving `class Strategy : public StrategyBase { ... }`;
///   3. implementing initializeStrategy() to build the list using the
///      protected helpers below (markStartEffort / addStrategyStep /
///      markEndEffort / finishInit).
///
/// This class owns the *recipe* (the ordered list and its per-effort slices),
/// the single-pass driver runStrategy(), and the standard fixpoint check loop
/// postCheck() that repeatedly runs the strategy and flushes pending
/// inferences. The per-step dispatch (runStep) is implemented by each theory,
/// since steps map to theory-specific sub-solvers.
///
/// The step list is stored flat. For an effort e, the steps to run are the
/// half-open iterator range [stepBegin(e), stepEnd(e)).
pub trait StrategyBase {
    fn StrategyBase_data(&self) -> &StrategyBase_data;

    /// Has initializeStrategy() finished building the strategy?
    fn isStrategyInit(&self) -> bool {
        self.StrategyBase_data().d_strategyInit.get()
    }

    /// Is there a sequence of steps registered for effort e?
    fn hasStrategyEffort(&self, e: Effort) -> bool {
        self.StrategyBase_data()
            .d_stratSteps
            .borrow()
            .contains_key(&e)
    }

    /// Begin iterator over the steps to run at effort e.
    ///
    /// eikon: the index of the step in the list.
    fn stepBegin(&self, e: Effort) -> usize {
        let steps = self.StrategyBase_data().d_stratSteps.borrow();
        let it = steps.get(&e);
        Assert!(it.is_some());
        it.expect("no steps for this effort").0
    }

    /// End iterator over the steps to run at effort e.
    ///
    /// eikon: the index of the step in the list.
    fn stepEnd(&self, e: Effort) -> usize {
        let steps = self.StrategyBase_data().d_stratSteps.borrow();
        let it = steps.get(&e);
        Assert!(it.is_some());
        it.expect("no steps for this effort").1
    }

    /// Build the strategy. Implemented by each theory's derived class. A
    /// typical implementation looks like:
    ///
    ///   if (isStrategyInit()) return;
    ///   markStartEffort(Theory::EFFORT_FULL);
    ///   addStrategyStep(MY_FIRST_STEP);
    ///   ...
    ///   addStrategyStep(MY_LAST_STEP);
    ///   markEndEffort(Theory::EFFORT_FULL);
    ///   finishInit();
    ///
    /// Multiple efforts (e.g. EFFORT_LAST_CALL) can be registered by issuing
    /// additional markStartEffort/.../markEndEffort blocks before
    /// finishInit().
    fn initializeStrategy(&self);

    /// Run the steps registered for effort e in order, dispatching each via
    /// runStep() and yielding at BREAK markers once something has been
    /// processed or a conflict is found. This is a single pass; the standard
    /// check loop around it is postCheck().
    fn runStrategy(&self, e: Effort) {
        let d = self.StrategyBase_data();
        let mut it = self.stepBegin(e);
        let end = self.stepEnd(e);
        while it != end {
            let (curr, effort) = d.d_steps.borrow()[it];
            if curr == Step::BREAK {
                // A step may either buffer its conclusions as pending
                // facts/lemmas (caught by hasPending) or assert facts / send
                // lemmas immediately (caught by hasSent, which also covers
                // conflicts). Accounting for both lets the BREAK markers fire
                // regardless of which style a theory uses to emit inferences:
                // the relations solver, for instance, flushes its own lemmas,
                // so nothing is left pending for hasPending to see.
                let im = d.d_im.get();
                if im.hasSent() || im.hasPending() {
                    break;
                }
            } else {
                self.runStep(curr, e, effort);
                if d.d_state.get().isInConflict() {
                    break;
                }
            }
            it += 1;
        }
    }

    /// The standard full/last-call effort check loop for a theory whose
    /// inference steps are organized as a strategy. It repeatedly runs the
    /// strategy for effort e and sends the resulting pending facts/lemmas via
    /// the inference manager until a conflict or lemma is produced or nothing
    /// is pending. It is a no-op if we are already in conflict, a new SAT
    /// decision is pending, or the strategy has no steps registered for
    /// effort e. A derived class may override this to do theory-specific work
    /// around the loop (e.g. flushing facts buffered during notifyFact) and
    /// call StrategyBase::postCheck to run the loop itself.
    fn postCheck(&self, e: Effort) {
        StrategyBase_postCheck(self, e)
    }

    /// Execute a single inference step.
    fn runStep(&self, s: Step, e: Effort, effort: Effort);

    /// Append step s (running at the given effort) to the strategy. If
    /// addBreak is true (default), a BREAK marker is appended after it, which
    /// the theory's runStrategy uses as a yield point.
    fn addStrategyStep(&self, s: Step, effort: Option<Effort>, addBreak: Option<bool>) {
        let effort = effort.unwrap_or(Effort::EFFORT_FULL);
        Assert!(s != Step::BREAK);
        let mut steps = self.StrategyBase_data().d_steps.borrow_mut();
        steps.push((s, effort));
        if addBreak.unwrap_or(true) {
            steps.push((Step::BREAK, effort));
        }
    }

    /// Mark that the steps for effort e begin at the current end of the list.
    /// Call this immediately before adding the steps for effort e.
    fn markStartEffort(&self, e: Effort) {
        let d = self.StrategyBase_data();
        let n = d.d_steps.borrow().len();
        d.d_stepBegin.borrow_mut().insert(e, n);
    }

    /// Mark that the steps for effort e end at the current end of the list.
    /// Call this immediately after adding the steps for effort e. The
    /// recorded end index is the trailing BREAK of the last step (size()-1),
    /// which is excluded from iteration; see the class-level note on
    /// stepEnd().
    fn markEndEffort(&self, e: Effort) {
        let d = self.StrategyBase_data();
        // markStartEffort(e) must have been called before markEndEffort(e),
        // and at least one step must have been added for effort e.
        let n = d.d_steps.borrow().len();
        Assert!(d.d_stepBegin.borrow().contains_key(&e));
        Assert!(n > d.d_stepBegin.borrow()[&e]);
        d.d_stepEnd.borrow_mut().insert(e, n - 1);
    }

    /// Finalize the strategy: compute the per-effort index ranges from the
    /// marks recorded above and flag the strategy as initialized. Must be
    /// called once, after all steps and effort marks have been added.
    fn finishInit(&self) {
        let d = self.StrategyBase_data();
        {
            let begins = d.d_stepBegin.borrow();
            let ends = d.d_stepEnd.borrow();
            let mut strat = d.d_stratSteps.borrow_mut();
            for (&e, &b) in begins.iter() {
                let itEnd = ends.get(&e);
                Assert!(itEnd.is_some());
                strat.insert(e, (b, *itEnd.expect("an end for each effort")));
            }
        }
        // the begin/end marks are scratch state only needed while building
        // the strategy; drop them so no stale data persists after
        // initialization.
        d.d_stepBegin.borrow_mut().clear();
        d.d_stepEnd.borrow_mut().clear();
        d.d_strategyInit.set(true);
    }
}

/// `StrategyBase::postCheck`, which overrides call.
pub fn StrategyBase_postCheck<T: StrategyBase + ?Sized>(this: &T, e: Effort) {
    Assert!(this.isStrategyInit());
    let d = this.StrategyBase_data();
    let state = d.d_state.get();
    let im = d.d_im.get();
    if !state.isInConflict() && !state.getValuation().needCheck() && this.hasStrategyEffort(e) {
        loop {
            im.reset();
            this.runStrategy(e);
            // Remember if this round produced work. Conclusions may be
            // buffered as pending facts/lemmas (hasPending), or facts may be
            // asserted immediately to the equality engine, which only shows
            // up via hasSentFact. Either case means the round was productive
            // and we should iterate again (unless we end up sending a lemma
            // or hitting a conflict below).
            let hadPending = im.hasPending() || im.hasSentFact();
            // Send the facts *and* the lemmas. We send lemmas regardless of
            // whether we send facts since some lemmas cannot be dropped.
            // Other lemmas are otherwise avoided by aborting the strategy
            // when a fact is ready.
            im.doPending();
            // Did we successfully send a lemma? Notice that if hasPending =
            // true and sentLemma = false, then the above call may have:
            // (1) had no pending lemmas, but successfully processed pending
            // facts,
            // (2) unsuccessfully processed pending lemmas.
            // In either case, we repeat the strategy if we are not in
            // conflict.
            let sentLemma = im.hasSentLemma();
            // repeat if we did not add a lemma or conflict, and we had
            // pending facts or lemmas.
            if state.isInConflict() || sentLemma || !hadPending {
                break;
            }
        }
    }
    Assert!(!im.hasPendingFact());
    Assert!(!im.hasPendingLemma());
}
