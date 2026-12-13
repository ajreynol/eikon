//! Port of src/util/resource_manager.{h,cpp}.
//!
//! Provides mechanisms to limit resources.
//!
//! This file provides the ResourceManager class. It can be used to impose
//! (cumulative and per-call) resource limits on the solver, as well as per-call
//! time limits.
//!
//! eikon: what cvc5 holds as a pointer or a reference to an object that
//! outlives this one is shared: the options as an `Rc<RefCell<Options>>`, the
//! listeners and the parent as `Weak`s (docs/porting.md, "Mutual references").
//! The manager is shared too, so its state is in cells.
//!
//! Left out: the weights of the resources and inferences, as `--rweight` is an
//! expert option, so that each costs 1; `getRemainingTime`, which only the
//! interfaces to CryptoMiniSat and CoCoA call, libraries that the safe build
//! has not; `ArithNlCoveringStep`, which only the coverings solver spends
//! (libpoly); `getTimeUsage` and `getResourceUsage`, which only trace output
//! asks for; and, as nothing in cvc5 reads or spends them
//! (docs/cvc5-changes.md, "Code that nothing reaches"), `getResourceRemaining`,
//! `d_thisCallResourceBudget` and four resources.

use std::cell::{Cell, RefCell};
use std::fmt;
use std::rc::{Rc, Weak};
use std::time::{Duration, SystemTime};

use crate::base::listener::Listener;
use crate::options::options::Options;
use crate::theory::inference_id::InferenceId;
use crate::util::statistics_registry::StatisticsRegistry;
use crate::util::statistics_stats::{HistogramStat, IntStat, ReferenceStat};

/// This class implements a easy to use wall clock timer based on
/// `SystemTime`.
#[derive(Default)]
pub struct WallClockTimer {
    /// The start of this timer, and the point in time when it expires; none if
    /// the timer is not active.
    d_start_limit: Cell<Option<(SystemTime, SystemTime)>>,
}

impl WallClockTimer {
    /// Checks whether this timer is active.
    pub fn on(&self) -> bool {
        self.d_start_limit.get().is_some()
    }
    /// Activates this timer with a timeout in milliseconds.
    /// If millis is zero, the timer is deactivated.
    ///
    /// eikon: a timeout too long for the clock to express deactivates it too.
    pub fn set(&self, millis: u64) {
        let d_start = SystemTime::now();
        let d_limit = match millis {
            0 => None,
            _ => d_start.checked_add(Duration::from_millis(millis)),
        };
        self.d_start_limit
            .set(d_limit.map(|d_limit| (d_start, d_limit)));
    }
    /// Checks whether the current timeout has expired.
    pub fn expired(&self) -> bool {
        // whether d_limit is in the past
        self.d_start_limit
            .get()
            .is_some_and(|(_, d_limit)| d_limit <= SystemTime::now())
    }
}

/*---------------------------------------------------------------------------*/

/// Types of resources.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Resource {
    ArithPivotStep,
    BvSatStep,
    CnfStep,
    DecisionStep,
    LemmaStep,
    PreprocessStep,
    QuantifierStep,
    RestartStep,
    RewriteStep,
    SatConflictStep,
    SygusCheckStep,
    TheoryCheckStep,
    TheoryFullCheckStep,
    FindSynthStep,
}

impl Resource {
    /// eikon: every resource in order, for a test to go through them.
    pub const ALL: &[Resource] = &[
        Resource::ArithPivotStep,
        Resource::BvSatStep,
        Resource::CnfStep,
        Resource::DecisionStep,
        Resource::LemmaStep,
        Resource::PreprocessStep,
        Resource::QuantifierStep,
        Resource::RestartStep,
        Resource::RewriteStep,
        Resource::SatConflictStep,
        Resource::SygusCheckStep,
        Resource::TheoryCheckStep,
        Resource::TheoryFullCheckStep,
        Resource::FindSynthStep,
    ];

    pub fn toString(self) -> &'static str {
        match self {
            Resource::ArithPivotStep => "ArithPivotStep",
            Resource::BvSatStep => "BvSatStep",
            Resource::CnfStep => "CnfStep",
            Resource::DecisionStep => "DecisionStep",
            Resource::LemmaStep => "LemmaStep",
            Resource::PreprocessStep => "PreprocessStep",
            Resource::QuantifierStep => "QuantifierStep",
            Resource::RestartStep => "RestartStep",
            Resource::RewriteStep => "RewriteStep",
            Resource::SatConflictStep => "SatConflictStep",
            Resource::SygusCheckStep => "SygusCheckStep",
            Resource::TheoryCheckStep => "TheoryCheckStep",
            Resource::TheoryFullCheckStep => "TheoryFullCheckStep",
            Resource::FindSynthStep => "FindSynthStep",
        }
    }
}

impl fmt::Display for Resource {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.toString())
    }
}

struct Statistics {
    /// Held for its destructor, which commits the value.
    _d_resourceUnitsUsed: ReferenceStat<u64>,
    d_spendResourceCalls: IntStat,
    d_inferenceIdSteps: HistogramStat<InferenceId>,
    d_resourceSteps: HistogramStat<Resource>,
}

impl Statistics {
    fn new(stats: &StatisticsRegistry, d_cumulativeResourceUsed: &Rc<Cell<u64>>) -> Self {
        Statistics {
            _d_resourceUnitsUsed: stats.registerReference(
                "resource::resourceUnitsUsed",
                Some(d_cumulativeResourceUsed),
                None,
            ),
            d_spendResourceCalls: stats.registerInt("resource::spendResourceCalls", None),
            d_inferenceIdSteps: stats.registerHistogram("resource::steps::inference-id", None),
            d_resourceSteps: stats.registerHistogram("resource::steps::resource", None),
        }
    }
}

/*---------------------------------------------------------------------------*/

/// The terminator of a resource manager. eikon: shared, so that it can replace
/// itself while it is asked.
pub type Terminator = Rc<dyn Fn() -> bool>;

/// This class manages resource limits (cumulative or per call), (per call)
/// time limits, and termination requests via a user-provided terminator. The
/// available resources are listed in Resource.
pub struct ResourceManager {
    d_options: Rc<RefCell<Options>>,

    /// If the resource manager is not enabled, then the checks whether we are
    /// out of resources are disabled. Resources are still spent, however.
    d_enabled: Cell<bool>,

    /// The per-call wall clock timer.
    d_perCallTimer: WallClockTimer,

    /// The total amount of resources used.
    d_cumulativeResourceUsed: Rc<Cell<u64>>,

    /// The amount of resources used during this call.
    d_thisCallResourceUsed: Cell<u64>,

    /// Receives a notification on reaching a limit.
    d_listeners: RefCell<Vec<Weak<dyn Listener>>>,

    /// The terminator, none if not set.
    d_terminator: RefCell<Option<Terminator>>,
    /// Whether a call is in progress, i.e., between beginCall() and refresh().
    d_inCall: Cell<bool>,
    /// The number of checks of the terminator during the current call.
    d_terminatorChecks: Cell<u64>,
    /// The resource manager of the parent solver, if any.
    d_parent: RefCell<Option<Weak<ResourceManager>>>,
    /// Whether termination has been requested during the current call.
    d_terminationRequested: Cell<bool>,

    /// The statistics object
    d_statistics: Statistics,
}

impl ResourceManager {
    /// The number of checks per poll of the terminator, which keeps the
    /// overhead of calling potentially expensive terminators (e.g., of the
    /// language bindings) low.
    const TERMINATOR_POLL_INTERVAL: u64 = 100;

    /// Construct a resource manager.
    pub fn new(stats: &StatisticsRegistry, options: &Rc<RefCell<Options>>) -> Self {
        let d_cumulativeResourceUsed = Rc::new(Cell::new(0));
        ResourceManager {
            d_options: Rc::clone(options),
            d_enabled: Cell::new(true),
            d_perCallTimer: WallClockTimer::default(),
            d_statistics: Statistics::new(stats, &d_cumulativeResourceUsed),
            d_cumulativeResourceUsed,
            d_thisCallResourceUsed: Cell::new(0),
            d_listeners: RefCell::default(),
            d_terminator: RefCell::default(),
            d_inCall: Cell::new(false),
            d_terminatorChecks: Cell::new(0),
            d_parent: RefCell::default(),
            d_terminationRequested: Cell::new(false),
        }
    }

    pub fn setEnabled(&self, enabled: bool) {
        self.d_enabled.set(enabled);
    }

    /// Checks whether any limit has been exhausted or termination has been
    /// requested.
    pub fn out(&self) -> bool {
        self.outOfResources() || self.outOfTime() || self.terminationRequested()
    }

    /// Spends a resource. Calls the listener to interrupt the solver if there
    /// are no remaining resources.
    ///
    /// eikon: cvc5's `spendResource(amount)`, with the amount 1 (above).
    fn spendResource_amount(&self) -> bool {
        self.d_statistics.d_spendResourceCalls.inc();
        self.d_cumulativeResourceUsed
            .set(self.d_cumulativeResourceUsed.get() + 1);

        self.d_thisCallResourceUsed
            .set(self.d_thisCallResourceUsed.get() + 1);
        let out = self.out();
        if out {
            // eikon: a copy, as a listener might register another
            let d_listeners = self.d_listeners.borrow().clone();
            for l in d_listeners {
                if let Some(l) = l.upgrade() {
                    l.notify();
                }
            }
        }
        out
    }

    /// Spends a given resource. Calls the listener to interrupt the solver if
    /// there are no remaining resources.
    pub fn spendResource(&self, r: Resource) {
        self.spendResourceAndCheck(r);
    }

    /// Spend a step and return the limit check used to notify listeners.
    pub(crate) fn spendResourceAndCheck(&self, r: Resource) -> bool {
        self.d_statistics.d_resourceSteps.add(r);
        self.spendResource_amount()
    }

    /// Gets the number of resources spent for r so far.
    pub fn getResource(&self, r: Resource) -> u64 {
        self.d_statistics.d_resourceSteps.getValue(r)
    }

    /// Spends a given resource. Calls the listener to interrupt the solver if
    /// there are no remaining resources.
    pub fn spendResource_id(&self, iid: InferenceId) {
        self.d_statistics.d_inferenceIdSteps.add(iid);
        self.spendResource_amount();
    }

    /// Resets perCall limits to mark the start of a new call,
    /// updates budget for current call and starts the timer
    pub fn beginCall(&self) {
        // refresh here if not already done so
        self.refresh();
        // begin call
        self.d_inCall.set(true);
        self.d_perCallTimer
            .set(self.d_options.borrow().base().perCallMillisecondLimit);
        self.d_thisCallResourceUsed.set(0);
    }

    /// Marks the end of a SolverEngine check call, stops the per
    /// call timer.
    pub fn refresh(&self) {
        self.d_perCallTimer.set(0);
        self.d_thisCallResourceUsed.set(0);
        self.d_inCall.set(false);
        self.d_terminatorChecks.set(0);
        self.d_terminationRequested.set(false);
    }

    /// Checks whether any limit is active.
    pub fn limitOn(&self) -> bool {
        let options = self.d_options.borrow();
        let base = options.base();
        base.cumulativeResourceLimit > 0
            || base.perCallMillisecondLimit > 0
            || base.perCallResourceLimit > 0
    }

    /// Checks whether resources have been exhausted.
    pub fn outOfResources(&self) -> bool {
        if !self.d_enabled.get() {
            return false;
        }
        let options = self.d_options.borrow();
        let base = options.base();
        // Check if per-call resources are exhausted
        if base.perCallResourceLimit > 0
            && self.d_thisCallResourceUsed.get() >= base.perCallResourceLimit
        {
            return true;
        }
        // Check if cumulative resources are exhausted
        base.cumulativeResourceLimit > 0
            && self.d_cumulativeResourceUsed.get() >= base.cumulativeResourceLimit
    }

    /// Checks whether time has been exhausted.
    pub fn outOfTime(&self) -> bool {
        self.d_enabled.get()
            && self.d_options.borrow().base().perCallMillisecondLimit != 0
            && self.d_perCallTimer.expired()
    }

    /// Checks whether termination of the current call has been requested, either
    /// by the terminator of this resource manager or by the parent resource
    /// manager. Termination can only be requested during calls, i.e., between
    /// beginCall() and refresh(). The terminator is polled on the first check of
    /// each call, and then on every TERMINATOR_POLL_INTERVAL-th check, until it
    /// requests termination. The request is then remembered until the end of the
    /// current call.
    pub fn terminationRequested(&self) -> bool {
        if !self.d_enabled.get() || !self.d_inCall.get() {
            return false;
        }
        if !self.d_terminationRequested.get() {
            self.d_terminationRequested
                .set(self.pollTerminator() || self.parentRequestsTermination());
        }
        self.d_terminationRequested.get()
    }

    fn pollTerminator(&self) -> bool {
        let Some(d_terminator) = self.d_terminator.borrow().clone() else {
            return false;
        };
        let checks = self.d_terminatorChecks.get();
        self.d_terminatorChecks.set(checks + 1);
        checks.is_multiple_of(Self::TERMINATOR_POLL_INTERVAL) && d_terminator()
    }

    fn parentRequestsTermination(&self) -> bool {
        let d_parent = self.d_parent.borrow().as_ref().and_then(Weak::upgrade);
        d_parent.is_some_and(|d_parent| d_parent.terminationRequested())
    }

    /// Registers a listener that is notified on a resource out, (per-call)
    /// timeout, or termination request.
    pub fn registerListener(&self, listener: Weak<dyn Listener>) {
        self.d_listeners.borrow_mut().push(listener);
    }

    /// Set the terminator, which is polled periodically to determine whether the
    /// current call should be terminated. None disconnects the current
    /// terminator.
    pub fn setTerminator(&self, terminator: Option<Terminator>) {
        *self.d_terminator.borrow_mut() = terminator;
    }

    /// Set the resource manager of the parent solver. Termination requests of
    /// the parent during a call of the parent also apply to calls of this
    /// resource manager (used for subsolvers).
    pub fn setParent(&self, parent: Option<Weak<ResourceManager>>) {
        *self.d_parent.borrow_mut() = parent;
    }
}
