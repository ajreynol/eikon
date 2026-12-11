//! Port of src/util/statistics_stats.{h,cpp}.
//!
//! Statistic proxy objects
//!
//! Conceptually, every statistic consists of a data object and a proxy
//! object. The proxy objects are issued by the `StatisticsRegistry` and
//! maintained by the user. They only hold a pointer to a matching data
//! object. The purpose of proxy objects is to implement methods to easily
//! change the statistic data, but shield the regular user from the internals.
//!
//! eikon: an assigning operator is a method, as Rust has no `operator=` to
//! overload and the proxies are changed through a shared reference: `set` for
//! `=`, `inc` for `++`, `add` for `+=`, and `add` for the `<<` of an average or
//! a histogram. eikon is always a statistics build
//! (`Configuration::isStatisticsBuild`), so the tests for one are left out.

use std::cell::{Cell, RefCell};
use std::rc::Rc;
use std::time::Instant;

use crate::Assert;
use crate::util::statistics_value::{
    Integral, SizeStatContainer, StatValue, StatisticAverageValue, StatisticBackedValue,
    StatisticBaseValue, StatisticHistogramValue, StatisticReferenceValue, StatisticSizeValue,
    StatisticTimerValue,
};

/// eikon: a proxy object, which the `StatisticsRegistry` makes for a data
/// object of type `stat_type`.
pub trait Stat {
    /// Value stored for this statistic
    type stat_type: StatisticBaseValue + Default;
    /// Construct from a pointer to the internal data
    fn new(data: Rc<Self::stat_type>) -> Self;
}

/// Collects the average of a series of double values.
/// New values are added by
///   stat.add(1.0);
#[derive(Clone)]
pub struct AverageStat {
    /// The actual data that lives in the registry
    d_data: Rc<StatisticAverageValue>,
}

impl Stat for AverageStat {
    type stat_type = StatisticAverageValue;
    fn new(data: Rc<StatisticAverageValue>) -> Self {
        AverageStat { d_data: data }
    }
}

impl AverageStat {
    /// Add the value `v` to the running average: `operator<<`
    pub fn add(&self, v: f64) -> &Self {
        self.d_data.d_sum.set(self.d_data.d_sum.get() + v);
        self.d_data.d_count.set(self.d_data.d_count.get() + 1);
        self
    }
}

/// Collects a histogram over some type.
/// The type needs to be (convertible to) integral and support streaming.
/// New values are added by
///    stat.add(Kind::ADD).add(Kind::AND);
#[derive(Clone)]
pub struct HistogramStat<T: Integral> {
    /// The actual data that lives in the registry
    d_data: Rc<StatisticHistogramValue<T>>,
}

impl<T: Integral> Stat for HistogramStat<T> {
    type stat_type = StatisticHistogramValue<T>;
    fn new(data: Rc<StatisticHistogramValue<T>>) -> Self {
        HistogramStat { d_data: data }
    }
}

impl<T: Integral> HistogramStat<T> {
    /// Add the value `val` to the histogram: `operator<<`
    pub fn add(&self, val: T) -> &Self {
        self.d_data.add(val);
        self
    }
    /// Get the current value for key `val`
    pub fn getValue(&self, val: T) -> u64 {
        self.d_data.getValue(val)
    }
}

/// Stores the reference to some value that exists outside of this statistic.
/// Despite being called `ReferenceStat`, the reference is held as a pointer
/// and can thus be reset using `set`.
/// Upon destruction of the `ReferenceStat` the current value of the referenced
/// object is copied into the `StatisticsRegistry`.
///
/// To convert to the API representation in `cvc5::Stat`, `T` can only be one
/// of the types accepted by the `cvc5::Stat` constructors (or be implicitly
/// converted to one of them).
///
/// eikon: the referenced value is shared with its owner, who keeps it in an
/// `Rc<Cell<T>>`.
pub struct ReferenceStat<T: StatValue> {
    /// The actual data that lives in the registry
    d_data: Rc<StatisticReferenceValue<T>>,
}

impl<T: StatValue> Stat for ReferenceStat<T> {
    type stat_type = StatisticReferenceValue<T>;
    fn new(data: Rc<StatisticReferenceValue<T>>) -> Self {
        ReferenceStat { d_data: data }
    }
}

impl<T: StatValue> ReferenceStat<T> {
    /// Reset the reference to point to `t`.
    ///
    /// cvc5 keeps what an earlier proxy of the statistic committed, and reports
    /// it instead of `t` from then on. See "Statistics stay at their first value
    /// after reset-assertions" in cvc5-changes.md.
    pub fn set(&self, t: &Rc<Cell<T>>) {
        *self.d_data.d_committed.borrow_mut() = None;
        *self.d_data.d_value.borrow_mut() = Some(Rc::clone(t));
    }
    /// Commit the value currently pointed to and release it.
    pub fn reset(&self) {
        self.d_data.commit();
        *self.d_data.d_value.borrow_mut() = None;
    }
}

impl<T: StatValue> Drop for ReferenceStat<T> {
    /// Copy the current value of the referenced object.
    fn drop(&mut self) {
        self.d_data.commit();
    }
}

/// Stores the size of some container that exists outside of this statistic.
/// Upon destruction of the `SizeStat` the current size of the referenced
/// container is copied into the `StatisticsRegistry`.
///
/// eikon: the container is shared with its owner, as in `ReferenceStat`.
pub struct SizeStat<T: SizeStatContainer + 'static> {
    /// The actual data that lives in the registry
    d_data: Rc<StatisticSizeValue<T>>,
}

impl<T: SizeStatContainer + 'static> Stat for SizeStat<T> {
    type stat_type = StatisticSizeValue<T>;
    fn new(data: Rc<StatisticSizeValue<T>>) -> Self {
        SizeStat { d_data: data }
    }
}

impl<T: SizeStatContainer + 'static> SizeStat<T> {
    /// Reset the reference to point to `t`, and forget what was committed (see
    /// `ReferenceStat::set`).
    pub fn set(&self, t: &Rc<T>) {
        self.d_data.d_committed.set(None);
        *self.d_data.d_value.borrow_mut() = Some(Rc::clone(t));
    }
}

impl<T: SizeStatContainer + 'static> Drop for SizeStat<T> {
    /// Copy the current size of the referenced container.
    fn drop(&mut self) {
        self.d_data.commit();
    }
}

/// Collects cumulative runtimes. The timer can be started and stopped
/// arbitrarily like a stopwatch. The value of the statistic is the
/// accumulated time over all (start,stop) pairs.
/// While the runtimes are stored in nanosecond precision internally,
/// the API exports runtimes as integral numbers in millisecond
/// precision.
///
/// Note that it is recommended to use it in an RAII fashion using the
/// `CodeTimer` class.
#[derive(Clone)]
pub struct TimerStat {
    /// The actual data that lives in the registry
    d_data: Rc<StatisticTimerValue>,
}

impl Stat for TimerStat {
    type stat_type = StatisticTimerValue;
    fn new(data: Rc<StatisticTimerValue>) -> Self {
        TimerStat { d_data: data }
    }
}

impl TimerStat {
    /// Start the timer. Assumes it is not already running.
    pub fn start(&self) {
        Assert!(!self.d_data.d_running(), "timer is already running");
        self.d_data.d_start.set(Some(Instant::now()));
    }
    /// Stop the timer. Assumes it is running.
    pub fn stop(&self) {
        Assert!(self.d_data.d_running(), "timer is not running");
        if let Some(d_start) = self.d_data.d_start.take() {
            let d_duration = &self.d_data.d_duration;
            d_duration.set(d_duration.get() + d_start.elapsed());
        }
    }
    /// Checks whether the timer is running.
    pub fn running(&self) -> bool {
        self.d_data.d_running()
    }
}

/// Utility class to make it easier to call `stop` at the end of a code
/// block. When constructed, it starts the timer. When destructed, it stops
/// the timer.
///
/// Allows for reentrant usage. If `allow_reentrant` is true, we check
/// whether the timer is already running. If so, this particular instance
/// of `CodeTimer` neither starts nor stops the actual timer, but leaves
/// this to the first (or outermost) `CodeTimer`.
#[must_use = "the timer stops when this is dropped"]
pub struct CodeTimer<'a> {
    /// Pointer to the timer this utility works on
    d_timer: Option<&'a TimerStat>,
    /// Whether this timer is reentrant (i.e. does not do anything)
    d_reentrant: bool,
}

impl<'a> CodeTimer<'a> {
    /// Starts the timer.
    ///
    /// @param timer The timer, may be none.
    /// @param allow_reentrant If true we check whether the timer is already
    /// running. If so, this particular instance of `CodeTimer` neither starts
    /// nor stops the actual timer, but leaves this to the first (or outermost)
    /// `CodeTimer`. False by default.
    pub fn new(timer: impl Into<Option<&'a TimerStat>>, allow_reentrant: Option<bool>) -> Self {
        let d_timer = timer.into();
        let mut d_reentrant = false;
        if let Some(d_timer) = d_timer {
            d_reentrant = allow_reentrant.unwrap_or(false) && d_timer.running();
            if !d_reentrant {
                d_timer.start();
            }
        }
        CodeTimer {
            d_timer,
            d_reentrant,
        }
    }
}

impl Drop for CodeTimer<'_> {
    /// Stop the timer
    fn drop(&mut self) {
        if let Some(d_timer) = self.d_timer
            && !self.d_reentrant
        {
            d_timer.stop();
        }
    }
}

/// Stores a simple value that can be set manually using the `set` method.
///
/// To convert to the API representation in `cvc5::Stat`, `T` can only be one
/// of the types accepted by the `cvc5::Stat` constructors (or be implicitly
/// converted to one of them).
#[derive(Clone)]
pub struct ValueStat<T: StatValue> {
    /// The actual data that lives in the registry
    d_data: Rc<StatisticBackedValue<T>>,
}

impl<T: StatValue> Stat for ValueStat<T> {
    type stat_type = StatisticBackedValue<T>;
    fn new(data: Rc<StatisticBackedValue<T>>) -> Self {
        ValueStat { d_data: data }
    }
}

impl<T: StatValue> ValueStat<T> {
    /// Set to `t`; also `operator=`
    pub fn set(&self, t: T) {
        *self.d_value().borrow_mut() = t;
    }
    pub fn get(&self) -> T {
        self.d_value().borrow().clone()
    }
    fn d_value(&self) -> &RefCell<T> {
        &self.d_data.d_value
    }
}

/// Stores an integer value as int64_t.
/// Supports the most useful standard operators (assignment, pre- and
/// post-increment, addition assignment) and some custom ones (maximum
/// assignment, minimum assignment).
///
/// eikon: holds the `ValueStat<int64_t>` that it derives from in cvc5.
#[derive(Clone)]
pub struct IntStat {
    base: ValueStat<i64>,
}

impl Stat for IntStat {
    type stat_type = StatisticBackedValue<i64>;
    fn new(data: Rc<StatisticBackedValue<i64>>) -> Self {
        IntStat {
            base: ValueStat::new(data),
        }
    }
}

impl IntStat {
    /// Set to given value: `operator=`
    pub fn set(&self, val: i64) {
        self.base.set(val);
    }
    pub fn get(&self) -> i64 {
        self.base.get()
    }
    /// Pre- and post-increment for the integer, which in cvc5 both return the
    /// statistic
    pub fn inc(&self) -> &Self {
        self.add(1)
    }
    /// Add `val` to the integer: `operator+=`
    pub fn add(&self, val: i64) -> &Self {
        *self.base.d_value().borrow_mut() += val;
        self
    }
    /// Assign the maximum of the current value and `val`
    pub fn maxAssign(&self, val: i64) {
        self.set(self.get().max(val));
    }
    /// Assign the minimum of the current value and `val`
    pub fn minAssign(&self, val: i64) {
        self.set(self.get().min(val));
    }
}
