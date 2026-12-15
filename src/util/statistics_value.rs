//! Port of src/util/statistics_value.{h,cpp}.
//!
//! Statistic data classes.
//!
//! The statistic data classes that actually hold the data for the statistics.
//!
//! Conceptually, every statistic consists of a data object and a proxy object.
//! The data objects (statistic values) implement `StatisticBaseValue` and live
//! in the `StatisticsRegistry`. They are solely exported to the proxy objects,
//! which should be the sole way to manipulate the data of a data object. The
//! data objects themselves need to implement printing and conversion to the API
//! type `Stat`.
//!
//! eikon: a data object is shared by the registry and its proxies (`Rc`), where
//! cvc5's proxies point into the registry, and its data is in cells. What a
//! `ReferenceStat` or a `SizeStat` refers to is shared likewise
//! (docs/porting.md, "Statistics"). Not ported: `printSafe`, which writes a
//! value from a signal handler, and util/safe_print.{h,cpp}, which it uses.

use std::any::Any;
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::fmt;
use std::rc::Rc;
use std::time::{Duration, Instant};

use crate::base::ostream::{StreamOut, ostream, stringstream};
use crate::base::std_string;
use crate::stream;

/// `std::variant<int64_t, double, std::string, std::map<std::string,
/// uint64_t>>`
#[derive(Clone, Debug, PartialEq)]
pub enum StatExportData {
    Int(i64),
    Double(f64),
    String(String),
    Histogram(BTreeMap<String, u64>),
}

pub mod detail {
    use super::{StatExportData, ostream, std_string, stream};

    pub fn print(out: &mut dyn ostream, sed: &StatExportData) {
        match sed {
            StatExportData::Int(v) => stream!(out, v),
            StatExportData::Double(v) => stream!(out, std_string::double_out(*v)),
            StatExportData::String(v) => stream!(out, v),
            StatExportData::Histogram(v) => {
                stream!(out, "{ ");
                let mut first = true;
                for (name, count) in v {
                    if !first {
                        stream!(out, ", ");
                    }
                    first = false;
                    stream!(out, name, ": ", count);
                }
                stream!(out, " }");
            }
        }
    }
}

/// What can be exported: the types a `StatisticBackedValue` or a
/// `StatisticReferenceValue` can hold, which convert to `StatExportData`.
pub trait StatValue: Clone + Default + PartialEq + 'static {
    fn toExportData(self) -> StatExportData;
}

macro_rules! stat_value_int {
    ($($t:ty),*) => { $(
        impl StatValue for $t {
            /// `static_cast<int64_t>`
            fn toExportData(self) -> StatExportData {
                StatExportData::Int(self as i64)
            }
        }
    )* };
}
stat_value_int!(i64, u32, u64);

impl StatValue for f64 {
    fn toExportData(self) -> StatExportData {
        StatExportData::Double(self)
    }
}

impl StatValue for String {
    fn toExportData(self) -> StatExportData {
        StatExportData::String(self)
    }
}

/// Base class for all statistic values.
pub trait StatisticBaseValue: Any {
    /// Checks whether the data holds the default value.
    fn isDefault(&self) -> bool;
    /// Converts the internal data to an instance of `StatExportData` that is
    /// suitable for printing and exporting to the API.
    fn getViewer(&self) -> StatExportData;
    /// The member `d_internal`, true unless set.
    fn d_internal(&self) -> &Cell<bool>;
}

/// Writes the data to an output stream
impl fmt::Display for dyn StatisticBaseValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut out = crate::base::ostream::formatter_stream::new(f);
        detail::print(&mut out, &self.getViewer());
        Ok(())
    }
}

/// Holds the data for an running average statistic
pub struct StatisticAverageValue {
    d_internal: Cell<bool>,
    /// Sum of added values
    pub d_sum: Cell<f64>,
    /// Number of added values
    pub d_count: Cell<u64>,
}

impl Default for StatisticAverageValue {
    fn default() -> Self {
        StatisticAverageValue {
            d_internal: Cell::new(true),
            d_sum: Cell::default(),
            d_count: Cell::default(),
        }
    }
}

impl StatisticBaseValue for StatisticAverageValue {
    fn getViewer(&self) -> StatExportData {
        StatExportData::Double(self.get())
    }
    fn isDefault(&self) -> bool {
        self.d_count.get() == 0
    }
    fn d_internal(&self) -> &Cell<bool> {
        &self.d_internal
    }
}

impl StatisticAverageValue {
    pub fn get(&self) -> f64 {
        self.d_sum.get() / self.d_count.get() as f64
    }
}

/// Holds some value of type `T`.
///
/// To convert to the API representation in `getViewer`, `T` can only be one
/// of the types listed in `Stat::d_data` (or be implicitly converted to
/// one of them).
pub struct StatisticBackedValue<T: StatValue> {
    d_internal: Cell<bool>,
    pub d_value: RefCell<T>,
}

impl<T: StatValue> Default for StatisticBackedValue<T> {
    fn default() -> Self {
        StatisticBackedValue {
            d_internal: Cell::new(true),
            d_value: RefCell::default(),
        }
    }
}

impl<T: StatValue> StatisticBaseValue for StatisticBackedValue<T> {
    fn getViewer(&self) -> StatExportData {
        self.d_value.borrow().clone().toExportData()
    }
    fn isDefault(&self) -> bool {
        *self.d_value.borrow() == T::default()
    }
    fn d_internal(&self) -> &Cell<bool> {
        &self.d_internal
    }
}

/// eikon: what a histogram counts: a type that is (convertible to) integral,
/// and streamed to make its name.
pub trait Integral: Copy + StreamOut + 'static {
    /// `static_cast<int64_t>(val)`
    fn toInt64(self) -> i64;
}

/// eikon: makes integral types or enumerations ones that a histogram counts.
#[macro_export]
macro_rules! histogram_integral {
    ($($t:ty),* $(,)?) => { $(
        impl $crate::util::statistics_value::Integral for $t {
            fn toInt64(self) -> i64 {
                self as i64
            }
        }
    )* };
}
histogram_integral!(
    i64,
    u32,
    crate::expr::kind::Kind,
    crate::expr::kind::TypeConstant,
    crate::theory::inference_id::InferenceId,
    crate::theory::strings::rewrites::Rewrite,
    crate::util::resource_manager::Resource,
    crate::ProofRule,
    crate::ProofRewriteRule,
    crate::proof::trust_id::TrustId,
);
impl Integral for crate::theory::theory_id::TheoryId {
    fn toInt64(self) -> i64 {
        i64::from(self.0)
    }
}

/// Holds the data for a histogram. We assume the type to be (convertible to)
/// integral, and we can thus use a vector for fast storage.
/// The core idea is to track the minimum and maximum values `[a,b]` that have
/// been added to the histogram and maintain a vector with `b-a+1` values.
/// The vector is resized on demand to grow as necessary and supports negative
/// values as well.
/// Note that the template type needs to be displayed to convert it to a string
/// in `getViewer`.
pub struct StatisticHistogramValue<T: Integral> {
    d_internal: Cell<bool>,
    /// Actual data. eikon: with each count its value, which cvc5 makes from
    /// the index by a cast; `None` while the count is 0.
    d_hist: RefCell<Vec<(Option<T>, u64)>>,
    /// Offset of the entries. d_hist[i] corresponds to T(d_offset + i)
    d_offset: Cell<i64>,
}

impl<T: Integral> Default for StatisticHistogramValue<T> {
    fn default() -> Self {
        StatisticHistogramValue {
            d_internal: Cell::new(true),
            d_hist: RefCell::default(),
            d_offset: Cell::default(),
        }
    }
}

impl<T: Integral> StatisticBaseValue for StatisticHistogramValue<T> {
    /// Convert the internal representation to a `std::map<std::string,
    /// uint64_t>`
    fn getViewer(&self) -> StatExportData {
        let mut res = BTreeMap::new();
        for (val, count) in self.d_hist.borrow().iter() {
            if let Some(val) = val {
                // `emplace`: the first of two values with one name
                let mut ss = stringstream::new();
                stream!(&mut ss, val);
                res.entry(ss.str()).or_insert(*count);
            }
        }
        StatExportData::Histogram(res)
    }
    fn isDefault(&self) -> bool {
        self.d_hist.borrow().is_empty()
    }
    fn d_internal(&self) -> &Cell<bool> {
        &self.d_internal
    }
}

impl<T: Integral> StatisticHistogramValue<T> {
    /// Add `val` to the histogram. Casts `val` to `int64_t`, then resizes and
    /// moves the vector entries as necessary.
    pub fn add(&self, val: T) {
        let v = val.toInt64();
        let mut d_hist = self.d_hist.borrow_mut();
        if d_hist.is_empty() {
            self.d_offset.set(v);
        }
        let d_offset = self.d_offset.get();
        if v < d_offset {
            d_hist.splice(0..0, (v..d_offset).map(|_| (None, 0)));
            self.d_offset.set(v);
        }
        let i = (v - self.d_offset.get()) as usize;
        if i >= d_hist.len() {
            d_hist.resize(i + 1, (None, 0));
        }
        d_hist[i].0 = Some(val);
        d_hist[i].1 += 1;
    }

    /// Get the value stored for key val
    pub fn getValue(&self, val: T) -> u64 {
        let index = val.toInt64();
        if index < self.d_offset.get() {
            return 0;
        }
        let index = (index - self.d_offset.get()) as usize;
        self.d_hist.borrow().get(index).map_or(0, |entry| entry.1)
    }
}

/// Holds the data for a `ReferenceStat`.
/// When the `ReferenceStat` is destroyed the current value is copied into
/// `d_committed`. Once `d_committed` is set, this value is returned, even if
/// the reference is still valid, until the reference is set again.
pub struct StatisticReferenceValue<T: StatValue> {
    d_internal: Cell<bool>,
    pub d_value: RefCell<Option<Rc<Cell<T>>>>,
    pub d_committed: RefCell<Option<T>>,
}

impl<T: StatValue> Default for StatisticReferenceValue<T> {
    fn default() -> Self {
        StatisticReferenceValue {
            d_internal: Cell::new(true),
            d_value: RefCell::default(),
            d_committed: RefCell::default(),
        }
    }
}

impl<T: StatValue> StatisticBaseValue for StatisticReferenceValue<T> {
    fn getViewer(&self) -> StatExportData {
        self.get().unwrap_or_default().toExportData()
    }
    fn isDefault(&self) -> bool {
        self.get().is_none_or(|value| value == T::default())
    }
    fn d_internal(&self) -> &Cell<bool> {
        &self.d_internal
    }
}

impl<T: StatValue> StatisticReferenceValue<T> {
    pub fn commit(&self) {
        if let Some(d_value) = &*self.d_value.borrow() {
            *self.d_committed.borrow_mut() = Some(read(d_value));
        }
    }
    /// eikon: `None` where cvc5 would read a null pointer.
    pub fn get(&self) -> Option<T> {
        if let Some(d_committed) = &*self.d_committed.borrow() {
            return Some(d_committed.clone());
        }
        self.d_value.borrow().as_deref().map(read)
    }
}

/// eikon: a copy of what a cell holds, which need not be `Copy`.
fn read<T: StatValue>(cell: &Cell<T>) -> T {
    let value = cell.take();
    cell.set(value.clone());
    value
}

/// eikon: a container whose size a `SizeStat` stores.
pub trait SizeStatContainer {
    fn size(&self) -> usize;
}

impl<T> SizeStatContainer for RefCell<Vec<T>> {
    fn size(&self) -> usize {
        self.borrow().len()
    }
}

impl<K, V, S> SizeStatContainer for RefCell<std::collections::HashMap<K, V, S>> {
    fn size(&self) -> usize {
        self.borrow().len()
    }
}

/// Holds the data for a `SizeStat`.
/// When the `SizeStat` is destroyed the current size is copied into
/// `d_committed`. Once `d_committed` is set, this value is returned, even if
/// the reference is still valid, until the reference is set again.
pub struct StatisticSizeValue<T: SizeStatContainer> {
    d_internal: Cell<bool>,
    pub d_value: RefCell<Option<Rc<T>>>,
    pub d_committed: Cell<Option<usize>>,
}

impl<T: SizeStatContainer> Default for StatisticSizeValue<T> {
    fn default() -> Self {
        StatisticSizeValue {
            d_internal: Cell::new(true),
            d_value: RefCell::default(),
            d_committed: Cell::default(),
        }
    }
}

impl<T: SizeStatContainer + 'static> StatisticBaseValue for StatisticSizeValue<T> {
    fn getViewer(&self) -> StatExportData {
        StatExportData::Int(self.get() as i64)
    }
    fn isDefault(&self) -> bool {
        self.get() == 0
    }
    fn d_internal(&self) -> &Cell<bool> {
        &self.d_internal
    }
}

impl<T: SizeStatContainer> StatisticSizeValue<T> {
    pub fn commit(&self) {
        if let Some(d_value) = &*self.d_value.borrow() {
            self.d_committed.set(Some(d_value.size()));
        }
    }
    /// eikon: 0 where cvc5 would read a null pointer.
    pub fn get(&self) -> usize {
        self.d_committed.get().unwrap_or_else(|| {
            let d_value = self.d_value.borrow();
            d_value.as_ref().map_or(0, |d_value| d_value.size())
        })
    }
}

/// Holds the data for a `TimerStat`.
/// Uses a monotonic clock to obtain the current time, store a time point and
/// sum up the total durations.
pub struct StatisticTimerValue {
    d_internal: Cell<bool>,
    /// The cumulative duration of the timer so far.
    /// Does not include a currently running timer, but `get()` takes care of
    /// this.
    pub d_duration: Cell<Duration>,
    /// The start time of a currently running timer. eikon: with `d_running`,
    /// `None` when no timer is running.
    pub d_start: Cell<Option<Instant>>,
}

impl Default for StatisticTimerValue {
    fn default() -> Self {
        StatisticTimerValue {
            d_internal: Cell::new(true),
            d_duration: Cell::default(),
            d_start: Cell::default(),
        }
    }
}

impl StatisticBaseValue for StatisticTimerValue {
    /// Returns the number of milliseconds
    fn getViewer(&self) -> StatExportData {
        StatExportData::String(format!("{}ms", self.get()))
    }
    fn isDefault(&self) -> bool {
        !self.d_running() && self.d_duration.get().is_zero()
    }
    fn d_internal(&self) -> &Cell<bool> {
        &self.d_internal
    }
}

impl StatisticTimerValue {
    /// Whether a timer is running right now.
    pub fn d_running(&self) -> bool {
        self.d_start.get().is_some()
    }

    /// Returns the elapsed time in milliseconds.
    /// Make sure that we include the time of a currently running timer
    pub fn get(&self) -> u64 {
        let mut data = self.d_duration.get();
        if let Some(d_start) = self.d_start.get() {
            data += d_start.elapsed();
        }
        data.as_millis() as u64
    }
}
