//! Port of src/util/statistics_registry.{h,cpp}.
//!
//! Central statistics registry.
//!
//! The StatisticsRegistry that issues statistic proxy objects.
//!
//! On the design of the statistics:
//!
//! A statistic's data object holds its value (statistics_value), and its proxy
//! object, which the registry issues, changes it (statistics_stats).
//!
//! The statistic classes try to implement a consistent interface:
//! - if we store some generic data, we implement set()
//! - if we (conceptually) store a set of values, we implement add(), which is
//!   `operator<<` in cvc5
//! - if there are standard operations for the stored data, we implement these
//!   (like inc() or add() for `operator++` and `operator+=`)
//!
//! eikon is always a statistics build, so the tests for one are left out. Not
//! ported: `printSafe` (see statistics_value.rs).

use std::any::Any;
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::fmt;
use std::rc::Rc;

use crate::base::ostream::{endl, formatter_stream, ostream};
use crate::util::statistics_public::registerPublicStatistics;
use crate::util::statistics_stats::{
    AverageStat, HistogramStat, IntStat, ReferenceStat, SizeStat, Stat, TimerStat, ValueStat,
};
use crate::util::statistics_value::{
    Integral, SizeStatContainer, StatExportData, StatValue, StatisticBaseValue, detail,
};
use crate::{Unreachable, stream};

pub type Snapshot = BTreeMap<String, StatExportData>;

/// The central registry for statistics.
/// Internally stores statistic data objects and issues corresponding proxy
/// objects to modules that want to expose statistics.
/// Provides registration methods (e.g. `registerAverage` or
/// `registerHistogram<T>`) that return the proxy object.
/// The different statistics are explained in more detail in statistics_stats.rs
///
/// Every statistic is identified by a name. If a statistic with the given
/// name is already registered, the registry issues another proxy object
/// for that name using the same data it already holds for this name.
/// While this makes perfect sense for most statistic types, it may lead to
/// unexpected (though not undefined) behaviour for others. For a reference
/// statistic, for example, the internal data will simply point to the object
/// registered last.
/// Note that the type of the re-registered statistic must always match
/// the type of the previously registered statistic with the same name.
///
/// We generally distinguish between public and internal statistics.
/// By default, `--stats` only shows public statistics. Internal
/// ones are printed as well if `--stats-internal` is set.
/// All registration methods have a trailing argument `internal`, defaulting to
/// true.
pub struct StatisticsRegistry {
    /// Holds (and owns) all statistic values, indexed by the name they were
    /// registered for.
    d_stats: RefCell<BTreeMap<String, Rc<dyn StatisticBaseValue>>>,

    d_lastSnapshot: RefCell<Option<Snapshot>>,

    /// True to also enable internal statistics.
    d_internal: Cell<bool>,
    /// True to enable all statistics, even those that have default values.
    d_all: Cell<bool>,
}

impl StatisticsRegistry {
    /// Constructor.
    /// If `registerPublic` is true, all statistics that are public are
    /// pre-registered as such. This argument mostly exists so that unit tests
    /// can disable this pre-registration.
    /// @param internal       True to also print internal statistics, false by
    ///                       default.
    /// @param all            True to also print statistics that are unchanged
    ///                       (hold the default value), false by default.
    /// @param registerPublic True to also register public statistics, true by
    ///                       default.
    pub fn new(internal: Option<bool>, all: Option<bool>, registerPublic: Option<bool>) -> Self {
        let this = StatisticsRegistry {
            d_stats: RefCell::default(),
            d_lastSnapshot: RefCell::default(),
            d_internal: Cell::new(internal.unwrap_or(false)),
            d_all: Cell::new(all.unwrap_or(false)),
        };
        if registerPublic.unwrap_or(true) {
            registerPublicStatistics(&this);
        }
        this
    }

    /// Register a new running average statistic for `name`
    pub fn registerAverage(&self, name: &str, internal: Option<bool>) -> AverageStat {
        self.registerStat(name, internal)
    }

    /// Register a new histogram statistic for `name`
    pub fn registerHistogram<T: Integral>(
        &self,
        name: &str,
        internal: Option<bool>,
    ) -> HistogramStat<T> {
        self.registerStat(name, internal)
    }

    /// Register a new integer statistic for `name`
    pub fn registerInt(&self, name: &str, internal: Option<bool>) -> IntStat {
        self.registerStat(name, internal)
    }

    /// Register a new reference statistic for `name`, and initialize it to
    /// refer to `t`, if one is given.
    pub fn registerReference<T: StatValue>(
        &self,
        name: &str,
        t: Option<&Rc<Cell<T>>>,
        internal: Option<bool>,
    ) -> ReferenceStat<T> {
        let res: ReferenceStat<T> = self.registerStat(name, internal);
        if let Some(t) = t {
            res.set(t);
        }
        res
    }

    /// Register a new container size statistic for `name` and initialize it
    /// to refer to `t`.
    pub fn registerSize<T: SizeStatContainer + 'static>(
        &self,
        name: &str,
        t: &Rc<T>,
        internal: Option<bool>,
    ) -> SizeStat<T> {
        let res: SizeStat<T> = self.registerStat(name, internal);
        res.set(t);
        res
    }

    /// Register a new timer statistic for `name`
    pub fn registerTimer(&self, name: &str, internal: Option<bool>) -> TimerStat {
        self.registerStat(name, internal)
    }

    /// Register a new value statistic for `name`, and set it to `init`, if one
    /// is given.
    pub fn registerValue<T: StatValue>(
        &self,
        name: &str,
        init: Option<T>,
        internal: Option<bool>,
    ) -> ValueStat<T> {
        let res: ValueStat<T> = self.registerStat(name, internal);
        if let Some(init) = init {
            res.set(init);
        }
        res
    }

    /// `begin()` and `end()`: calls `f` on each name and statistic, in order.
    pub fn for_each(&self, mut f: impl FnMut(&str, &dyn StatisticBaseValue)) {
        for (name, s) in &*self.d_stats.borrow() {
            f(name, &**s);
        }
    }

    /// Obtain the current state of all statistics.
    pub fn storeSnapshot(&self) {
        let mut snapshot = Snapshot::new();
        self.for_each(|name, s| {
            if !self.d_internal.get() && s.d_internal().get() || !self.d_all.get() && s.isDefault()
            {
                return;
            }
            snapshot.insert(name.to_string(), s.getViewer());
        });
        *self.d_lastSnapshot.borrow_mut() = Some(snapshot);
    }

    /// Obtain a single statistic by name. Returns none if no statistic has
    /// been registered for this name.
    pub fn get(&self, name: &str) -> Option<Rc<dyn StatisticBaseValue>> {
        self.d_stats.borrow().get(name).map(Rc::clone)
    }

    /// Print all statistics to the given output stream.
    pub fn print(&self, os: &mut dyn ostream) {
        self.for_each(|name, s| {
            if !self.d_internal.get() && s.d_internal().get() || !self.d_all.get() && s.isDefault()
            {
                return;
            }
            stream!(os, name, " = ", s, endl);
        });
    }

    /// Print all statistics as a diff to the last stored snapshot.
    pub fn printDiff(&self, os: &mut dyn ostream) {
        let d_lastSnapshot = self.d_lastSnapshot.borrow();
        let Some(d_lastSnapshot) = &*d_lastSnapshot else {
            // we have no snapshot, print as usual
            self.print(os);
            return;
        };
        self.for_each(|name, s| {
            if !self.d_internal.get() && s.d_internal().get() {
                return;
            }
            match d_lastSnapshot.get(name) {
                None => {
                    // not present in the snapshot
                    if self.d_all.get() || !s.isDefault() {
                        stream!(os, name, " = ", s, " (was <default>)", endl);
                    }
                }
                Some(old) => {
                    if *old != s.getViewer() {
                        // present in the snapshot (now perhaps defaulted),
                        // print old value
                        stream!(os, name, " = ", s, " (was ");
                        detail::print(os, old);
                        stream!(os, ")", endl);
                    }
                }
            }
        });
    }

    /// Set d_all to val.
    pub fn setStatsAll(&self, val: bool) {
        self.d_all.set(val);
    }

    /// Set d_internal to val.
    pub fn setStatsInternal(&self, val: bool) {
        self.d_internal.set(val);
    }

    /// Helper method to register a new statistic.
    /// If the name was already used, a new proxy object is created.
    /// We check whether the type matches the type of the originally registered
    /// statistic.
    ///
    /// eikon: cvc5 checks it only with assertions, and casts in any case.
    fn registerStat<S: Stat>(&self, name: &str, internal: Option<bool>) -> S {
        let internal = internal.unwrap_or(true);
        let mut d_stats = self.d_stats.borrow_mut();
        let ptr = d_stats.entry(name.to_string()).or_insert_with(|| {
            let data = Rc::new(S::stat_type::default());
            data.d_internal().set(internal);
            data
        });
        ptr.d_internal().set(ptr.d_internal().get() && internal);
        let ptr: Rc<dyn Any> = Rc::clone(ptr) as Rc<dyn Any>;
        match ptr.downcast() {
            Ok(data) => S::new(data),
            Err(_) => {
                Unreachable!("Statistic value {name} was registered again with a different type.")
            }
        }
    }
}

/// Calls `sr.print(os)`.
impl fmt::Display for StatisticsRegistry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.print(&mut formatter_stream::new(f));
        Ok(())
    }
}
