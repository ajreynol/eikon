//! Port of src/decision/justify_stats.{h,cpp}. Dynamic-order status counters
//! are omitted along with the expert activity-ordering option.

use crate::util::statistics_registry::StatisticsRegistry;
use crate::util::statistics_stats::{IntStat, TimerStat};

pub(super) struct JustifyStatistics {
    pub d_numFalseAssertion: IntStat,
    pub d_maxStackSize: IntStat,
    pub d_maxAssertionsSize: IntStat,
    pub d_maxSkolemDefsSize: IntStat,
    pub d_time: TimerStat,
}

impl JustifyStatistics {
    pub fn new(sr: &StatisticsRegistry) -> Self {
        Self {
            d_numFalseAssertion: sr.registerInt("JustifyStrategy::FalseAssertion", None),
            d_maxStackSize: sr.registerInt("JustifyStrategy::MaxStackSize", None),
            d_maxAssertionsSize: sr.registerInt("JustifyStrategy::MaxAssertionsSize", None),
            d_maxSkolemDefsSize: sr.registerInt("JustifyStrategy::MaxSkolemDefsSize", None),
            d_time: sr.registerTimer("JustifyStrategy::getNextTime", None),
        }
    }
}
