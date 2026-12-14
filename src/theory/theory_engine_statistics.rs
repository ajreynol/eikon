//! Port of src/theory/theory_engine_statistics.{h,cpp}.

use crate::util::statistics_registry::StatisticsRegistry;
use crate::util::statistics_stats::{IntStat, TimerStat};

pub struct TheoryEngineStatistics {
    /// Time spent in theory combination
    pub d_combineTheoriesTime: TimerStat,
    /// Number of standard effort checks
    pub d_stdEffortChecks: IntStat,
    /// Number of full effort checks
    pub d_fullEffortChecks: IntStat,
    /// Number of calls to combineTheories
    pub d_combineTheoriesCalls: IntStat,
    /// Number of last call effort checks
    pub d_lcEffortChecks: IntStat,
}

impl TheoryEngineStatistics {
    pub fn new(sr: &StatisticsRegistry) -> Self {
        Self {
            d_combineTheoriesTime: sr.registerTimer("TheoryEngine::combineTheoriesTime", None),
            d_stdEffortChecks: sr.registerInt("TheoryEngine::Checks_Standard", None),
            d_fullEffortChecks: sr.registerInt("TheoryEngine::Checks_Full", None),
            d_combineTheoriesCalls: sr.registerInt("TheoryEngine::combineTheoriesCalls", None),
            d_lcEffortChecks: sr.registerInt("TheoryEngine::Checks_Last_Call", None),
        }
    }
}
