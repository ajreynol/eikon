//! Port of src/smt/solver_engine_stats.{h,cpp}.
//!
//! Statistics for SMT engine.
//!
//! eikon: `d_numAssertionsPre` and `d_numAssertionsPost`, which only the
//! early ITE removal that safe mode never runs increments, are kept, as
//! `--stats` prints them.

use crate::util::statistics_registry::StatisticsRegistry;
use crate::util::statistics_stats::{IntStat, TimerStat};

pub struct SolverEngineStatistics {
    /// time spent in definition-expansion
    pub d_definitionExpansionTime: TimerStat,
    /// number of constant propagations found during nonclausal simp
    pub d_numConstantProps: IntStat,
    /// Number of assertions before ite removal
    pub d_numAssertionsPre: IntStat,
    /// Number of assertions after ite removal
    pub d_numAssertionsPost: IntStat,
    /// time spent in checkModel()
    pub d_checkModelTime: TimerStat,
    /// time spent in checkUnsatCore()
    pub d_checkUnsatCoreTime: TimerStat,
    /// time spent in PropEngine::checkSat()
    pub d_solveTime: TimerStat,
    /// time spent in pushing/popping
    pub d_pushPopTime: TimerStat,
    /// time spent in processAssertions()
    pub d_processAssertionsTime: TimerStat,
    /// Has something simplified to false?
    pub d_simplifiedToFalse: IntStat,
}

impl SolverEngineStatistics {
    pub fn new(sr: &StatisticsRegistry, name: Option<&str>) -> Self {
        let name = name.unwrap_or("smt::SolverEngine::");
        Self {
            d_definitionExpansionTime: sr
                .registerTimer(&format!("{name}definitionExpansionTime"), None),
            d_numConstantProps: sr.registerInt(&format!("{name}numConstantProps"), None),
            d_numAssertionsPre: sr.registerInt(&format!("{name}numAssertionsPreITERemoval"), None),
            d_numAssertionsPost: sr
                .registerInt(&format!("{name}numAssertionsPostITERemoval"), None),
            d_checkModelTime: sr.registerTimer(&format!("{name}checkModelTime"), None),
            d_checkUnsatCoreTime: sr.registerTimer(&format!("{name}checkUnsatCoreTime"), None),
            d_solveTime: sr.registerTimer(&format!("{name}solveTime"), None),
            d_pushPopTime: sr.registerTimer(&format!("{name}pushPopTime"), None),
            d_processAssertionsTime: sr
                .registerTimer(&format!("{name}processAssertionsTime"), None),
            d_simplifiedToFalse: sr.registerInt(&format!("{name}simplifiedToFalse"), None),
        }
    }
}
