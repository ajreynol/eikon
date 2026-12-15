//! Port of src/theory/arith/nl/stats.{h,cpp}: statistics for non-linear
//! arithmetic.

use crate::util::statistics_registry::StatisticsRegistry;
use crate::util::statistics_stats::IntStat;

/// Statistics for non-linear arithmetic
pub struct NlStats {
    /// Number of calls to NonlinearExtension::modelBasedRefinement. Notice
    /// this may make multiple calls to NonlinearExtension::checkLastCall.
    pub d_mbrRuns: IntStat,
    /// Number of calls to NonlinearExtension::checkLastCall
    pub d_checkRuns: IntStat,
}

impl NlStats {
    pub fn new(sr: &StatisticsRegistry) -> Self {
        Self {
            d_mbrRuns: sr.registerInt("nl::mbrRuns", None),
            d_checkRuns: sr.registerInt("nl::checkRuns", None),
        }
    }
}
