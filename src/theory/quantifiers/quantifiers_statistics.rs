//! Port of src/theory/quantifiers/quantifiers_statistics.{h,cpp}.
//!
//! Quantifiers statistics class.

use crate::util::statistics_registry::StatisticsRegistry;
use crate::util::statistics_stats::{IntStat, TimerStat};

/// Statistics class for quantifiers, which contains all statistics that need
/// to be tracked globally within the quantifiers theory.
pub struct QuantifiersStatistics {
    pub d_time: TimerStat,
    pub d_cbqi_time: TimerStat,
    pub d_ematching_time: TimerStat,
    pub d_num_quant: IntStat,
    pub d_instantiation_rounds: IntStat,
    pub d_instantiation_rounds_lc: IntStat,
    pub d_triggers: IntStat,
    pub d_simple_triggers: IntStat,
    pub d_multi_triggers: IntStat,
    pub d_red_alpha_equiv: IntStat,
}

impl QuantifiersStatistics {
    pub fn new(sr: &StatisticsRegistry) -> Self {
        Self {
            d_time: sr.registerTimer("theory::QuantifiersEngine::time", None),
            d_cbqi_time: sr
                .registerTimer("theory::QuantifiersEngine::time_conflict_based_inst", None),
            d_ematching_time: sr.registerTimer("theory::QuantifiersEngine::time_ematching", None),
            d_num_quant: sr.registerInt("QuantifiersEngine::Num_Quantifiers", None),
            d_instantiation_rounds: sr
                .registerInt("QuantifiersEngine::Rounds_Instantiation_Full", None),
            d_instantiation_rounds_lc: sr
                .registerInt("QuantifiersEngine::Rounds_Instantiation_Last_Call", None),
            d_triggers: sr.registerInt("QuantifiersEngine::Triggers", None),
            d_simple_triggers: sr.registerInt("QuantifiersEngine::Triggers_Simple", None),
            d_multi_triggers: sr.registerInt("QuantifiersEngine::Triggers_Multi", None),
            d_red_alpha_equiv: sr
                .registerInt("QuantifiersEngine::Reductions_Alpha_Equivalence", None),
        }
    }
}
