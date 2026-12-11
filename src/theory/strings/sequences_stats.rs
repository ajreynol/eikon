//! Port of src/theory/strings/sequences_stats.{h,cpp}.
//!
//! Statistics for the theory of strings.

use super::rewrites::Rewrite;
use crate::expr::kind::Kind;
use crate::util::statistics_registry::StatisticsRegistry;
use crate::util::statistics_stats::{HistogramStat, IntStat};

/// Statistics for the theory of strings.
///
/// This is roughly broken up into the following parts:
/// (1) Inferences,
/// (2) Conflicts,
/// (3) Lemmas.
///
/// "Inferences" (1) are steps invoked during solving, which either trigger:
/// (a) An internal update to the state of the solver (e.g. adding an inferred
/// equality to the equality engine),
/// (b) A call to OutputChannel::conflict,
/// (c) A call to OutputChannel::lemma.
/// For details, see InferenceManager. We track stats on each kind of
/// inference that have been indicated by the solvers in TheoryStrings.
/// Some kinds of inferences are further distinguished by the Kind of the node
/// they operate on (see d_cdSimplifications, d_reductions, d_regexpUnfoldings).
///
/// "Conflicts" (2) arise from various kinds of reasoning, listed below,
/// where inferences are one of the possible methods for deriving conflicts.
pub struct SequencesStatistics {
    /// Number of calls to run a check where strategy is present
    pub d_checkRuns: IntStat,
    /// Number of calls to run the strategy
    pub d_strategyRuns: IntStat,
    //--------------- inferences
    /// Counts the number of applications of each type of context-dependent
    /// simplification. The sum of this map is equal to the number of EXTF or
    /// EXTF_N inferences.
    pub d_cdSimplifications: HistogramStat<Kind>,
    /// Counts the number of applications of each type of reduction. The sum of
    /// this map is equal to the number of REDUCTION inferences (when
    /// options::stringLazyPreproc is true).
    pub d_reductions: HistogramStat<Kind>,
    /// Counts the number of applications of each type of regular expression
    /// positive (resp. negative) unfoldings. The sum of this map is equal to the
    /// number of RE_UNFOLD_POS (resp. RE_UNFOLD_NEG) inferences.
    pub d_regexpUnfoldingsPos: HistogramStat<Kind>,
    pub d_regexpUnfoldingsNeg: HistogramStat<Kind>,
    //--------------- end of inferences
    /// Counts the number of applications of each type of rewrite rule
    pub d_rewrites: HistogramStat<Rewrite>,
    //--------------- conflicts, partition of calls to OutputChannel::conflict
    /// Number of equality engine conflicts
    pub d_conflictsEqEngine: IntStat,
    /// Number of eager conflicts
    pub d_conflictsEager: IntStat,
    /// Number of inference conflicts
    pub d_conflictsInfer: IntStat,
    //--------------- end of conflicts
}

impl SequencesStatistics {
    pub fn new(sr: &StatisticsRegistry) -> Self {
        SequencesStatistics {
            d_checkRuns: sr.registerInt("theory::strings::checkRuns", None),
            d_strategyRuns: sr.registerInt("theory::strings::strategyRuns", None),
            d_cdSimplifications: sr.registerHistogram("theory::strings::cdSimplifications", None),
            d_reductions: sr.registerHistogram("theory::strings::reductions", None),
            d_regexpUnfoldingsPos: sr
                .registerHistogram("theory::strings::regexpUnfoldingsPos", None),
            d_regexpUnfoldingsNeg: sr
                .registerHistogram("theory::strings::regexpUnfoldingsNeg", None),
            d_rewrites: sr.registerHistogram("theory::strings::rewrites", None),
            d_conflictsEqEngine: sr.registerInt("theory::strings::conflictsEqEngine", None),
            d_conflictsEager: sr.registerInt("theory::strings::conflictsEager", None),
            d_conflictsInfer: sr.registerInt("theory::strings::conflictsInfer", None),
        }
    }
}
