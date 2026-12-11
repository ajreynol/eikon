//! Port of src/util/statistics_public.{h,cpp}.
//!
//! Registration and documentation for all public statistics.
//!
//! Not yet ported: "cvc5::TERM", a histogram of the API's `cvc5::Kind`, which
//! waits for the API.

use crate::expr::kind::TypeConstant;
use crate::theory::inference_id::InferenceId;
use crate::theory::theory_id::{THEORY_FIRST, THEORY_LAST, TheoryId, getStatsPrefix};
use crate::util::statistics_registry::StatisticsRegistry;

/// Preregisters all public statistics.
pub fn registerPublicStatistics(reg: &StatisticsRegistry) {
    let public = Some(false);
    reg.registerHistogram::<TypeConstant>("cvc5::CONSTANT", public);
    reg.registerHistogram::<TypeConstant>("cvc5::VARIABLE", public);

    reg.registerValue::<String>("driver::filename", None, public);
    reg.registerTimer("global::totalTime", public);

    for id in THEORY_FIRST.0..THEORY_LAST.0 {
        let prefix = getStatsPrefix(TheoryId(id));
        for name in ["inferencesConflict", "inferencesFact", "inferencesLemma"] {
            reg.registerHistogram::<InferenceId>(&format!("{prefix}{name}"), public);
        }
    }
}
