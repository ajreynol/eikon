//! Port of src/util/synth_result.{h,cpp}.
//!
//! A synthesis result.
//!
//! eikon: the nested `SynthResult::Status` is `SynthResultStatus`, beside
//! it, as `Result::Status` is `Status` beside `Result` (docs/porting.md).
//! cvc5's `default: Unhandled() << s;`, which no status reaches, is left
//! out.

use std::fmt;

use crate::include::cvc5::cvc5_types::UnknownExplanation;

/// `enum SynthResult::Status`
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum SynthResultStatus {
    /// the status has not been set
    NONE,
    /// the synthesis query was successful, i.e. there is a solution
    SOLUTION,
    /// the synthesis query resulted in failure, i.e. there is no solution
    NO_SOLUTION,
    /// the synthesis query is unknown, i.e. it is not known whether there is
    /// a solution.
    UNKNOWN,
}

/// A result for a synthesis query. This can be used for synthesis,
/// abduction, interpolation, and quantifier elimination.
#[derive(Clone, Debug)]
pub struct SynthResult {
    /// The status
    d_status: SynthResultStatus,
    /// The unknown explanation
    d_unknownExplanation: UnknownExplanation,
}

impl Default for SynthResult {
    /// Default constructor
    fn default() -> Self {
        Self {
            d_status: SynthResultStatus::NONE,
            d_unknownExplanation: UnknownExplanation::UNKNOWN_REASON,
        }
    }
}

impl SynthResult {
    /// Constructor when the solution is not successful
    pub fn new(s: SynthResultStatus, unknownExplanation: Option<UnknownExplanation>) -> Self {
        Self {
            d_status: s,
            d_unknownExplanation: unknownExplanation.unwrap_or(UnknownExplanation::UNKNOWN_REASON),
        }
    }

    /// Get the status
    pub fn getStatus(&self) -> SynthResultStatus {
        self.d_status
    }

    /// Get the unknown explanation
    pub fn getUnknownExplanation(&self) -> UnknownExplanation {
        self.d_unknownExplanation
    }

    /// Get the string representation
    pub fn toString(&self) -> String {
        let mut ss = format!("({}", self.d_status);
        if self.d_unknownExplanation != UnknownExplanation::UNKNOWN_REASON {
            ss.push_str(&format!(
                " :unknown-explanation {}",
                self.d_unknownExplanation
            ));
        }
        ss.push(')');
        ss
    }
}

impl PartialEq for SynthResult {
    /// Operator overloading for equality of two synthesis results.
    /// @param r The synthesis result to compare to for equality.
    /// @return True if the synthesis results are equal.
    fn eq(&self, r: &SynthResult) -> bool {
        self.d_status == r.d_status
            && (self.d_status != SynthResultStatus::UNKNOWN
                || self.d_unknownExplanation == r.d_unknownExplanation)
    }
}

impl fmt::Display for SynthResult {
    /// `std::ostream& operator<<(std::ostream& out, const SynthResult& r)`
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(&self.toString())
    }
}

impl fmt::Display for SynthResultStatus {
    /// `std::ostream& operator<<(std::ostream& out, SynthResult::Status s)`
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SynthResultStatus::NONE => out.write_str("NONE"),
            SynthResultStatus::SOLUTION => out.write_str("SOLUTION"),
            SynthResultStatus::NO_SOLUTION => out.write_str("NO_SOLUTION"),
            SynthResultStatus::UNKNOWN => out.write_str("UNKNOWN"),
        }
    }
}
