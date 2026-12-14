//! Port of src/rewriter/rewrite_proof_status.{h,cpp}.
//!
//! Rewrite proof status.

use std::fmt;

/// Identifiers for the status of a DSL proof reconstruction goal.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum RewriteProofStatus {
    FAIL = 0,
    // The following rules can be generated temporarily during reconstruction.
    // We convert them into ProofRule during proof finalization.
    REFL,
    EVAL,
    TRANS,
    CONG,
    CONG_EVAL,
    TRUE_ELIM,
    TRUE_INTRO,
    ARITH_POLY_NORM,
    ACI_NORM,
    ABSORB,
    FLATTEN,
    // we have a DSL proof rule that proves this goal.
    DSL,
    // obtained by >1 applications of a DSL fixed point rule
    DSL_FIXED_POINT,
    // we have a THEORY_REWRITE that proves this goal.
    THEORY_REWRITE,
}

/// Converts a rewrite proof status to a string.
/// @param s The rewrite proof status
/// @return The name of the rewrite proof status
pub fn toString(s: RewriteProofStatus) -> &'static str {
    match s {
        RewriteProofStatus::FAIL => "FAIL",
        RewriteProofStatus::REFL => "REFL",
        RewriteProofStatus::EVAL => "EVAL",
        RewriteProofStatus::TRANS => "TRANS",
        RewriteProofStatus::CONG => "CONG",
        RewriteProofStatus::CONG_EVAL => "CONG_EVAL",
        RewriteProofStatus::TRUE_ELIM => "TRUE_ELIM",
        RewriteProofStatus::TRUE_INTRO => "TRUE_INTRO",
        RewriteProofStatus::ARITH_POLY_NORM => "ARITH_POLY_NORM",
        RewriteProofStatus::ACI_NORM => "ACI_NORM",
        RewriteProofStatus::ABSORB => "ABSORB",
        RewriteProofStatus::FLATTEN => "FLATTEN",
        RewriteProofStatus::DSL => "DSL",
        RewriteProofStatus::DSL_FIXED_POINT => "DSL_FIXED_POINT",
        RewriteProofStatus::THEORY_REWRITE => "THEORY_REWRITE",
    }
}

/// Writes a rewrite proof status to a stream.
impl fmt::Display for RewriteProofStatus {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(toString(*self))
    }
}
