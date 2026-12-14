//! Port of src/theory/incomplete_id.{h,cpp}.
//!
//! Left out with what sets them (docs/porting.md, "Safe mode decides the
//! scope"): `FP_ABSTRACTION_REFINEMENT` (floating point), `SEP` (separation
//! logic), `SETS_HO_CARD` and `SETS_RELS_CARD` (`set.map` and the other
//! higher-order set operators, and relations), and `STOP_SEARCH`, which only
//! the zero-level learner's deep restart (`--deep-restart`, expert) sets.

use std::fmt;

/// Reasons for answering "unknown" in cvc5.
///
/// Note that this enumeration is used both for marking incomplete in a
/// SAT context, and marking unsound in a user context, both of which may
/// imply that we are "unknown".
#[derive(Copy, Clone, Default, PartialEq, Eq, Hash, Debug)]
pub enum IncompleteId {
    // there is no marked incompleteness
    #[default]
    NONE,
    // the non-linear arithmetic solver was disabled
    ARITH_NL_DISABLED,
    // the non-linear arithmetic solver was incomplete
    ARITH_NL,
    // incomplete due to lack of a complete quantifiers strategy
    QUANTIFIERS,
    // (refutation unsound) we failed to verify the correctness of a candidate
    // solution in SyGuS and blocked it to make progress
    QUANTIFIERS_SYGUS_NO_VERIFY,
    // (refutation unsound) we are generalizing any-constants when blocking
    // with smart enumeration
    QUANTIFIERS_SYGUS_SMART_BLOCK_ANY_CONSTANT,
    // incomplete due to counterexample-guided instantiation not being
    // complete
    QUANTIFIERS_CEGQI,
    // incomplete due to finite model finding not being complete
    QUANTIFIERS_FMF,
    // incomplete due to explicitly recorded instantiations
    QUANTIFIERS_RECORDED_INST,
    // incomplete due to limited number of allowed instantiation rounds
    QUANTIFIERS_MAX_INST_ROUNDS,
    // we solved a negated synthesis conjecture and will terminate as a
    // subsolver with unknown
    QUANTIFIERS_SYGUS_SOLVED,
    // we failed to construct a grammar for a function-to-synthesize
    QUANTIFIERS_SYGUS_NO_WF_GRAMMAR,
    // finite model finding used in combination with set cardinality
    // constraints
    SETS_FMF_BOUND_CARD,
    // we skipped processing a looping word equation
    STRINGS_LOOP_SKIP,
    // we could not simplify a regular expression membership
    STRINGS_REGEXP_NO_SIMPLIFY,
    // incomplete due to sequence of a dynamic finite type (e.g. a type that
    // we know is finite, but its exact cardinality is not fixed. For example,
    // when finite model finding is enabled, uninterpreted sorts have a
    // cardinality that depends on their interpretation in the current model).
    SEQ_FINITE_DYNAMIC_CARDINALITY,
    // HO extensionality axiom was disabled
    UF_HO_EXT_DISABLED,
    // UF+cardinality solver was disabled
    UF_CARD_DISABLED,
    // UF+cardinality solver used in an incomplete mode
    UF_CARD_MODE,
    //------------------- other causes external to theories
    // unprocessed theory conflict
    UNPROCESSED_THEORY_CONFLICT,
    // due to preprocessing
    PREPROCESSING,
    //------------------- unknown
    // the reason for the incompleteness is unknown
    UNKNOWN,
}

/// Converts an incompleteness id to a string.
///
/// @param i The incompleteness identifier
/// @return The name of the incompleteness identifier
pub fn toString(i: IncompleteId) -> &'static str {
    match i {
        IncompleteId::NONE => "NONE",
        IncompleteId::ARITH_NL_DISABLED => "ARITH_NL_DISABLED",
        IncompleteId::ARITH_NL => "ARITH_NL",
        IncompleteId::QUANTIFIERS => "QUANTIFIERS",
        IncompleteId::QUANTIFIERS_SYGUS_NO_VERIFY => "QUANTIFIERS_SYGUS_NO_VERIFY",
        IncompleteId::QUANTIFIERS_SYGUS_SMART_BLOCK_ANY_CONSTANT => {
            "QUANTIFIERS_SYGUS_SMART_BLOCK_ANY_CONSTANT"
        }
        IncompleteId::QUANTIFIERS_CEGQI => "QUANTIFIERS_CEGQI",
        IncompleteId::QUANTIFIERS_FMF => "QUANTIFIERS_FMF",
        IncompleteId::QUANTIFIERS_RECORDED_INST => "QUANTIFIERS_RECORDED_INST",
        IncompleteId::QUANTIFIERS_MAX_INST_ROUNDS => "QUANTIFIERS_MAX_INST_ROUNDS",
        IncompleteId::QUANTIFIERS_SYGUS_SOLVED => "QUANTIFIERS_SYGUS_SOLVED",
        IncompleteId::QUANTIFIERS_SYGUS_NO_WF_GRAMMAR => "QUANTIFIERS_SYGUS_NO_WF_GRAMMAR",
        IncompleteId::SETS_FMF_BOUND_CARD => "SETS_FMF_BOUND_CARD",
        IncompleteId::STRINGS_LOOP_SKIP => "STRINGS_LOOP_SKIP",
        IncompleteId::STRINGS_REGEXP_NO_SIMPLIFY => "STRINGS_REGEXP_NO_SIMPLIFY",
        IncompleteId::SEQ_FINITE_DYNAMIC_CARDINALITY => "SEQ_FINITE_DYNAMIC_CARDINALITY",
        IncompleteId::UF_HO_EXT_DISABLED => "UF_HO_EXT_DISABLED",
        IncompleteId::UF_CARD_DISABLED => "UF_CARD_DISABLED",
        IncompleteId::UF_CARD_MODE => "UF_CARD_MODE",
        IncompleteId::UNPROCESSED_THEORY_CONFLICT => "UNPROCESSED_THEORY_CONFLICT",
        IncompleteId::PREPROCESSING => "PREPROCESSING",
        IncompleteId::UNKNOWN => "UNKNOWN",
    }
}

impl fmt::Display for IncompleteId {
    /// Writes an incompleteness identifier to a stream.
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(toString(*self))
    }
}
