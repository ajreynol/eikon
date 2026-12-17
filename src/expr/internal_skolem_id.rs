//! Port of src/expr/internal_skolem_id.{h,cpp}.
//!
//! Internal skolem function identifier, and the flags of skolem creation.
//!
//! eikon: not `HO_TYPE_MATCH_PRED`, since safe mode excludes higher-order
//! logic, nor `MBQI_CHOICE_FUN`, which only the choice grammar of
//! `--mbqi-enum` makes (`--mbqi-enum-choice-grammar`, expert); the identifiers
//! after each are one less than in cvc5. Nor `NORMALIZE_INPUT_VARIABLE`, for
//! normalizing inputs, which nothing in cvc5 makes, and whose pass, normalize,
//! eikon does not have (docs/cvc5-changes.md, "`-o normalize` gets past safe
//! mode").

use std::fmt;
use std::ops::{BitAnd, BitOr};

/// Internal skolem function identifier, used for identifying internal skolems
/// that are not exported as part of the API.
///
/// This is a subclassification of skolems whose SkolemId is INTERNAL. It is
/// used to generate canonical skolems but without exporting to the API. Skolems
/// can be created using mkInternalSkolemFunction below.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum InternalSkolemId {
    NONE,
    /// Sequence model construction, element for base
    SEQ_MODEL_BASE_ELEMENT,
    /// the "none" term, for instantiation evaluation
    IEVAL_NONE,
    /// the "some" term, for instantiation evaluation
    IEVAL_SOME,
    /// sygus "any constant" placeholder
    SYGUS_ANY_CONSTANT,
    /// Quantifiers synth fun embedding, for function-to-synthesize, this the
    /// first order datatype variable for f.
    QUANTIFIERS_SYNTH_FUN_EMBED,
    /// Input variables for MBQI
    MBQI_INPUT,
    /// abstract value for a term t
    ABSTRACT_VALUE,
    /// Input variables for quantifier elimination of closed formulas
    QE_CLOSED_INPUT,
    /// Skolem used for marking a quantified attribute
    QUANTIFIERS_ATTRIBUTE_INTERNAL,
    /// Skolem used for subsolver in get-value
    GET_VALUE_PURIFY,
}

impl InternalSkolemId {
    /// eikon: `static_cast<InternalSkolemId>(i)`, the identifier whose value
    /// is `i`.
    pub fn new(i: u32) -> InternalSkolemId {
        static ids: &[InternalSkolemId] = &[
            InternalSkolemId::NONE,
            InternalSkolemId::SEQ_MODEL_BASE_ELEMENT,
            InternalSkolemId::IEVAL_NONE,
            InternalSkolemId::IEVAL_SOME,
            InternalSkolemId::SYGUS_ANY_CONSTANT,
            InternalSkolemId::QUANTIFIERS_SYNTH_FUN_EMBED,
            InternalSkolemId::MBQI_INPUT,
            InternalSkolemId::ABSTRACT_VALUE,
            InternalSkolemId::QE_CLOSED_INPUT,
            InternalSkolemId::QUANTIFIERS_ATTRIBUTE_INTERNAL,
            InternalSkolemId::GET_VALUE_PURIFY,
        ];
        ids[i as usize]
    }

    /// Converts an internal skolem function name to a string.
    pub fn toString(self) -> &'static str {
        match self {
            InternalSkolemId::SEQ_MODEL_BASE_ELEMENT => "SEQ_MODEL_BASE_ELEMENT",
            InternalSkolemId::IEVAL_NONE => "IEVAL_NONE",
            InternalSkolemId::IEVAL_SOME => "IEVAL_SOME",
            InternalSkolemId::SYGUS_ANY_CONSTANT => "SYGUS_ANY_CONSTANT",
            InternalSkolemId::QUANTIFIERS_SYNTH_FUN_EMBED => "QUANTIFIERS_SYNTH_FUN_EMBED",
            InternalSkolemId::MBQI_INPUT => "MBQI_INPUT",
            InternalSkolemId::ABSTRACT_VALUE => "ABSTRACT_VALUE",
            InternalSkolemId::QE_CLOSED_INPUT => "QE_CLOSED_INPUT",
            InternalSkolemId::QUANTIFIERS_ATTRIBUTE_INTERNAL => "QUANTIFIERS_ATTRIBUTE_INTERNAL",
            InternalSkolemId::GET_VALUE_PURIFY => "GET_VALUE_PURIFY",
            _ => "?",
        }
    }
}

impl fmt::Display for InternalSkolemId {
    /// Writes an internal skolem function name to a stream.
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out, "{}", self.toString())
    }
}

/// Optional flags used to control behavior of skolem creation.
/// They should be composed with bitwise operators.
///
/// eikon: a newtype over `uint8_t`, since a C++ `enum class` holds any value
/// of its underlying type, which `|` makes (docs/porting.md).
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct SkolemFlags(pub u8);

impl SkolemFlags {
    /// default behavior
    pub const SKOLEM_DEFAULT: SkolemFlags = SkolemFlags(0);
    /// do not make the name unique by adding the id
    pub const SKOLEM_EXACT_NAME: SkolemFlags = SkolemFlags(1);
}

impl BitOr for SkolemFlags {
    type Output = SkolemFlags;

    /// Performs a bitwise OR operation between two SkolemFlags values.
    fn bitor(self, rhs: SkolemFlags) -> SkolemFlags {
        SkolemFlags(self.0 | rhs.0)
    }
}

impl BitAnd for SkolemFlags {
    type Output = SkolemFlags;

    /// Performs a bitwise AND operation between two SkolemFlags values.
    fn bitand(self, rhs: SkolemFlags) -> SkolemFlags {
        SkolemFlags(self.0 & rhs.0)
    }
}
