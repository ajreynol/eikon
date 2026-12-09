//! Port of src/api/cpp/cvc5_types.cpp.
//!
//! Common cvc5 types. These types are used internally as well as externally
//! and the language bindings are generated automatically.
//!
//! eikon: `operator<<` is `Display`, and `std::to_string(x)` is
//! `x.to_string()`, which Rust derives from it. The `default` branches, which
//! no value of an enumeration reaches, are left out, as is `RoundingMode`'s
//! `operator<<` (include/cvc5/cvc5_types.rs).

use std::fmt;

use crate::include::cvc5::cvc5_types::UnknownExplanation;
use crate::include::cvc5::cvc5_types::modes::{
    BlockModelsMode, FindSynthTarget, InputLanguage, LearnedLitType, OptionCategory,
    ProofComponent, ProofFormat,
};

impl fmt::Display for UnknownExplanation {
    /// `std::ostream& operator<<(std::ostream& out, UnknownExplanation e)`
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            UnknownExplanation::REQUIRES_FULL_CHECK => out.write_str("REQUIRES_FULL_CHECK"),
            UnknownExplanation::INCOMPLETE => out.write_str("INCOMPLETE"),
            UnknownExplanation::TIMEOUT => out.write_str("TIMEOUT"),
            UnknownExplanation::RESOURCEOUT => out.write_str("RESOURCEOUT"),
            UnknownExplanation::MEMOUT => out.write_str("MEMOUT"),
            UnknownExplanation::INTERRUPTED => out.write_str("INTERRUPTED"),
            UnknownExplanation::UNSUPPORTED => out.write_str("UNSUPPORTED"),
            UnknownExplanation::OTHER => out.write_str("OTHER"),
            UnknownExplanation::REQUIRES_CHECK_AGAIN => out.write_str("REQUIRES_CHECK_AGAIN"),
            UnknownExplanation::UNKNOWN_REASON => out.write_str("UNKNOWN_REASON"),
        }
    }
}

impl fmt::Display for BlockModelsMode {
    /// `std::ostream& operator<<(std::ostream& out, BlockModelsMode mode)`
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BlockModelsMode::LITERALS => out.write_str("literals"),
            BlockModelsMode::VALUES => out.write_str("values"),
        }
    }
}

impl fmt::Display for LearnedLitType {
    /// `std::ostream& operator<<(std::ostream& out, LearnedLitType ltype)`
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LearnedLitType::PREPROCESS_SOLVED => out.write_str("preprocess_solved"),
            LearnedLitType::PREPROCESS => out.write_str("preprocess"),
            LearnedLitType::INPUT => out.write_str("input"),
            LearnedLitType::SOLVABLE => out.write_str("solvable"),
            LearnedLitType::CONSTANT_PROP => out.write_str("constant_prop"),
            LearnedLitType::INTERNAL => out.write_str("internal"),
            LearnedLitType::UNKNOWN => out.write_str("unknown"),
        }
    }
}

impl fmt::Display for ProofComponent {
    /// `std::ostream& operator<<(std::ostream& out, ProofComponent pc)`
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ProofComponent::RAW_PREPROCESS => out.write_str("raw_preprocess"),
            ProofComponent::PREPROCESS => out.write_str("preprocess"),
            ProofComponent::SAT => out.write_str("sat"),
            ProofComponent::THEORY_LEMMAS => out.write_str("theory_lemmas"),
            ProofComponent::FULL => out.write_str("full"),
        }
    }
}

impl fmt::Display for ProofFormat {
    /// `std::ostream& operator<<(std::ostream& out, ProofFormat format)`
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ProofFormat::NONE => out.write_str("none"),
            ProofFormat::DOT => out.write_str("dot"),
            ProofFormat::ALETHE => out.write_str("alethe"),
            ProofFormat::CPC => out.write_str("cpc"),
            ProofFormat::DEFAULT => out.write_str("default"),
        }
    }
}

impl fmt::Display for FindSynthTarget {
    /// `std::ostream& operator<<(std::ostream& out, FindSynthTarget target)`
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FindSynthTarget::ENUM => out.write_str("enum"),
            FindSynthTarget::REWRITE => out.write_str("rewrite"),
            FindSynthTarget::REWRITE_UNSOUND => out.write_str("rewrite_unsound"),
            FindSynthTarget::REWRITE_INPUT => out.write_str("rewrite_input"),
            FindSynthTarget::QUERY => out.write_str("query"),
        }
    }
}

impl fmt::Display for OptionCategory {
    /// `std::ostream& operator<<(std::ostream& out, OptionCategory cat)`
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            OptionCategory::REGULAR => out.write_str("regular"),
            OptionCategory::EXPERT => out.write_str("expert"),
            OptionCategory::COMMON => out.write_str("common"),
            OptionCategory::UNDOCUMENTED => out.write_str("undocumented"),
        }
    }
}

impl fmt::Display for InputLanguage {
    /// `std::ostream& operator<<(std::ostream& out, InputLanguage lang)`
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            InputLanguage::SMT_LIB_2_6 => out.write_str("smt_lib_2_6"),
            InputLanguage::SYGUS_2_1 => out.write_str("sygus_2_1"),
            InputLanguage::UNKNOWN => out.write_str("unknown"),
        }
    }
}
