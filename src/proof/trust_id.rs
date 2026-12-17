//! Port of src/proof/trust_id.{h,cpp}: identifiers used by the ported proof
//! utilities and safe bitblast/string callers. Left out, with their callers,
//! which safe mode never reaches: those of the theories it disables (bags,
//! sep), of the preprocessing passes it never applies (src/smt/process_assertions.rs),
//! of nonlinear coverings, of regular expression elimination, of the expert
//! quantifier strategies (sub-conflict CBQI, nested QE, skolemization by
//! induction), of the int-blaster, and of Alethe proofs.
//! Unknown/out-of-range numerals are rejected, as with kind decoding.

use crate::proof::proof_rule_checker::ProofRuleChecker;
use crate::{Node, NodeManager, Rational};
use std::fmt;

#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TrustId {
    NONE,
    PREPROCESSED_INPUT,
    THEORY_LEMMA,
    /// A step proving false, used as a trust step when the prop engine is not SAT
    /// proof producing (--proof-mode=pp-only).
    SMT_REFUTATION,
    /// An internal inference made by a theory without a proof. These are split
    /// per theory, and introduced as needed.
    THEORY_INFERENCE_ARITH,
    THEORY_INFERENCE_ARRAYS,
    THEORY_INFERENCE_DATATYPES,
    THEORY_INFERENCE_SETS,
    THEORY_INFERENCE_STRINGS,
    /// A ppStaticRewrite step
    PP_STATIC_REWRITE,
    /// A rewrite of the input formula made by a theory during preprocessing
    /// without a proof
    THEORY_PREPROCESS,
    /// A lemma added during theory-preprocessing without a proof
    THEORY_PREPROCESS_LEMMA,
    /// Ackermann preprocessing pass
    PREPROCESS_ACKERMANN,
    PREPROCESS_ACKERMANN_LEMMA,
    /// StaticLearning preprocessing pass
    PREPROCESS_STATIC_LEARNING_LEMMA,
    /// UnconstrainedSimp preprocessing pass
    PREPROCESS_UNCONSTRAINED_SIMP,
    /// RealToInt preprocessing pass
    PREPROCESS_REAL_TO_INT,
    /// A step from the distinct extension
    UF_DISTINCT,
    /// A conversion between a literal used in the inference id lemma
    /// InferenceId::ARITH_NL_COMPARISON and a relation between absolute
    /// values as used by ProofRule::ARITH_MULT_ABS_COMPARISON.
    ARITH_NL_COMPARE_LIT_TRANSFORM,
    /// A lemma from the DIO solver
    ARITH_DIO_LEMMA,
    /// A lemma from the ArithStaticLearner utility
    ARITH_STATIC_LEARN,
    /// A nonlinear comparison lemma that failed proof reconstruction
    ARITH_NL_COMPARE_LEMMA,
    /// A nonlinear flatten monomial lemma that failed proof reconstruction
    ARITH_NL_FLATTEN_MON_LEMMA,
    BV_BITBLAST_CONFLICT,
    /// A step from BvPpAssert utility
    BV_PP_ASSERT,
    /// Diamonds preprocessing in TheoryUf::ppStaticLearn
    DIAMONDS,
    /// An extended theory rewrite
    EXT_THEORY_REWRITE,
    /// A rewrite whose proof could not be elaborated
    REWRITE_NO_ELABORATE,
    FLATTENING_REWRITE,
    /// A proof of an applied substitution that could not be no elaborate
    SUBS_NO_ELABORATE,
    SUBS_MAP,
    SUBS_EQ,
    /// An equality between two rewritten forms of the same term, used when
    /// the expected conclusion of a MACRO_SR_EQ_INTRO step does not coincide
    /// with the result of applying the substitution and rewriting during
    /// proof post-processing.
    MACRO_SR_EQ_INTRO_MISMATCH,
    ARITH_PRED_CAST_TYPE,
    /// A quantifiers preprocessing step that was given without a proof
    QUANTIFIERS_PREPROCESS,
    /// A quantifiers rewriting step for instantiations, e.g. virtual term
    /// substitution
    QUANTIFIERS_INST_REWRITE,
    STRINGS_PP_STATIC_REWRITE,
    /// An existential corresponding to a witness term introduced e.g. in
    /// quantifier instantiation
    VALID_WITNESS,
    SUBTYPE_ELIMINATION,
    /// A rewrite required for showing a macro theory rewrite
    MACRO_THEORY_REWRITE_RCONS,
    /// A rewrite required for showing a macro theory rewrite that should not
    /// require the use of theory rewrites to prove.
    MACRO_THEORY_REWRITE_RCONS_SIMPLE,
    UNKNOWN_PREPROCESS,
    UNKNOWN_PREPROCESS_LEMMA,
}
impl TrustId {
    pub const ALL: &[Self] = &[
        Self::NONE,
        Self::PREPROCESSED_INPUT,
        Self::THEORY_LEMMA,
        Self::SMT_REFUTATION,
        Self::THEORY_INFERENCE_ARITH,
        Self::THEORY_INFERENCE_ARRAYS,
        Self::THEORY_INFERENCE_DATATYPES,
        Self::THEORY_INFERENCE_SETS,
        Self::THEORY_INFERENCE_STRINGS,
        Self::PP_STATIC_REWRITE,
        Self::THEORY_PREPROCESS,
        Self::THEORY_PREPROCESS_LEMMA,
        Self::PREPROCESS_ACKERMANN,
        Self::PREPROCESS_ACKERMANN_LEMMA,
        Self::PREPROCESS_STATIC_LEARNING_LEMMA,
        Self::PREPROCESS_UNCONSTRAINED_SIMP,
        Self::PREPROCESS_REAL_TO_INT,
        Self::UF_DISTINCT,
        Self::ARITH_NL_COMPARE_LIT_TRANSFORM,
        Self::ARITH_DIO_LEMMA,
        Self::ARITH_STATIC_LEARN,
        Self::ARITH_NL_COMPARE_LEMMA,
        Self::ARITH_NL_FLATTEN_MON_LEMMA,
        Self::BV_BITBLAST_CONFLICT,
        Self::BV_PP_ASSERT,
        Self::DIAMONDS,
        Self::EXT_THEORY_REWRITE,
        Self::REWRITE_NO_ELABORATE,
        Self::FLATTENING_REWRITE,
        Self::SUBS_NO_ELABORATE,
        Self::SUBS_MAP,
        Self::SUBS_EQ,
        Self::MACRO_SR_EQ_INTRO_MISMATCH,
        Self::ARITH_PRED_CAST_TYPE,
        Self::QUANTIFIERS_PREPROCESS,
        Self::QUANTIFIERS_INST_REWRITE,
        Self::STRINGS_PP_STATIC_REWRITE,
        Self::VALID_WITNESS,
        Self::SUBTYPE_ELIMINATION,
        Self::MACRO_THEORY_REWRITE_RCONS,
        Self::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
        Self::UNKNOWN_PREPROCESS,
        Self::UNKNOWN_PREPROCESS_LEMMA,
    ];
    pub fn toString(self) -> &'static str {
        match self {
            Self::NONE => "NONE",
            Self::PREPROCESSED_INPUT => "PREPROCESSED_INPUT",
            Self::THEORY_LEMMA => "THEORY_LEMMA",
            Self::SMT_REFUTATION => "SMT_REFUTATION",
            Self::THEORY_INFERENCE_ARITH => "THEORY_INFERENCE_ARITH",
            Self::THEORY_INFERENCE_ARRAYS => "THEORY_INFERENCE_ARRAYS",
            Self::THEORY_INFERENCE_DATATYPES => "THEORY_INFERENCE_DATATYPES",
            Self::THEORY_INFERENCE_SETS => "THEORY_INFERENCE_SETS",
            Self::THEORY_INFERENCE_STRINGS => "THEORY_INFERENCE_STRINGS",
            Self::PP_STATIC_REWRITE => "PP_STATIC_REWRITE",
            Self::THEORY_PREPROCESS => "THEORY_PREPROCESS",
            Self::THEORY_PREPROCESS_LEMMA => "THEORY_PREPROCESS_LEMMA",
            Self::PREPROCESS_ACKERMANN => "PREPROCESS_ACKERMANN",
            Self::PREPROCESS_ACKERMANN_LEMMA => "PREPROCESS_ACKERMANN_LEMMA",
            Self::PREPROCESS_STATIC_LEARNING_LEMMA => "PREPROCESS_STATIC_LEARNING_LEMMA",
            Self::PREPROCESS_UNCONSTRAINED_SIMP => "PREPROCESS_UNCONSTRAINED_SIMP",
            Self::PREPROCESS_REAL_TO_INT => "PREPROCESS_REAL_TO_INT",
            Self::UF_DISTINCT => "UF_DISTINCT",
            Self::ARITH_NL_COMPARE_LIT_TRANSFORM => "ARITH_NL_COMPARE_LIT_TRANSFORM",
            Self::ARITH_DIO_LEMMA => "ARITH_DIO_LEMMA",
            Self::ARITH_STATIC_LEARN => "ARITH_STATIC_LEARN",
            Self::ARITH_NL_COMPARE_LEMMA => "ARITH_NL_COMPARE_LEMMA",
            Self::ARITH_NL_FLATTEN_MON_LEMMA => "ARITH_NL_FLATTEN_MON_LEMMA",
            Self::BV_BITBLAST_CONFLICT => "BV_BITBLAST_CONFLICT",
            Self::BV_PP_ASSERT => "BV_PP_ASSERT",
            Self::DIAMONDS => "DIAMONDS",
            Self::EXT_THEORY_REWRITE => "EXT_THEORY_REWRITE",
            Self::REWRITE_NO_ELABORATE => "REWRITE_NO_ELABORATE",
            Self::FLATTENING_REWRITE => "FLATTENING_REWRITE",
            Self::SUBS_NO_ELABORATE => "SUBS_NO_ELABORATE",
            Self::SUBS_MAP => "SUBS_MAP",
            Self::SUBS_EQ => "SUBS_EQ",
            Self::MACRO_SR_EQ_INTRO_MISMATCH => "MACRO_SR_EQ_INTRO_MISMATCH",
            Self::ARITH_PRED_CAST_TYPE => "ARITH_PRED_CAST_TYPE",
            Self::QUANTIFIERS_PREPROCESS => "QUANTIFIERS_PREPROCESS",
            Self::QUANTIFIERS_INST_REWRITE => "QUANTIFIERS_INST_REWRITE",
            Self::STRINGS_PP_STATIC_REWRITE => "STRINGS_PP_STATIC_REWRITE",
            Self::VALID_WITNESS => "VALID_WITNESS",
            Self::SUBTYPE_ELIMINATION => "SUBTYPE_ELIMINATION",
            Self::MACRO_THEORY_REWRITE_RCONS => "MACRO_THEORY_REWRITE_RCONS",
            Self::MACRO_THEORY_REWRITE_RCONS_SIMPLE => "MACRO_THEORY_REWRITE_RCONS_SIMPLE",
            Self::UNKNOWN_PREPROCESS => "UNKNOWN_PREPROCESS",
            Self::UNKNOWN_PREPROCESS_LEMMA => "UNKNOWN_PREPROCESS_LEMMA",
        }
    }
}
impl fmt::Display for TrustId {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(self.toString())
    }
}

pub fn mkTrustId(nm: &NodeManager, id: TrustId) -> Node {
    nm.mkConstInt(&Rational::from(id as u32))
}

pub fn getTrustId(n: &Node, id: &mut TrustId) -> bool {
    let mut index = 0;
    if !<dyn ProofRuleChecker>::getUInt32(n, &mut index) {
        return false;
    }
    let Some(value) = TrustId::ALL.get(index as usize) else {
        return false;
    };
    *id = *value;
    true
}
