//! Port of include/cvc5/cvc5_proof_rule.h: the ProofRule identifiers that the
//! ported conclusions of string rules ask for, and the ProofRewriteRule ones
//! used by the ported UF, Boolean, arithmetic and BV named rules, in header order.
//!
//! This is an incremental port: the other proof rules, the other custom and RARE
//! rewrite identifiers and AnnotationId wait for their users and the rewrite
//! generator.
//! The values are not yet used as integers in proofs. The C API and LAST are
//! omitted with the other C bindings. Printing is in api/cpp/cvc5_proof_rule.

/// An enumeration for proof rules.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ProofRule {
    CONCAT_SPLIT,
    CONCAT_CSPLIT,
    CONCAT_LPROP,
    CONCAT_CPROP,
}

#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ProofRewriteRule {
    NONE,
    DISTINCT_ELIM,
    DISTINCT_CARD_CONFLICT,
    UBV_TO_INT_ELIM,
    INT_TO_BV_ELIM,
    MACRO_BOOL_NNF_NORM,
    MACRO_BOOL_EQ_CONST_EQ,
    MACRO_ARITH_INT_EQ_CONFLICT,
    MACRO_ARITH_INT_GEQ_TIGHTEN,
    MACRO_ARITH_STRING_PRED_ENTAIL,
    ARITH_STRING_PRED_ENTAIL,
    ARITH_STRING_PRED_SAFE_APPROX,
    DISTINCT_FALSE,
    DISTINCT_TRUE,
    BETA_REDUCE,
    LAMBDA_ELIM,
    MACRO_LAMBDA_CAPTURE_AVOID,
    MACRO_BV_EXTRACT_CONCAT,
    MACRO_BV_OR_SIMPLIFY,
    MACRO_BV_AND_SIMPLIFY,
    MACRO_BV_XOR_SIMPLIFY,
    MACRO_BV_AND_OR_XOR_CONCAT_PULLUP,
    MACRO_BV_MULT_SLT_MULT,
    MACRO_BV_CONCAT_EXTRACT_MERGE,
    MACRO_BV_CONCAT_CONSTANT_MERGE,
    MACRO_BV_EQ_SOLVE,
    BV_UMULO_ELIM,
    BV_SMULO_ELIM,
    BV_BITWISE_SLICING,
    BV_REPEAT_ELIM,
}
