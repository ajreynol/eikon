//! Port of include/cvc5/cvc5_proof_rule.h: the ProofRewriteRule identifiers
//! used by the ported UF and Boolean named rules, in the header's order.
//!
//! This is an incremental port: the other custom and RARE rewrite identifiers,
//! ProofRule and AnnotationId wait for their users and the rewrite generator.
//! The values are not yet used as integers in proofs. The C API and LAST are
//! omitted with the other C bindings. Printing is in api/cpp/cvc5_proof_rule.

#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ProofRewriteRule {
    NONE,
    DISTINCT_ELIM,
    DISTINCT_CARD_CONFLICT,
    UBV_TO_INT_ELIM,
    INT_TO_BV_ELIM,
    MACRO_BOOL_NNF_NORM,
    MACRO_BOOL_EQ_CONST_EQ,
    DISTINCT_FALSE,
    DISTINCT_TRUE,
    BETA_REDUCE,
    LAMBDA_ELIM,
    MACRO_LAMBDA_CAPTURE_AVOID,
}
