//! Port of include/cvc5/cvc5_proof_rule.h: the ProofRule identifiers that the
//! ported conclusions of string rules ask for, and the ProofRewriteRule ones
//! used by the ported UF, Boolean, arithmetic, BV, array, string, set and
//! datatype named rules, in header order.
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
    ARRAYS_SELECT_CONST,
    MACRO_ARRAYS_NORMALIZE_OP,
    MACRO_ARRAYS_NORMALIZE_CONSTANT,
    MACRO_DT_INST,
    DT_COLLAPSE_SELECTOR,
    DT_COLLAPSE_TESTER,
    DT_COLLAPSE_TESTER_SINGLETON,
    MACRO_DT_CONS_EQ,
    DT_CONS_EQ,
    DT_CONS_EQ_CLASH,
    DT_CYCLE,
    DT_COLLAPSE_UPDATER,
    DT_UPDATER_ELIM,
    DT_TUPLE_PROJECT_ELIM,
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
    STR_CTN_MULTISET_SUBSET,
    MACRO_STR_EQ_LEN_UNIFY_PREFIX,
    MACRO_STR_EQ_LEN_UNIFY,
    MACRO_STR_SPLIT_CTN,
    MACRO_STR_STRIP_ENDPOINTS,
    STR_OVERLAP_SPLIT_CTN,
    STR_OVERLAP_ENDPOINTS_CTN,
    STR_OVERLAP_ENDPOINTS_INDEXOF,
    STR_OVERLAP_ENDPOINTS_REPLACE,
    MACRO_STR_COMPONENT_CTN,
    MACRO_STR_CONST_NCTN_CONCAT,
    MACRO_STR_IN_RE_INCLUSION,
    MACRO_RE_INTER_UNION_CONST_ELIM,
    SEQ_EVAL_OP,
    STR_INDEXOF_RE_EVAL,
    STR_REPLACE_RE_EVAL,
    STR_REPLACE_RE_ALL_EVAL,
    RE_LOOP_ELIM,
    RE_EQ_ELIM,
    MACRO_RE_INTER_UNION_INCLUSION,
    RE_INTER_INCLUSION,
    RE_UNION_INCLUSION,
    STR_IN_RE_EVAL,
    STR_IN_RE_CONSUME,
    STR_IN_RE_CONCAT_STAR_CHAR,
    STR_IN_RE_SIGMA,
    STR_IN_RE_SIGMA_STAR,
    MACRO_SUBSTR_STRIP_SYM_LENGTH,
    MACRO_STR_INDEXOF_STRIP_SYM_LENGTH,
    MACRO_STR_INDEXOF_STRIP_CONST_PREFIX,
    MACRO_STR_CTN_CONST_SPLIT,
    SETS_EVAL_OP,
}
