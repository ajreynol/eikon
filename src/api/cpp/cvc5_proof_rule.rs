//! Port of src/api/cpp/cvc5_proof_rule_template.cpp: the printing of the
//! ProofRule and ProofRewriteRule identifiers ported in
//! include/cvc5/cvc5_proof_rule.rs.
//! The other identifiers and generated RARE cases wait for their ports.

use std::fmt;

use crate::include::cvc5::cvc5_proof_rule::{ProofRewriteRule, ProofRule};

impl ProofRule {
    pub fn toString(self) -> &'static str {
        match self {
            Self::ASSUME => "ASSUME",
            Self::SCOPE => "SCOPE",
            Self::MACRO_SR_PRED_INTRO => "MACRO_SR_PRED_INTRO",
            Self::MACRO_SR_PRED_TRANSFORM => "MACRO_SR_PRED_TRANSFORM",
            Self::THEORY_REWRITE => "THEORY_REWRITE",
            Self::TRUST => "TRUST",
            Self::SPLIT => "SPLIT",
            Self::CONTRA => "CONTRA",
            Self::REFL => "REFL",
            Self::SYMM => "SYMM",
            Self::TRANS => "TRANS",
            Self::CONG => "CONG",
            Self::NARY_CONG => "NARY_CONG",
            Self::HO_CONG => "HO_CONG",
            Self::PAIRWISE_CONG => "PAIRWISE_CONG",
            Self::CONCAT_SPLIT => "CONCAT_SPLIT",
            Self::CONCAT_CSPLIT => "CONCAT_CSPLIT",
            Self::CONCAT_LPROP => "CONCAT_LPROP",
            Self::CONCAT_CPROP => "CONCAT_CPROP",
            Self::UNKNOWN => "UNKNOWN",
        }
    }
}

impl fmt::Display for ProofRule {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.toString())
    }
}

impl ProofRewriteRule {
    pub fn toString(self) -> &'static str {
        match self {
            Self::NONE => "NONE",
            Self::DISTINCT_ELIM => "distinct-elim",
            Self::DISTINCT_CARD_CONFLICT => "distinct-card-conflict",
            Self::UBV_TO_INT_ELIM => "ubv-to-int-elim",
            Self::INT_TO_BV_ELIM => "int-to-bv-elim",
            Self::MACRO_BOOL_NNF_NORM => "macro-bool-nnf-norm",
            Self::MACRO_BOOL_EQ_CONST_EQ => "macro-bool-eq-const-eq",
            Self::MACRO_BOOL_BV_INVERT_SOLVE => "macro-bool-bv-invert-solve",
            Self::MACRO_ARITH_INT_EQ_CONFLICT => "macro-arith-int-eq-conflict",
            Self::MACRO_ARITH_INT_GEQ_TIGHTEN => "macro-arith-int-geq-tighten",
            Self::MACRO_ARITH_STRING_PRED_ENTAIL => "macro-arith-string-pred-entail",
            Self::ARITH_STRING_PRED_ENTAIL => "arith-string-pred-entail",
            Self::ARITH_STRING_PRED_SAFE_APPROX => "arith-string-pred-safe-approx",
            Self::DISTINCT_FALSE => "distinct-false",
            Self::DISTINCT_TRUE => "distinct-true",
            Self::BETA_REDUCE => "beta-reduce",
            Self::LAMBDA_ELIM => "lambda-elim",
            Self::MACRO_LAMBDA_CAPTURE_AVOID => "macro-lambda-capture-avoid",
            Self::ARRAYS_SELECT_CONST => "arrays-select-const",
            Self::MACRO_ARRAYS_NORMALIZE_OP => "macro-arrays-normalize-op",
            Self::MACRO_ARRAYS_NORMALIZE_CONSTANT => "macro-arrays-normalize-constant",
            Self::EXISTS_ELIM => "exists-elim",
            Self::QUANT_UNUSED_VARS => "quant-unused-vars",
            Self::MACRO_QUANT_ELIM_SHADOW => "macro-quant-elim-shadow",
            Self::MACRO_QUANT_MERGE_PRENEX => "macro-quant-merge-prenex",
            Self::QUANT_MERGE_PRENEX => "quant-merge-prenex",
            Self::MACRO_QUANT_PRENEX => "macro-quant-prenex",
            Self::MACRO_QUANT_MINISCOPE => "macro-quant-miniscope",
            Self::QUANT_MINISCOPE_AND => "quant-miniscope-and",
            Self::QUANT_MINISCOPE_OR => "quant-miniscope-or",
            Self::QUANT_MINISCOPE_ITE => "quant-miniscope-ite",
            Self::QUANT_DT_SPLIT => "quant-dt-split",
            Self::MACRO_QUANT_DT_VAR_EXPAND => "macro-quant-dt-var-expand",
            Self::MACRO_QUANT_PARTITION_CONNECTED_FV => "macro-quant-partition-connected-fv",
            Self::MACRO_QUANT_VAR_ELIM_EQ => "macro-quant-var-elim-eq",
            Self::QUANT_VAR_ELIM_EQ => "quant-var-elim-eq",
            Self::MACRO_QUANT_VAR_ELIM_INEQ => "macro-quant-var-elim-ineq",
            Self::MACRO_QUANT_REWRITE_BODY => "macro-quant-rewrite-body",
            Self::MACRO_DT_INST => "macro-dt-inst",
            Self::DT_COLLAPSE_SELECTOR => "dt-collapse-selector",
            Self::DT_COLLAPSE_TESTER => "dt-collapse-tester",
            Self::DT_COLLAPSE_TESTER_SINGLETON => "dt-collapse-tester-singleton",
            Self::MACRO_DT_CONS_EQ => "macro-dt-cons-eq",
            Self::DT_CONS_EQ => "dt-cons-eq",
            Self::DT_CONS_EQ_CLASH => "dt-cons-eq-clash",
            Self::DT_CYCLE => "dt-cycle",
            Self::DT_COLLAPSE_UPDATER => "dt-collapse-updater",
            Self::DT_UPDATER_ELIM => "dt-updater-elim",
            Self::DT_TUPLE_PROJECT_ELIM => "dt-tuple-project-elim",
            Self::MACRO_BV_EXTRACT_CONCAT => "macro-bv-extract-concat",
            Self::MACRO_BV_OR_SIMPLIFY => "macro-bv-or-simplify",
            Self::MACRO_BV_AND_SIMPLIFY => "macro-bv-and-simplify",
            Self::MACRO_BV_XOR_SIMPLIFY => "macro-bv-xor-simplify",
            Self::MACRO_BV_AND_OR_XOR_CONCAT_PULLUP => "macro-bv-and-or-xor-concat-pullup",
            Self::MACRO_BV_MULT_SLT_MULT => "macro-bv-mult-slt-mult",
            Self::MACRO_BV_CONCAT_EXTRACT_MERGE => "macro-bv-concat-extract-merge",
            Self::MACRO_BV_CONCAT_CONSTANT_MERGE => "macro-bv-concat-constant-merge",
            Self::MACRO_BV_EQ_SOLVE => "macro-bv-eq-solve",
            Self::BV_UMULO_ELIM => "bv-umulo-elim",
            Self::BV_SMULO_ELIM => "bv-smulo-elim",
            Self::BV_BITWISE_SLICING => "bv-bitwise-slicing",
            Self::BV_REPEAT_ELIM => "bv-repeat-elim",
            Self::STR_CTN_MULTISET_SUBSET => "str-ctn-multiset-subset",
            Self::MACRO_STR_EQ_LEN_UNIFY_PREFIX => "macro-str-eq-len-unify-prefix",
            Self::MACRO_STR_EQ_LEN_UNIFY => "macro-str-eq-len-unify",
            Self::MACRO_STR_SPLIT_CTN => "macro-str-split-ctn",
            Self::MACRO_STR_STRIP_ENDPOINTS => "macro-str-strip-endpoints",
            Self::STR_OVERLAP_SPLIT_CTN => "str-overlap-split-ctn",
            Self::STR_OVERLAP_ENDPOINTS_CTN => "str-overlap-endpoints-ctn",
            Self::STR_OVERLAP_ENDPOINTS_INDEXOF => "str-overlap-endpoints-indexof",
            Self::STR_OVERLAP_ENDPOINTS_REPLACE => "str-overlap-endpoints-replace",
            Self::MACRO_STR_COMPONENT_CTN => "macro-str-component-ctn",
            Self::MACRO_STR_CONST_NCTN_CONCAT => "macro-str-const-nctn-concat",
            Self::MACRO_STR_IN_RE_INCLUSION => "macro-str-in-re-inclusion",
            Self::MACRO_RE_INTER_UNION_CONST_ELIM => "macro-re-inter-union-const-elim",
            Self::SEQ_EVAL_OP => "seq-eval-op",
            Self::STR_INDEXOF_RE_EVAL => "str-indexof-re-eval",
            Self::STR_REPLACE_RE_EVAL => "str-replace-re-eval",
            Self::STR_REPLACE_RE_ALL_EVAL => "str-replace-re-all-eval",
            Self::RE_LOOP_ELIM => "re-loop-elim",
            Self::RE_EQ_ELIM => "re-eq-elim",
            Self::MACRO_RE_INTER_UNION_INCLUSION => "macro-re-inter-union-inclusion",
            Self::RE_INTER_INCLUSION => "re-inter-inclusion",
            Self::RE_UNION_INCLUSION => "re-union-inclusion",
            Self::STR_IN_RE_EVAL => "str-in-re-eval",
            Self::STR_IN_RE_CONSUME => "str-in-re-consume",
            Self::STR_IN_RE_CONCAT_STAR_CHAR => "str-in-re-concat-star-char",
            Self::STR_IN_RE_SIGMA => "str-in-re-sigma",
            Self::STR_IN_RE_SIGMA_STAR => "str-in-re-sigma-star",
            Self::MACRO_SUBSTR_STRIP_SYM_LENGTH => "macro-substr-strip-sym-length",
            Self::MACRO_STR_INDEXOF_STRIP_SYM_LENGTH => "macro-str-indexof-strip-sym-length",
            Self::MACRO_STR_INDEXOF_STRIP_CONST_PREFIX => "macro-str-indexof-strip-const-prefix",
            Self::MACRO_STR_CTN_CONST_SPLIT => "macro-str-ctn-const-split",
            Self::SETS_EVAL_OP => "sets-eval-op",
        }
    }
}

impl fmt::Display for ProofRewriteRule {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.toString())
    }
}
