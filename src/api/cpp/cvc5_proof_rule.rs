//! Port of src/api/cpp/cvc5_proof_rule_template.cpp: the printing of the
//! ProofRule and ProofRewriteRule identifiers ported in
//! include/cvc5/cvc5_proof_rule.rs.
//! The other identifiers and generated RARE cases wait for their ports.

use std::fmt;

use crate::include::cvc5::cvc5_proof_rule::{ProofRewriteRule, ProofRule};

impl ProofRule {
    pub fn toString(self) -> &'static str {
        match self {
            Self::CONCAT_SPLIT => "CONCAT_SPLIT",
            Self::CONCAT_CSPLIT => "CONCAT_CSPLIT",
            Self::CONCAT_LPROP => "CONCAT_LPROP",
            Self::CONCAT_CPROP => "CONCAT_CPROP",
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
        }
    }
}

impl fmt::Display for ProofRewriteRule {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.toString())
    }
}
