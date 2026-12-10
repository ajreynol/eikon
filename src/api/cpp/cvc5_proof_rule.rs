//! Port of src/api/cpp/cvc5_proof_rule_template.cpp: the printing of the
//! ProofRewriteRule identifiers ported in include/cvc5/cvc5_proof_rule.rs.
//! The other identifiers and generated RARE cases wait for their ports.

use std::fmt;

use crate::include::cvc5::cvc5_proof_rule::ProofRewriteRule;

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
            Self::DISTINCT_FALSE => "distinct-false",
            Self::DISTINCT_TRUE => "distinct-true",
            Self::BETA_REDUCE => "beta-reduce",
            Self::LAMBDA_ELIM => "lambda-elim",
            Self::MACRO_LAMBDA_CAPTURE_AVOID => "macro-lambda-capture-avoid",
        }
    }
}

impl fmt::Display for ProofRewriteRule {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.toString())
    }
}
