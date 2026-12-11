//! Port of src/rewriter/rewrites.h and rewrites_template.cpp: rewrite-id
//! encoding/decoding. Generated RARE rule registration waits for RewriteDb.
//!
//! As with kind decoding, numerals outside the ported enum are rejected instead
//! of constructing an invalid Rust enum. Enum numbers omit unported rules.

use crate::proof::proof_rule_checker::ProofRuleChecker;
use crate::{Node, NodeManager, ProofRewriteRule, Rational};

pub fn mkRewriteRuleNode(nm: &NodeManager, rule: ProofRewriteRule) -> Node {
    nm.mkConstInt(&Rational::from(rule as u32))
}

pub fn getRewriteRule(n: &Node, rule: &mut ProofRewriteRule) -> bool {
    let mut index = 0;
    if !<dyn ProofRuleChecker>::getUInt32(n, &mut index) {
        return false;
    }
    let Some(value) = ProofRewriteRule::ALL.get(index as usize) else {
        return false;
    };
    *rule = *value;
    true
}
