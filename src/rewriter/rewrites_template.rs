// Port of src/rewriter/rewrites.h and rewrites_template.cpp: the template
// that mkrewrites.py fills with the declarations and calls of the functions
// that add the rules of each RARE file, to make rewrites.rs. It is not
// compiled as it stands; build.rs writes the filled template to
// $OUT_DIR/src/rewriter/rewrites.rs, which src/rewriter/mod.rs includes.
//
// A function of another file is a module that includes that file
// (rewrites-<theory>-<file>.rs, from theory_rewrites_template.rs).
//
// As with kind decoding, numerals outside the ported enum are rejected
// instead of constructing an invalid Rust enum. Enum numbers omit unported
// rules.

use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::proof::proof_rule_checker::ProofRuleChecker;
use crate::rewriter::rewrite_db::RewriteDb;
use crate::{ProofRewriteRule, Rational};

${decl_individual_rewrites}$

/// The body of this method is auto-generated. This populates the provided
/// rewrite rule database with rules based on the compilation of the DSL
/// rewrite rule files.
pub fn addRules(nm: &NodeManager, db: &mut RewriteDb) {
    // Calls to individual rewrites
${call_individual_rewrites}$
}

/// Make node from proof rewrite rule
pub fn mkRewriteRuleNode(nm: &NodeManager, rule: ProofRewriteRule) -> Node {
    nm.mkConstInt(&Rational::from(rule as u32))
}

/// get a proof rewrite rule from a node, return false if we fail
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
