// Port of src/rewriter/theory_rewrites_template.cpp: the template that
// mkrewrites.py fills with the rules of one RARE file, to make
// rewrites-<theory>-<file>.rs. It is not compiled as it stands; build.rs
// writes the filled template to $OUT_DIR/src/rewriter/, and the generated
// rewrites.rs includes it in a module.

#[allow(unused_imports)]
use crate::expr::kind::Kind;
#[allow(unused_imports)]
use crate::expr::nary_term_util::markListVar;
#[allow(unused_imports)]
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::rewriter::rewrite_db::RewriteDb;
use crate::rewriter::rewrite_proof_rule::Level;
#[allow(unused_imports)]
use crate::theory::builtin::generic_op::GenericOp;
#[allow(unused_imports)]
use crate::util::string::String;
#[allow(unused_imports)]
use crate::{ProofRewriteRule, Rational};

pub fn ${rewrite_name}$(nm: &NodeManager, db: &mut RewriteDb) {
    // Variables
${decls}$

    // Definitions
${defns}$

    // Rules
${rules}$
}
