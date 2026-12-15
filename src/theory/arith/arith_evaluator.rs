//! Port of src/theory/arith/arith_evaluator.{h,cpp}.
//!
//! eikon leaves out the case for `REAL_ALGEBRAIC_NUMBER`, which only libpoly
//! builds create (docs/porting.md, "Safe mode decides the scope").

use crate::Rational;
use crate::expr::node::{Node, TNode};
use crate::smt::env::Env;
use crate::theory::arith::arith_subs::ArithSubs;

/// Check if the expression `expr` is zero over the given model.
/// The model subs may contain real algebraic numbers in standard
/// witness form. The environment is used for rewriting.
///
/// The result is true or false, if the expression could be evaluated. If it
/// could not, possibly in the presence of a transcendental model, the result
/// is None.
pub fn isExpressionZero(
    env: &Env,
    expr: &Node,
    subs: &ArithSubs,
    traverseNlMult: bool,
) -> Option<bool> {
    // Substitute constants and rewrite
    let mut expr = env.getRewriter().rewrite(&TNode::from(expr));
    if expr.isConst() {
        return Some(expr.getConst::<Rational>().isZero());
    }
    // we use an arithmetic substitution, which does not traverse into
    // terms that do not belong to the core theory of arithmetic.
    expr = subs.applyArith(&expr, Some(traverseNlMult));
    expr = env.getRewriter().rewrite(&TNode::from(&expr));
    if expr.isConst() {
        return Some(expr.getConst::<Rational>().isZero());
    }
    None
}
