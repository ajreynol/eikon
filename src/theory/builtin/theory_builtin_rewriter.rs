//! Port of src/theory/builtin/theory_builtin_rewriter.{h,cpp}.
//!
//! Ported: rewriteApplyIndexedSymbolic, used by the evaluator without a
//! rewriter. Not yet ported: the rest of TheoryBuiltinRewriter, which waits
//! for TheoryRewriter and the general rewriter.

use crate::expr::node::{Node, TNode};
use crate::theory::builtin::generic_op::GenericOp;
use crate::{Assert, Kind};

pub struct TheoryBuiltinRewriter;

impl TheoryBuiltinRewriter {
    /// Concretize a symbolic indexed application when all children are constant.
    pub fn rewriteApplyIndexedSymbolic(node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::APPLY_INDEXED_SYMBOLIC);
        Assert!(node.getNumChildren() > 1);
        for nc in node {
            if !nc.isConst() {
                return Node::from(node);
            }
        }
        GenericOp::getConcreteApp(&Node::from(node))
    }
}
