//! Port of src/expr/term_context_node.{h,cpp}: the hash of a term in a term
//! context. Of TCtxNode, only computeNodeHash has users in cvc5; the rest of
//! the class is left out (see "Code that nothing reaches" in
//! docs/cvc5-changes.md).

use crate::Kind;
use crate::expr::node::Node;
use crate::util::rational::Rational;

pub struct TCtxNode;

impl TCtxNode {
    /// The node that stands for n in the term context value val.
    pub fn computeNodeHash(n: &Node, val: u32) -> Node {
        let nm = n.getNodeManager();
        nm.mkNode(Kind::SEXPR, (n, &nm.mkConstInt(&Rational::from(val))))
    }
}
