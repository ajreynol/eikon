//! Port of src/expr/term_context_stack.{h,cpp}: a stack of terms paired with
//! their term context values. clear, size and getCurrentNode, which nothing
//! in cvc5 uses, are left out (see "Code that nothing reaches" in
//! docs/cvc5-changes.md), as are the traces.

use crate::Assert;
use crate::expr::node::{Node, TNode};
use crate::expr::term_context::TermContext;

pub struct TCtxStack<'a> {
    /// The stack
    d_stack: Vec<(Node, u32)>,
    /// The term context
    d_tctx: &'a dyn TermContext,
}

impl<'a> TCtxStack<'a> {
    pub fn new(tctx: &'a dyn TermContext) -> Self {
        Self {
            d_stack: Vec::new(),
            d_tctx: tctx,
        }
    }

    /// Push t to the stack, with the initial value of the term context.
    pub fn pushInitial(&mut self, t: &Node) {
        Assert!(self.d_stack.is_empty());
        self.d_stack.push((t.clone(), self.d_tctx.initialValue()));
    }

    /// Push all children of t, whose term context value is tval.
    pub fn pushChildren(&mut self, t: &Node, tval: u32) {
        for i in 0..t.getNumChildren() {
            self.pushChild(t, tval, i);
        }
    }

    /// Push the child of t at index, whose term context value is tval.
    pub fn pushChild(&mut self, t: &Node, tval: u32, index: usize) {
        Assert!(index < t.getNumChildren());
        let tcval = self.d_tctx.computeValue(&TNode::from(t), tval, index);
        self.d_stack.push((Node::from(&t[index]), tcval));
    }

    /// Push the operator of t, whose term context value is tval.
    pub fn pushOp(&mut self, t: &Node, tval: u32) {
        Assert!(t.hasOperator());
        let toval = self.d_tctx.computeValueOp(&TNode::from(t), tval);
        self.d_stack.push((t.getOperator(), toval));
    }

    /// Push t with the given value, computed by the caller.
    pub fn push(&mut self, t: &Node, tval: u32) {
        self.d_stack.push((t.clone(), tval));
    }

    pub fn pop(&mut self) {
        self.d_stack.pop();
    }

    pub fn empty(&self) -> bool {
        self.d_stack.is_empty()
    }

    pub fn getCurrent(&self) -> (Node, u32) {
        self.d_stack.last().unwrap().clone()
    }
}
