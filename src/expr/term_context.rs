//! Port of src/expr/term_context.{h,cpp}: TermContext's interface and default
//! operator propagation. The other term-context implementations wait for
//! their users; ArithSubsTermContext is in theory/arith/arith_subs.

use crate::expr::node::TNode;

pub trait TermContext {
    fn initialValue(&self) -> u32;
    fn computeValue(&self, t: &TNode, tval: u32, index: usize) -> u32;
    fn computeValueOp(&self, _t: &TNode, tval: u32) -> u32 {
        tval
    }
}
