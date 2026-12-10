//! Port of src/theory/arith/rewriter/ordering.h.
//!
//! Arithmetic leaf and term ordering. Real algebraic number nodes are
//! excluded without libpoly, so their ordering branches are omitted.

use crate::expr::node::TNode;
use crate::{Assert, Kind, Unreachable};

/// Values first, then Real before Int, variables before other terms, then ids.
/// Values must already be combined: distinct constants are not compared.
pub struct LeafNodeComparator;

impl LeafNodeComparator {
    pub fn call(&self, a: &TNode, b: &TNode) -> bool {
        if a == b {
            return false;
        }
        let aIsConst = a.isConst();
        let bIsConst = b.isConst();
        if aIsConst != bIsConst {
            return aIsConst;
        }
        Assert!(!aIsConst && !bIsConst, "Rationals should be combined");
        let aIsInt = a.getType(None).isInteger();
        let bIsInt = b.getType(None).isInteger();
        if aIsInt != bIsInt {
            return !aIsInt;
        }
        let aIsVar = a.isVar();
        let bIsVar = b.isVar();
        if aIsVar != bIsVar {
            return aIsVar;
        }
        a < b
    }
}

/// Single factors first, then products by arity and lexicographic factor order.
/// Product factors must already be sorted by LeafNodeComparator.
/// Products use a canonical kind: identical factors must denote the same node.
pub struct TermComparator;

impl TermComparator {
    pub fn call(&self, a: &TNode, b: &TNode) -> bool {
        if a == b {
            return false;
        }
        let aIsMult = matches!(a.getKind(), Kind::MULT | Kind::NONLINEAR_MULT);
        let bIsMult = matches!(b.getKind(), Kind::MULT | Kind::NONLINEAR_MULT);
        if aIsMult != bIsMult {
            return !aIsMult;
        }
        if !aIsMult {
            return LeafNodeComparator.call(a, b);
        }
        let aLen = a.getNumChildren();
        let bLen = b.getNumChildren();
        if aLen != bLen {
            return aLen < bLen;
        }
        for i in 0..aLen {
            if a[i] != b[i] {
                return LeafNodeComparator.call(&a[i], &b[i]);
            }
        }
        Unreachable!("Nodes are different, but have the same content")
    }
}
