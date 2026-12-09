//! Port of src/theory/arrays/theory_arrays_rewriter.{h,cpp}.
//!
//! Not yet ported: the class `TheoryArraysRewriter`, a `TheoryRewriter`,
//! which waits for the decision on inheritance and virtual methods
//! (docs/porting.md, "Not yet decided"). Ported: the attributes and functions
//! for the most frequent value of an array constant, which the type rule of
//! `STORE` uses (`ArrayStoreTypeRule::computeIsConst`).

use crate::attribute;
use crate::expr::node::{Node, TNode};

pub mod attr {
    pub struct ArrayConstantMostFrequentValueTag;
    pub struct ArrayConstantMostFrequentValueCountTag;
}

attribute!(
    pub ArrayConstantMostFrequentValueCountAttr =
        Attribute<attr::ArrayConstantMostFrequentValueCountTag, u64>
);
attribute!(
    pub ArrayConstantMostFrequentValueAttr = Attribute<attr::ArrayConstantMostFrequentValueTag, Node>
);

pub fn getMostFrequentValue(store: &TNode) -> Node {
    store.getAttribute(ArrayConstantMostFrequentValueAttr)
}
pub fn getMostFrequentValueCount(store: &TNode) -> u64 {
    store.getAttribute(ArrayConstantMostFrequentValueCountAttr)
}

pub fn setMostFrequentValue(store: &TNode, value: &TNode) {
    store.setAttribute(ArrayConstantMostFrequentValueAttr, Node::from(value))
}
pub fn setMostFrequentValueCount(store: &TNode, count: u64) {
    store.setAttribute(ArrayConstantMostFrequentValueCountAttr, count)
}
