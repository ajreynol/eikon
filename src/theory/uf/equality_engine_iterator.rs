//! Port of src/theory/uf/equality_engine_iterator.{h,cpp}.
//!
//! Rust iterators yield owned nodes and use `None` at the end. Increments
//! read the live engine with short borrows.

use super::equality_engine::EqualityEngine;
use super::equality_engine_types::EqualityNodeId;
use crate::{Assert, Node, TNode};

/// Iterates over the representatives in the order they were registered.
#[derive(Clone)]
pub struct EqClassesIterator<'a> {
    d_ee: &'a EqualityEngine,
    d_it: EqualityNodeId,
}

impl<'a> EqClassesIterator<'a> {
    pub fn new(ee: &'a EqualityEngine) -> Self {
        Assert!(ee.consistent());
        Self { d_ee: ee, d_it: 0 }
    }
}

impl Iterator for EqClassesIterator<'_> {
    type Item = Node;

    fn next(&mut self) -> Option<Node> {
        self.d_ee.getNextClass(&mut self.d_it)
    }
}

/// Iterates from the given representative around its circular class list.
#[derive(Clone)]
pub struct EqClassIterator<'a> {
    d_ee: &'a EqualityEngine,
    d_start: EqualityNodeId,
    d_current: Option<EqualityNodeId>,
    d_finished: bool,
}

impl<'a> EqClassIterator<'a> {
    pub fn new(eqc: &TNode, ee: &'a EqualityEngine) -> Self {
        Assert!(ee.consistent());
        Self {
            d_ee: ee,
            d_start: ee.getClassId(eqc),
            d_current: None,
            d_finished: false,
        }
    }
}

impl Iterator for EqClassIterator<'_> {
    type Item = Node;

    fn next(&mut self) -> Option<Node> {
        if self.d_finished {
            return None;
        }
        if let Some((id, node)) = self.d_ee.getNextClassMember(self.d_start, self.d_current) {
            self.d_current = Some(id);
            Some(node)
        } else {
            self.d_finished = true;
            None
        }
    }
}
