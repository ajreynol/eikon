//! Port of src/theory/uf/equality_engine_iterator.{h,cpp}.
//!
//! Rust iterators yield owned nodes and use `None` at the end. Increments
//! read the live engine with short borrows.
//!
//! eikon: an iterator holds its engine as `E`, a borrow by default
//! (`EqClassIterator::new`). An object that keeps an iterator as a member,
//! across its calls (a candidate generator's `d_eqc_iter`), holds the engine
//! in an `Rc` instead (`new_rc`), since it cannot borrow the engine that
//! another object owns (docs/porting.md, "Iterators kept as members").

use std::marker::PhantomData;
use std::ops::Deref;
use std::rc::Rc;

use super::equality_engine::EqualityEngine;
use super::equality_engine_types::EqualityNodeId;
use crate::{Assert, Node, TNode};

/// Iterates over the representatives in the order they were registered.
#[derive(Clone)]
pub struct EqClassesIterator<'a, E: Deref<Target = EqualityEngine> = &'a EqualityEngine> {
    d_ee: E,
    d_it: EqualityNodeId,
    d_lifetime: PhantomData<&'a EqualityEngine>,
}

impl<'a> EqClassesIterator<'a> {
    pub fn new(ee: &'a EqualityEngine) -> Self {
        Assert!(ee.consistent());
        Self {
            d_ee: ee,
            d_it: 0,
            d_lifetime: PhantomData,
        }
    }
}

impl EqClassesIterator<'static, Rc<EqualityEngine>> {
    /// eikon: an iterator that holds its engine (see the header).
    pub fn new_rc(ee: &Rc<EqualityEngine>) -> Self {
        Assert!(ee.consistent());
        Self {
            d_ee: ee.clone(),
            d_it: 0,
            d_lifetime: PhantomData,
        }
    }
}

impl<E: Deref<Target = EqualityEngine>> Iterator for EqClassesIterator<'_, E> {
    type Item = Node;

    fn next(&mut self) -> Option<Node> {
        self.d_ee.getNextClass(&mut self.d_it)
    }
}

/// Iterates from the given representative around its circular class list.
#[derive(Clone)]
pub struct EqClassIterator<'a, E: Deref<Target = EqualityEngine> = &'a EqualityEngine> {
    d_ee: E,
    d_start: EqualityNodeId,
    d_current: Option<EqualityNodeId>,
    d_finished: bool,
    d_lifetime: PhantomData<&'a EqualityEngine>,
}

impl<'a> EqClassIterator<'a> {
    pub fn new(eqc: &TNode, ee: &'a EqualityEngine) -> Self {
        Assert!(ee.consistent());
        Self {
            d_ee: ee,
            d_start: ee.getClassId(eqc),
            d_current: None,
            d_finished: false,
            d_lifetime: PhantomData,
        }
    }
}

impl EqClassIterator<'static, Rc<EqualityEngine>> {
    /// eikon: an iterator that holds its engine (see the header).
    pub fn new_rc(eqc: &TNode, ee: &Rc<EqualityEngine>) -> Self {
        Assert!(ee.consistent());
        Self {
            d_ee: ee.clone(),
            d_start: ee.getClassId(eqc),
            d_current: None,
            d_finished: false,
            d_lifetime: PhantomData,
        }
    }
}

impl<E: Deref<Target = EqualityEngine>> Iterator for EqClassIterator<'_, E> {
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
