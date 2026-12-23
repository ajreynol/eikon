//! Port of src/expr/subs.{h,cpp}.
//!
//! Ordered, simultaneous substitution. RefCell fields allow the source's
//! self-aliasing append and range operations; each range update becomes
//! visible to subsequent applications. Vector destruction follows libc++.

use crate::base::ostream::stringstream;
use crate::expr::node::{Node, TNode};
use crate::{Assert, Kind, stream};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::fmt;

#[derive(Clone, Default)]
pub struct Subs {
    pub d_vars: RefCell<Vec<Node>>,
    pub d_subs: RefCell<Vec<Node>>,
}

impl Subs {
    pub fn empty(&self) -> bool {
        self.d_vars.borrow().is_empty()
    }

    pub fn size(&self) -> usize {
        self.d_vars.borrow().len()
    }

    pub fn contains(&self, v: &Node) -> bool {
        self.d_vars.borrow().contains(v)
    }

    pub fn getSubs(&self, v: &Node) -> Node {
        let index = self.d_vars.borrow().iter().position(|n| n == v);
        if let Some(i) = index {
            Assert!(i < self.d_subs.borrow().len());
            self.d_subs.borrow()[i].clone()
        } else {
            Node::null()
        }
    }

    pub fn find(&self, v: &TNode) -> Option<Node> {
        let index = self.d_vars.borrow().iter().position(|n| **n == *v);
        index.map(|i| self.d_subs.borrow()[i].clone())
    }

    pub fn add(&self, v: &Node, s: Option<&Node>) {
        let Some(s) = s else {
            let s =
                v.getNodeManager()
                    .getSkolemManager()
                    .mkDummySkolem("sk", &v.getType(None), None);
            self.add(v, Some(&s));
            return;
        };
        Assert!(s.isNull() || v.getType(None).isComparableTo(&s.getType(None)));
        self.d_vars.borrow_mut().push(v.clone());
        self.d_subs.borrow_mut().push(s.clone());
    }

    pub fn add_vectors(&self, vs: &[Node], ss: Option<&[Node]>) {
        if let Some(ss) = ss {
            Assert!(vs.len() == ss.len());
            for (v, s) in vs.iter().zip(ss) {
                self.add(v, Some(s));
            }
        } else {
            for v in vs {
                self.add(v, None);
            }
        }
    }

    pub fn addEquality(&self, eq: &Node) {
        Assert!(eq.getKind() == Kind::EQUAL);
        self.add(&Node::from(&eq[0]), Some(&Node::from(&eq[1])));
    }

    pub fn append(&self, s: &Subs) {
        let nvs = s.d_vars.borrow().len();
        for i in 0..nvs {
            let v = s.d_vars.borrow()[i].clone();
            let r = s.d_subs.borrow()[i].clone();
            self.add(&v, Some(&r));
        }
    }

    pub fn apply(&self, n: &Node) -> Node {
        if self.empty() {
            return n.clone();
        }
        n.substitute_iter(&self.d_vars.borrow(), &self.d_subs.borrow(), None)
    }

    pub fn rapply(&self, n: &Node) -> Node {
        if self.empty() {
            return n.clone();
        }
        n.substitute_iter(&self.d_subs.borrow(), &self.d_vars.borrow(), None)
    }

    pub fn applyToRange(&self, s: &Subs) {
        if self.empty() {
            return;
        }
        let ns = s.d_subs.borrow().len();
        for i in 0..ns {
            let n = s.d_subs.borrow()[i].clone();
            let out = self.apply(&n);
            let old = std::mem::replace(&mut s.d_subs.borrow_mut()[i], out);
            drop(old);
        }
    }

    pub fn rapplyToRange(&self, s: &Subs) {
        if self.empty() {
            return;
        }
        let ns = s.d_subs.borrow().len();
        for i in 0..ns {
            let n = s.d_subs.borrow()[i].clone();
            let out = self.rapply(&n);
            let old = std::mem::replace(&mut s.d_subs.borrow_mut()[i], out);
            drop(old);
        }
    }

    pub fn getEquality(&self, i: usize) -> Node {
        Assert!(i < self.d_vars.borrow().len());
        self.d_vars.borrow()[i].eqNode(&self.d_subs.borrow()[i])
    }

    pub fn toMap(&self) -> BTreeMap<Node, Node> {
        let mut ret = BTreeMap::new();
        for (v, s) in self.d_vars.borrow().iter().zip(self.d_subs.borrow().iter()) {
            ret.insert(v.clone(), s.clone());
        }
        ret
    }

    pub fn toString(&self) -> String {
        let mut ss = stringstream::new();
        stream!(&mut ss, "[");
        for (i, (v, s)) in self
            .d_vars
            .borrow()
            .iter()
            .zip(self.d_subs.borrow().iter())
            .enumerate()
        {
            if i > 0 {
                stream!(&mut ss, " ");
            }
            stream!(&mut ss, v, " -> ", s);
        }
        stream!(&mut ss, "]");
        ss.str()
    }

    pub fn clear(&self) {
        while !self.d_vars.borrow().is_empty() {
            let n = self.d_vars.borrow_mut().pop();
            drop(n);
        }
        while !self.d_subs.borrow().is_empty() {
            let n = self.d_subs.borrow_mut().pop();
            drop(n);
        }
    }

    /// If there are one or more mappings with key v then erase the first such
    /// mapping, do nothing otherwise.
    pub fn erase(&self, v: &Node) {
        let index = self.d_vars.borrow().iter().position(|n| n == v);
        if let Some(index) = index {
            let n = self.d_vars.borrow_mut().remove(index);
            drop(n);
            let n = self.d_subs.borrow_mut().remove(index);
            drop(n);
        }
    }
}

impl Drop for Subs {
    fn drop(&mut self) {
        while self.d_subs.get_mut().pop().is_some() {}
        while self.d_vars.get_mut().pop().is_some() {}
    }
}

impl fmt::Display for Subs {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.toString())
    }
}
