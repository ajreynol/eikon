//! Port of src/theory/type_set.{h,cpp}.
//!
//! The sets and enumerators that cvc5 allocates and deletes in its destructor
//! are held by value. `getSet` hands out a set its caller changes, so it takes
//! `&mut self`. `begin` iterates over the pairs of a type and its set, in
//! place of the iterator and the statics `getType` and `getSet` that read one.

use std::collections::BTreeSet;
use std::rc::Rc;

use crate::expr::node::{Node, TNode};
use crate::expr::type_node::TypeNode;
use crate::theory::type_enumerator::{TypeEnumerator, TypeEnumeratorProperties};
use crate::util::hash::{HashMap, HashSet};

/// Type set
///
/// This class encapsulates a map from types to sets of nodes.
#[derive(Default)]
pub struct TypeSet {
    /// sets of values for each type
    d_typeSet: HashMap<TypeNode, BTreeSet<Node>>,
    /// type enumerators for each type
    d_teMap: HashMap<TypeNode, TypeEnumerator>,
    /// pointer the type enumerator properties for this class.
    d_tep: Option<Rc<TypeEnumeratorProperties>>,
}

impl TypeSet {
    pub fn new() -> Self {
        Self::default()
    }

    /// set the properties of the type set
    ///
    /// These indicate information such as finite bounds
    /// on the number of unique uninterpreted constants that can be
    /// enumerated by this class.
    pub fn setTypeEnumeratorProperties(&mut self, tep: &Rc<TypeEnumeratorProperties>) {
        self.d_tep = Some(tep.clone());
    }

    /// add node n to the set of values of t
    pub fn add(&mut self, t: &TypeNode, n: &TNode) {
        self.d_typeSet
            .entry(t.clone())
            .or_default()
            .insert(Node::from(n));
    }

    /// get the set of values of type t
    pub fn getSet(&mut self, t: &TypeNode) -> Option<&mut BTreeSet<Node>> {
        self.d_typeSet.get_mut(t)
    }

    /// get the next enumerated term of type t
    pub fn nextTypeEnum(&mut self, t: &TypeNode) -> Node {
        let tep = self.d_tep.clone();
        let te = self
            .d_teMap
            .entry(t.clone())
            .or_insert_with(|| TypeEnumerator::new(t, tep.as_ref()));
        if te.isFinished() {
            return Node::null();
        }
        let s = self.d_typeSet.entry(t.clone()).or_default();
        let mut n = te.star();
        while s.contains(&n) {
            te.inc();
            if te.isFinished() {
                return Node::null();
            }
            n = te.star();
        }
        s.insert(n.clone());
        // add all subterms of n to this set as well
        // this is necessary for parametric types whose values are constructed from
        // other types to ensure that we do not enumerate subterms of other
        // previously enumerated values
        let mut visited: HashSet<TNode> = HashSet::default();
        self.addSubTerms(&n, &mut visited, None);
        if let Some(te) = self.d_teMap.get_mut(t) {
            te.inc();
        }
        n
    }

    pub fn empty(&self) -> bool {
        self.d_typeSet.is_empty()
    }

    pub fn begin(&self) -> impl Iterator<Item = (&TypeNode, &BTreeSet<Node>)> {
        self.d_typeSet.iter()
    }

    /// add all sub-terms of n to the sets of this class
    ///
    /// If topLevel is true, then we add strict subterms only.
    ///
    /// Note that recursive traversal here is over enumerated expressions
    /// (very low expression depth).
    fn addSubTerms(&mut self, n: &TNode, visited: &mut HashSet<TNode>, topLevel: Option<bool>) {
        let topLevel = topLevel.unwrap_or(true);
        if visited.insert(n.clone()) {
            if !topLevel {
                self.add(&n.getType(None), n);
            }
            for c in n.begin() {
                self.addSubTerms(c, visited, Some(false));
            }
        }
    }
}
