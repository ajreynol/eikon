//! Port of src/theory/quantifiers/sygus/type_node_id_trie.{h,cpp}.
//!
//! Defines a trie that assigns identifiers to nodes indexed by lists of
//! types.
//!
//! eikon: `std::map` is a `BTreeMap`, which orders types by id as cvc5's
//! `operator<` does.

use std::collections::BTreeMap;

use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;

/// A trie that indexes types by lists of types, and assigns identifiers to
/// the nodes it stores.
#[derive(Default)]
pub struct TypeNodeIdTrie {
    /// children of this node
    pub d_children: BTreeMap<TypeNode, TypeNodeIdTrie>,
    /// the data stored at this node
    pub d_data: Vec<Node>,
}

impl TypeNodeIdTrie {
    /// add v to this trie, indexed by types
    pub fn add(&mut self, v: &Node, types: &[TypeNode]) {
        let mut tnt = self;
        for t in types {
            tnt = tnt.d_children.entry(t.clone()).or_default();
        }
        tnt.d_data.push(v.clone());
    }

    /// Assign each node in this trie an identifier such that
    /// assign[v1] = assign[v2] iff v1 and v2 are indexed by the same values.
    pub fn assignIds(&self, assign: &mut BTreeMap<Node, u32>, idCount: &mut u32) {
        if !self.d_data.is_empty() {
            for v in &self.d_data {
                assign.insert(v.clone(), *idCount);
            }
            *idCount += 1;
        }
        for c in self.d_children.values() {
            c.assignIds(assign, idCount);
        }
    }
}
