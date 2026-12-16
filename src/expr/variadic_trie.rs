//! Port of src/expr/variadic_trie.{h,cpp}.

use std::collections::BTreeMap;

use crate::expr::node::Node;

/// A trie that stores data at undetermined depth. Storing data at
/// undetermined depth is in contrast to the NodeTrie (expr/node_trie.h), which
/// assumes all data is stored at a fixed depth.
///
/// Since data can be stored at any depth, we require both a d_children field
/// and a d_data field.
#[derive(Default)]
pub struct VariadicTrie {
    /// the children of this node
    pub d_children: BTreeMap<Node, VariadicTrie>,
    /// the data at this node
    pub d_data: Node,
}

impl VariadicTrie {
    /// Add data with identifier n indexed by i, return true if data is not
    /// already stored at the node indexed by i.
    pub fn add(&mut self, n: &Node, i: &[Node]) -> bool {
        let mut curr = self;
        for ic in i {
            curr = curr.d_children.entry(ic.clone()).or_default();
        }
        if curr.d_data.isNull() {
            curr.d_data = n.clone();
            return true;
        }
        false
    }

    /// Is there any data in this trie that is indexed by any subset of is?
    pub fn hasSubset(&self, is: &[Node]) -> bool {
        if !self.d_data.isNull() {
            return true;
        }
        for (n, c) in &self.d_children {
            if is.contains(n) && c.hasSubset(is) {
                return true;
            }
        }
        false
    }
}
