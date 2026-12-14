//! Port of src/expr/node_trie.{h,cpp}.
//!
//! eikon: `NodeTemplateTrie<ref_count>` is generic over the node type, `Node`
//! or `TNode` (`NodeTrie` and `TNodeTrie`), as `NodeTemplate<ref_count>` is
//! those two types (src/expr/node.rs). `debugPrint`, which writes to the
//! trace channel, is not ported (tracing is not).
//!
//! `std::map` is a `BTreeMap`, which drops its entries in key order where
//! libc++ frees its tree in post-order (docs/porting.md, "Order of
//! destruction"). A `TNodeTrie` holds no counted references, so its order
//! frees no nodes; the users of `NodeTrie`, which are not yet ported, are to
//! be checked when they are.

use std::collections::BTreeMap;

use crate::Assert;
use crate::expr::node::{Node, TNode};

/// NodeTemplate trie class
///
/// This is a trie data structure whose distinguishing feature is that it has
/// no "data" members and only references to children. The motivation for having
/// no data members is efficiency.
///
/// One use of this class is to represent "term indices" or a "signature tables"
/// for symbols with fixed arities. In this use case, we "index" terms by the
/// list of representatives of their arguments.
///
/// For example, consider the equivalence classes :
///
/// { a, d, f( d, c ), f( a, c ) }
/// { b, f( b, d ) }
/// { c, f( b, b ) }
///
/// where the first elements ( a, b, c ) are the representatives of these
/// classes. The NodeTemplateTrie t we may build for f is :
///
/// t :
///   t.d_data[a] :
///     t.d_data[a].d_data[c] :
///       t.d_data[a].d_data[c].d_data[f(d,c)] : (leaf)
///   t.d_data[b] :
///     t.d_data[b].d_data[b] :
///       t.d_data[b].d_data[b].d_data[f(b,b)] : (leaf)
///     t.d_data[b].d_data[a] :
///       t.d_data[b].d_data[a].d_data[f(b,d)] : (leaf)
///
/// Leaf nodes store the terms that are indexed by the arguments, for example
/// term f(d,c) is indexed by the representative arguments (a,c), and is stored
/// as a the (single) key in the data of t.d_data[a].d_data[c].
pub struct NodeTemplateTrie<N> {
    /// The children of this node.
    pub d_data: BTreeMap<N, NodeTemplateTrie<N>>,
}

impl<N> Default for NodeTemplateTrie<N> {
    fn default() -> Self {
        Self {
            d_data: BTreeMap::new(),
        }
    }
}

impl<N: Clone + Ord + Default + AsRef<TNode>> NodeTemplateTrie<N> {
    pub fn new() -> Self {
        Self::default()
    }

    /// For leaf nodes : does this node have data?
    pub fn hasData(&self) -> bool {
        !self.d_data.is_empty()
    }

    /// For leaf nodes : get the node corresponding to this leaf.
    pub fn getData(&self) -> N {
        self.d_data
            .keys()
            .next()
            .expect("getData of a trie without data")
            .clone()
    }

    /// Returns the term that is indexed by reps, if one exists, or
    /// or returns null otherwise.
    pub fn existsTerm(&self, reps: &[N]) -> N {
        let mut tnt = self;
        for r in reps {
            match tnt.d_data.get(r) {
                // didn't find this child, return null
                None => return N::default(),
                Some(child) => tnt = child,
            }
        }
        match tnt.d_data.keys().next() {
            None => N::default(),
            Some(n) => n.clone(),
        }
    }

    /// Returns the term that is previously indexed by reps, if one exists, or
    /// adds n to the trie, indexed by reps, and returns n.
    pub fn addOrGetTerm(&mut self, n: &N, reps: &[N]) -> N {
        let mut tnt = self;
        for r in reps {
            tnt = tnt.d_data.entry(r.clone()).or_default();
        }
        match tnt.d_data.keys().next() {
            None => {
                // Store n in d_data. This should be interpreted as the "data" and not as a
                // reference to a child.
                tnt.d_data.entry(n.clone()).or_default().clear();
                n.clone()
            }
            Some(m) => m.clone(),
        }
    }

    /// Returns false if a term is previously indexed by reps.
    /// Returns true if no term is previously indexed by reps,
    ///   and adds n to the trie, indexed by reps.
    pub fn addTerm(&mut self, n: &N, reps: &[N]) -> bool {
        self.addOrGetTerm(n, reps) == *n
    }

    /// Clear all data from this trie.
    pub fn clear(&mut self) {
        self.d_data.clear();
    }

    /// Is this trie empty?
    pub fn empty(&self) -> bool {
        self.d_data.is_empty()
    }

    /// Get leaves at the given depth, where depth>0. This argument is necessary
    /// since we do not know apriori the depth of where data occurs.
    ///
    /// If this trie stores applications of a function f, then depth should be set
    /// to the arity of f.
    ///
    /// Notice this method will never throw an assertion error, even if the
    /// depth is not set to the proper value. In particular, it will return
    /// the empty vector if the provided depth is larger than the actual depth,
    /// and will return internal nodes if the provided depth is less than the
    /// actual depth of the trie.
    pub fn getLeaves(&self, depth: usize) -> Vec<Node> {
        Assert!(depth > 0);
        let mut vec: Vec<Node> = Vec::new();
        let mut visit: Vec<(&NodeTemplateTrie<N>, usize)> = vec![(self, depth)];
        while let Some((curr, currDepth)) = visit.pop() {
            for (k, child) in &curr.d_data {
                if currDepth == 0 {
                    // we are at a leaf
                    vec.push(Node::from(k.as_ref()));
                    break;
                }
                visit.push((child, currDepth - 1));
            }
        }
        vec
    }
}

/// Reference-counted version of the above data structure
pub type NodeTrie = NodeTemplateTrie<Node>;
/// Non-reference-counted version of the above data structure
pub type TNodeTrie = NodeTemplateTrie<TNode>;
