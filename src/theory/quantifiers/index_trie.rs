//! Port of src/theory/quantifiers/index_trie.{h,cpp}.
//!
//! Implementation of a trie that store subsets of tuples of term indices
//! that are not yielding useful instantiations. of quantifier instantiation.
//! This is used in the term_tuple_enumerator.
//!
//! cvc5's null node pointers, which stand for subtrees that match everything,
//! are `None`s; freeing them is dropping their `Box`es, so `freeRec` is left
//! out.

use crate::Assert;
use crate::expr::node::Node;

/// A single node of the IndexTrie.
#[derive(Default)]
pub struct IndexTrieNode {
    pub d_children: Vec<(Node, Option<Box<IndexTrieNode>>)>,
    pub d_blank: Option<Box<IndexTrieNode>>,
}

/// Trie of Nodes, used to check for subsequence membership.
///
/// The data structure stores tuples of indices where some elements may be
/// left blank. The objective is to enable checking whether a given, completely
/// filled in, tuple has a  sub-tuple  present in the data structure.  This is
/// used in the term tuple enumeration (term_tuple_enumerator.cpp) to store
/// combinations of terms that had yielded a useless instantiation  and
/// therefore should not be repeated.  Hence, we are always assuming that all
/// tuples have the same number of elements.
///
/// So for instance, if the data structure contains (_, 1, _, 3),  any  given
/// tuple that contains 1 and 3 on second and forth position, respectively,
/// would match.
///
/// The data structure behaves essentially as a traditional trie. Each tuple
/// is treated as a sequence of integers with a special symbol for blank,
/// which is in fact stored  in a special  child (member d_blank).  As a small
/// optimization, a suffix containing only blanks is represented by  the empty
/// subtree, i.e., a null pointer.
///
/// Additionally, this class accepts membership queries involving null nodes,
/// which are interpreted as requiring that all possible values of the node at
/// that position are contained. For example, writing `_` for null:
/// (_, 1, 2, 3) is contained in (_, 1, _, 3)
/// (1, 1, _, 3) is contained in (_, 1, _, 3)
/// (_, 2, _, _) is not contained in (_, 1, _, 3)
/// (_, 1, 2, 3) is not contained in (0, 1, _, 3)
pub struct IndexTrie {
    /// ignore tuples with no blanks in the add method
    d_ignoreFullySpecified: bool,
    /// the root of the trie, becomes null, if all tuples should match
    d_root: Option<Box<IndexTrieNode>>,
}

impl IndexTrie {
    /// Construct the trie,  if the argument ignoreFullySpecified is true,
    /// the data structure will  store only data structure containing at least
    /// one blank.
    pub fn new(ignoreFullySpecified: Option<bool>) -> Self {
        Self {
            d_ignoreFullySpecified: ignoreFullySpecified.unwrap_or(true),
            d_root: Some(Box::default()),
        }
    }

    /// Add a tuple of values into the trie  masked by a bitmask, i.e.\
    /// position i is considered blank iff mask[i] is false.
    pub fn add(&mut self, mask: &[bool], values: &[Node]) {
        let cardinality = mask.iter().filter(|b| **b).count();
        if self.d_ignoreFullySpecified && cardinality == mask.len() {
            return;
        }
        let root = self.d_root.take();
        self.d_root = Self::addRec(root, 0, cardinality, mask, values);
    }

    /// Check if the given set of indices is subsumed by something present in
    /// the trie. If it is subsumed, give the maximum non-blank index.
    pub fn find(&self, members: &[Node], nonBlankLength: &mut usize) -> bool {
        *nonBlankLength = 0;
        Self::findRec(self.d_root.as_deref(), 0, members, nonBlankLength)
    }

    /// Auxiliary recursive function for finding  subsuming tuple.
    fn findRec(
        n: Option<&IndexTrieNode>,
        index: usize,
        members: &[Node],
        nonBlankLength: &mut usize,
    ) -> bool {
        let Some(n) = n else {
            return true; // all elements of members matched
        };
        if index >= members.len() {
            return true; // all elements of members matched
        }
        if n.d_blank.is_some()
            && Self::findRec(n.d_blank.as_deref(), index + 1, members, nonBlankLength)
        {
            return true; // found in the blank branch
        }
        if members[index].isNull() {
            // null is interpreted as "any", must have found in the blank branch
            return false;
        }
        *nonBlankLength = index + 1;
        for c in &n.d_children {
            if c.0 == members[index]
                && Self::findRec(c.1.as_deref(), index + 1, members, nonBlankLength)
            {
                return true; // found in the matching subtree
            }
        }
        false
    }

    /// Add master values  starting from index  to a given subtree. The
    /// cardinality represents the number of non-blank elements left.
    fn addRec(
        n: Option<Box<IndexTrieNode>>,
        index: usize,
        cardinality: usize,
        mask: &[bool],
        values: &[Node],
    ) -> Option<Box<IndexTrieNode>> {
        let mut n = n?; // this tree matches everything, no point to add
        if cardinality == 0 {
            // all blanks, all strings match
            return None;
        }
        Assert!(index < mask.len());
        if !mask[index] {
            // blank position in the added vector
            let blank = n.d_blank.take().unwrap_or_default();
            n.d_blank = Self::addRec(Some(blank), index + 1, cardinality, mask, values);
            return Some(n);
        }
        Assert!(cardinality != 0);
        Assert!(!values[index].isNull());
        for edge in n.d_children.iter_mut() {
            if edge.0 == values[index] {
                // value already amongst the children
                let child = edge.1.take();
                edge.1 = Self::addRec(child, index + 1, cardinality - 1, mask, values);
                return Some(n);
            }
        }
        // new child needs to be added
        let child = Self::addRec(
            Some(Box::default()),
            index + 1,
            cardinality - 1,
            mask,
            values,
        );
        n.d_children.push((values[index].clone(), child));
        Some(n)
    }
}
