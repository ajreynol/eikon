//! Port of src/expr/node_trie_algorithm.{h,cpp}.

use crate::Assert;
use crate::expr::node::TNode;
use crate::expr::node_trie::TNodeTrie;

/// A virtual base class for the algorithm below.
pub trait NodeTriePathPairProcessCallback {
    /// Whether to consider a pair in paths in a trie
    fn considerPath(&self, a: &TNode, b: &TNode) -> bool;
    /// Process leaves
    fn processData(&self, fa: &TNode, fb: &TNode);
}

/// Given a TNode trie of arity n, this calls ntpc.processData(fa, fb) on all
/// pairs of distinct leaves fa and fb in t at paths [fa1, ..., fan] and
/// [fb1, ..., fbn] in t such that ntpc.considerPath(fai, fbi) returns true for
/// all i = 1, ..., n.
///
/// A common use case for this algorithm is computing the care graph for theory
/// combination.
pub fn nodeTriePathPairProcess(
    t: &TNodeTrie,
    arity: usize,
    ntpc: &dyn NodeTriePathPairProcessCallback,
) {
    let mut visit: Vec<(&TNodeTrie, Option<&TNodeTrie>, usize)> = vec![(t, None, 0)];
    while let Some((t1, t2, depth)) = visit.pop() {
        if depth == arity {
            // We are at the leaves. If we split the path, process the data.
            if let Some(t2) = t2 {
                ntpc.processData(&t1.getData(), &t2.getData());
            }
        } else {
            match t2 {
                None => {
                    // we are exploring paths with a common prefix
                    if depth < (arity - 1) {
                        // continue exploring paths with common prefix, internal to each child
                        for c in t1.d_data.values() {
                            visit.push((c, None, depth + 1));
                        }
                    }
                    // consider splitting the path at this node
                    let mut it = t1.d_data.iter();
                    while let Some((k, c)) = it.next() {
                        for (k2, c2) in it.clone() {
                            if ntpc.considerPath(k, k2) {
                                visit.push((c, Some(c2), depth + 1));
                            }
                        }
                    }
                }
                Some(t2) => {
                    Assert!(!std::ptr::eq(t1, t2));
                    // considering two different paths, take the product of their children
                    for (k1, c1) in &t1.d_data {
                        for (k2, c2) in &t2.d_data {
                            if ntpc.considerPath(k1, k2) {
                                visit.push((c1, Some(c2), depth + 1));
                            }
                        }
                    }
                }
            }
        }
    }
}
