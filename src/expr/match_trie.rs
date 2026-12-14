//! Port of src/expr/match_trie.{h,cpp}: NotifyMatch, which NaryMatchTrie
//! notifies. Not yet ported: MatchTrie, which the SyGuS candidate rewrite
//! filter and quantifier instantiation use.

use crate::expr::node::Node;

/// A virtual class for notifications regarding matches.
pub trait NotifyMatch {
    /// A notification that s is equal to n * { vars -> subs }. This function
    /// should return false if we do not wish to be notified of further matches.
    fn notify(&mut self, s: Node, n: Node, vars: &mut Vec<Node>, subs: &mut Vec<Node>) -> bool;
}
