//! Port of src/theory/quantifiers/ematching/trigger_trie.{h,cpp}.
//!
//! trigger trie class
//!
//! eikon: the trie owns its triggers, as `Rc`s (they are also handed to the
//! strategies, which cvc5 gives the raw pointer), so it needs no destructor.

use std::collections::BTreeMap;
use std::rc::Rc;

use crate::expr::node::Node;
use crate::theory::quantifiers::ematching::trigger::Trigger;

/// A trie of triggers.
///
/// This class is used to cache all Trigger objects that are generated in the
/// current context. We index Triggers in this data structure based on the
/// value of Trigger::d_nodes. When a Trigger is added to this data structure,
/// this Trie maintains the invariant that d_tr[0] is the trigger with the
/// smallest number of nodes (that is, the trigger with fewest terms).
#[derive(Default)]
pub struct TriggerTrie {
    /// The trigger at this node in the trie.
    d_tr: Vec<Rc<Trigger>>,
    /// The children of this node in the trie.
    d_children: BTreeMap<Node, TriggerTrie>,
}

impl TriggerTrie {
    pub fn new() -> Self {
        Self::default()
    }

    /// This returns a Trigger t that is indexed by nodes, or nullptr otherwise.
    pub fn getTrigger(&self, nodes: &[Node]) -> Option<Rc<Trigger>> {
        let mut temp: Vec<Node> = nodes.to_vec();
        temp.sort();
        let mut tt: &TriggerTrie = self;
        for n in &temp {
            match tt.d_children.get(n) {
                None => {
                    return None;
                }
                Some(itt) => {
                    tt = itt;
                }
            }
        }
        tt.d_tr.first().cloned()
    }

    /// This adds t to the trie, indexed by nodes. In typical use cases, nodes is
    /// t->d_nodes.
    pub fn addTrigger(&mut self, nodes: &[Node], t: Rc<Trigger>) {
        let mut temp: Vec<Node> = nodes.to_vec();
        temp.sort();
        let mut tt: &mut TriggerTrie = self;
        for n in temp {
            tt = tt.d_children.entry(n).or_default();
        }
        tt.d_tr.push(t);
    }
}
