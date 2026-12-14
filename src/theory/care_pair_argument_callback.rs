//! Port of src/theory/care_pair_argument_callback.{h,cpp}.

use std::rc::Weak;

use crate::base::pointer::Pointer;
use crate::expr::node::TNode;
use crate::expr::node_trie_algorithm::NodeTriePathPairProcessCallback;
use crate::theory::theory::Theory;

/// The standard callback for computing the care pairs from a node trie.
pub struct CarePairArgumentCallback {
    /// Reference to theory
    d_theory: Weak<dyn Theory>,
}

impl CarePairArgumentCallback {
    pub fn new(t: &Weak<dyn Theory>) -> Self {
        Self {
            d_theory: t.clone(),
        }
    }
}

impl NodeTriePathPairProcessCallback for CarePairArgumentCallback {
    /// Call on the arguments a and b of two function applications we are
    /// computing care pairs for. Returns true if a and b are not already
    /// disequal according to theory combination (Theory::areCareDisequal).
    fn considerPath(&self, a: &TNode, b: &TNode) -> bool {
        // builtin cases for when a is clearly equal/disequal to b
        if a == b {
            return true;
        }
        if a.isConst() && b.isConst() {
            return false;
        }
        // interested in finding pairs that are not disequal
        !self.d_theory.get().areCareDisequal(a, b)
    }

    /// Called when we have two function applications that do not have pairs
    /// of disequal arguments at any position. We call Theory::processCarePairArgs
    /// to add all relevant care pairs.
    fn processData(&self, fa: &TNode, fb: &TNode) {
        self.d_theory.get().processCarePairArgs(fa, fb);
    }
}
