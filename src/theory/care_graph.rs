//! Port of src/theory/care_graph.h.

use std::cmp::Ordering;
use std::collections::BTreeSet;

use crate::TNode;
use crate::theory::theory_id::TheoryId;

/// A (ordered) pair of terms a theory cares about.
#[derive(Clone)]
pub struct CarePair {
    pub d_a: TNode,
    pub d_b: TNode,
    pub d_theory: TheoryId,
}

impl CarePair {
    pub fn new(a: &TNode, b: &TNode, theory: TheoryId) -> Self {
        Self {
            d_a: if a < b { a.clone() } else { b.clone() },
            d_b: if a < b { b.clone() } else { a.clone() },
            d_theory: theory,
        }
    }
}

impl PartialEq for CarePair {
    fn eq(&self, other: &CarePair) -> bool {
        (self.d_theory == other.d_theory) && (self.d_a == other.d_a) && (self.d_b == other.d_b)
    }
}

impl Eq for CarePair {}

impl Ord for CarePair {
    fn cmp(&self, other: &CarePair) -> Ordering {
        self.d_theory
            .cmp(&other.d_theory)
            .then_with(|| self.d_a.cmp(&other.d_a))
            .then_with(|| self.d_b.cmp(&other.d_b))
    }
}

impl PartialOrd for CarePair {
    fn partial_cmp(&self, other: &CarePair) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// A set of care pairs.
pub type CareGraph = BTreeSet<CarePair>;
