//! Port of src/theory/skolem_lemma.{h,cpp}: a lemma that defines a skolem.

use crate::proof::trust_node::{TrustNode, TrustNodeKind};
use crate::{Assert, Kind, Node};

/// A skolem lemma is a pair containing a trust node representing a lemma
/// and the skolem it is for. A common example would be the trust node
/// proving the lemma:
///    (ite C (= k A) (= k B))
/// and the skolem k.
///
/// Skolem lemmas can be used as a way of tracking the relevance of a lemma.
/// They can be used for things like term formula removal and preprocessing.
#[derive(Clone)]
pub struct SkolemLemma {
    /// The lemma, a trust node of kind LEMMA
    pub d_lemma: TrustNode,
    /// The skolem associated with that lemma
    pub d_skolem: Node,
}

impl SkolemLemma {
    /// Pair a trust node of kind LEMMA with its skolem.
    pub fn new(lem: TrustNode, k: Node) -> Self {
        Assert!(lem.getKind() == TrustNodeKind::LEMMA);
        Assert!(k.getKind() == Kind::SKOLEM);
        Self {
            d_lemma: lem,
            d_skolem: k,
        }
    }

    /// Get proven from the lemma
    pub fn getProven(&self) -> Node {
        self.d_lemma.getProven()
    }
}
