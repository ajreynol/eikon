//! Port of src/theory/arrays/skolem_cache.{h,cpp}.
//!
//! The arrays skolem cache, which provides static methods for constructing
//! skolems with witness forms. cvc5's class has only an empty constructor
//! besides its static method, so eikon's is a unit struct.

use crate::{Assert, AssertEqual, Kind, Node, NodeManager, SkolemId};

pub struct SkolemCache;

impl SkolemCache {
    pub fn new() -> Self {
        SkolemCache
    }

    /// Get the skolem correspoding to the index that witnesses the disequality
    /// deq between arrays a and b. The witness form of this skolem is:
    /// (witness ((x T)) (=> (not (= a b)) (not (= (select a x) (select b x)))))
    /// This skolem is unique for deq, calling this method will always return the
    /// same skolem over the lifetime of deq.
    pub fn getExtIndexSkolem(nm: &NodeManager, deq: &Node) -> Node {
        Assert!(deq.getKind() == Kind::NOT && deq[0].getKind() == Kind::EQUAL);
        let a = Node::from(&deq[0][0]);
        let b = Node::from(&deq[0][1]);
        Assert!(a.getType(None).isArray());
        AssertEqual!(b.getType(None), a.getType(None));
        // make the skolem, which is deterministic for a,b.
        let sm = nm.getSkolemManager();
        sm.mkSkolemFunction_cacheVals(SkolemId::ARRAY_DEQ_DIFF, &[a, b])
    }
}

impl Default for SkolemCache {
    fn default() -> Self {
        Self::new()
    }
}
