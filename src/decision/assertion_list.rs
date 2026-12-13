//! Port of src/decision/assertion_list.{h,cpp}. Safe mode leaves the expert
//! `jh-rlv-order` option off, so assertions keep their insertion order.

use crate::Assert;
use crate::context::cdlist::CDList;
use crate::context::cdo::CDO;
use crate::context::context::Context;
use crate::{Node, TNode};

/// The assertions and the cursor can belong to different contexts. Input
/// assertions live in the user context, while the cursor follows SAT search.
pub struct AssertionList {
    d_assertions: CDList<Node>,
    d_assertionIndex: CDO<usize>,
}

impl AssertionList {
    pub fn new(ac: &Context, ic: &Context) -> Self {
        Self {
            d_assertions: CDList::new(ac, None, None),
            d_assertionIndex: CDO::new(ic, None),
        }
    }

    pub fn presolve(&self) {
        self.d_assertionIndex.set(&0);
    }

    pub fn addAssertion(&self, n: &TNode) {
        self.d_assertions.push_back(&Node::from(n));
    }

    pub fn getNextAssertion(&self) -> TNode {
        let fromIndex = *self.d_assertionIndex.get();
        Assert!(fromIndex <= self.size());
        if fromIndex == self.size() {
            return TNode::null();
        }
        self.d_assertionIndex.set(&(fromIndex + 1));
        TNode::from(&*self.d_assertions.index(fromIndex))
    }

    pub fn size(&self) -> usize {
        self.d_assertions.size()
    }
}
