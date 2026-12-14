//! Port of src/theory/assertion.{h,cpp}.

use crate::base::ostream::{StreamOut, ostream};
use crate::{Node, TNode, stream};

/// Information about an assertion for the theories.
#[derive(Clone)]
pub struct Assertion {
    /// The assertion expression.
    pub d_assertion: Node,
    /// Has this assertion been preregistered with this theory.
    pub d_isPreregistered: bool,
}

impl Assertion {
    pub fn new(assertion: &TNode, isPreregistered: bool) -> Self {
        Self {
            d_assertion: Node::from(assertion),
            d_isPreregistered: isPreregistered,
        }
    }
}

/// Convert the assertion to a Node.
impl From<&Assertion> for Node {
    fn from(a: &Assertion) -> Node {
        a.d_assertion.clone()
    }
}

impl StreamOut for Assertion {
    fn stream_out(&self, out: &mut dyn ostream) {
        stream!(out, self.d_assertion);
    }
}
