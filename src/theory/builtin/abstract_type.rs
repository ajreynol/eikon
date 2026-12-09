//! Port of src/theory/builtin/abstract_type.{h,cpp}.
//!
//! Payload class for abstract types.

use crate::base::ostream::{StreamOut, ostream};
use crate::expr::kind::{Kind, KindHashFunction};
use crate::stream;

/// The payload for abstract types, which carries a kind specifying the kind
/// of type this abstract type abstracts.
///
/// `operator==` compares the kinds.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct AbstractType {
    /// The kind of sort that this sort abstracts
    d_kind: Kind,
}

impl AbstractType {
    pub fn new(k: Kind) -> AbstractType {
        AbstractType { d_kind: k }
    }

    /// Return the kind of sort that this abstract type abstracts
    pub fn getKind(&self) -> Kind {
        self.d_kind
    }
}

/// `std::ostream& operator<<(std::ostream& out, const AbstractType& op)`
impl StreamOut for AbstractType {
    fn stream_out(&self, out: &mut dyn ostream) {
        stream!(out, "(AbstractType ", self.getKind(), ')');
    }
}

/// Hash function for the AbstractType objects.
pub struct AbstractTypeHashFunction;

impl AbstractTypeHashFunction {
    pub fn hash(op: &AbstractType) -> usize {
        KindHashFunction::hash(&op.getKind())
    }
}
