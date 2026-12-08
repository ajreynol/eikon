//! Port of src/theory/builtin/abstract_type.{h,cpp}.
//!
//! Payload class for abstract types.
//!
//! Not yet ported: `operator<<`, which prints a Kind through
//! printer/printer.

use crate::expr::kind::{Kind, KindHashFunction};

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

/// Hash function for the AbstractType objects.
pub struct AbstractTypeHashFunction;

impl AbstractTypeHashFunction {
    pub fn hash(op: &AbstractType) -> usize {
        KindHashFunction::hash(&op.getKind())
    }
}
