//! Port of src/expr/ascription_type.{h,cpp}.
//!
//! A class representing a type ascription.
//!
//! Not yet ported: `operator<<`, which prints a TypeNode through
//! printer/printer.

use crate::expr::type_node::{TypeNode, TypeNodeHashFunction};

/// A class used to parameterize a type ascription.  For example,
/// "nil :: list<nat>" is an expression of kind APPLY_TYPE_ASCRIPTION.
/// The parameter is an ASCRIPTION_TYPE-kinded expression with an
/// AscriptionType payload.  (Essentially, all of this is a way to
/// coerce a Type into the expression tree.)
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct AscriptionType {
    /// The type
    d_type: TypeNode,
}

impl AscriptionType {
    pub fn new(t: TypeNode) -> AscriptionType {
        AscriptionType { d_type: t }
    }

    pub fn getType(&self) -> TypeNode {
        self.d_type.clone()
    }
}

/// A hash function for type ascription operators.
pub struct AscriptionTypeHashFunction;

impl AscriptionTypeHashFunction {
    pub fn hash(at: &AscriptionType) -> usize {
        TypeNodeHashFunction::hash(&at.getType())
    }
}
