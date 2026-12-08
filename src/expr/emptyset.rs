//! Port of src/expr/emptyset.{h,cpp}.
//!
//! Not yet ported: `operator<<`, which prints a TypeNode through
//! printer/printer.

use crate::expr::type_node::{TypeNode, TypeNodeHashFunction};

/// `operator==` compares the types.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct EmptySet {
    d_type: TypeNode,
}

impl EmptySet {
    /// Constructs an emptyset of the specified type. Note that the argument
    /// is the type of the set itself, NOT the type of the elements.
    pub fn new(setType: &TypeNode) -> EmptySet {
        EmptySet {
            d_type: setType.clone(),
        }
    }

    pub fn getType(&self) -> &TypeNode {
        &self.d_type
    }
}

pub struct EmptySetHashFunction;

impl EmptySetHashFunction {
    pub fn hash(es: &EmptySet) -> usize {
        TypeNodeHashFunction::hash(es.getType())
    }
}
