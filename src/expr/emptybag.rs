//! Port of src/expr/emptybag.{h,cpp}.
//!
//! Not yet ported: `operator<<`, which prints a TypeNode through
//! printer/printer.

use crate::expr::type_node::{TypeNode, TypeNodeHashFunction};

/// `operator==` compares the types.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct EmptyBag {
    d_type: TypeNode,
}

impl EmptyBag {
    /// Constructs an emptybag of the specified type. Note that the argument
    /// is the type of the bag itself, NOT the type of the elements.
    pub fn new(bagType: &TypeNode) -> EmptyBag {
        EmptyBag {
            d_type: bagType.clone(),
        }
    }

    pub fn getType(&self) -> &TypeNode {
        &self.d_type
    }
}

pub struct EmptyBagHashFunction;

impl EmptyBagHashFunction {
    pub fn hash(es: &EmptyBag) -> usize {
        TypeNodeHashFunction::hash(es.getType())
    }
}
