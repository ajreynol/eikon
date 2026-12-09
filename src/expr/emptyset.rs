//! Port of src/expr/emptyset.{h,cpp}.

use crate::base::ostream::{StreamOut, ostream};
use crate::expr::type_node::{TypeNode, TypeNodeHashFunction};
use crate::stream;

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

/// `std::ostream& operator<<(std::ostream& out, const EmptySet& asa)`
impl StreamOut for EmptySet {
    fn stream_out(&self, out: &mut dyn ostream) {
        stream!(out, "emptyset(", self.getType(), ')');
    }
}

pub struct EmptySetHashFunction;

impl EmptySetHashFunction {
    pub fn hash(es: &EmptySet) -> usize {
        TypeNodeHashFunction::hash(es.getType())
    }
}
