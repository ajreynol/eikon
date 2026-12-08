//! Port of src/expr/sort_to_term.{h,cpp}.
//!
//! Not yet ported: `operator<<`, which prints a TypeNode through
//! printer/printer.

use crate::expr::type_node::{TypeNode, TypeNodeHashFunction};

/// Sort-to-term utility, which is used to represent sorts as a term. Example
/// use cases of this include passing sorts to the arguments of skolems (e.g.
/// the n^th shared selector of a given datatype and selector type), or for
/// representing SMT-LIB version 3 terms, where sorts and terms can be freely
/// mixed.
///
/// `operator==` compares the types.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct SortToTerm {
    /// The type the constant represents
    d_type: TypeNode,
}

impl SortToTerm {
    /// Constructs an object representing a term corresponding to the specified
    /// type.
    pub fn new(sort: &TypeNode) -> SortToTerm {
        SortToTerm {
            d_type: sort.clone(),
        }
    }

    /// Get the type that this sort-to-term represents
    pub fn getType(&self) -> &TypeNode {
        &self.d_type
    }
}

pub struct SortToTermHashFunction;

impl SortToTermHashFunction {
    pub fn hash(stt: &SortToTerm) -> usize {
        TypeNodeHashFunction::hash(stt.getType())
    }
}
