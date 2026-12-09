//! Port of src/expr/sort_to_term.{h,cpp}.

use crate::base::ostream::{StreamOut, ostream};
use crate::expr::type_node::{TypeNode, TypeNodeHashFunction};
use crate::stream;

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

/// `std::ostream& operator<<(std::ostream& out, const SortToTerm& asa)`
impl StreamOut for SortToTerm {
    fn stream_out(&self, out: &mut dyn ostream) {
        stream!(out, "sort_to_term(", self.getType(), ')');
    }
}

pub struct SortToTermHashFunction;

impl SortToTermHashFunction {
    pub fn hash(stt: &SortToTerm) -> usize {
        TypeNodeHashFunction::hash(stt.getType())
    }
}
