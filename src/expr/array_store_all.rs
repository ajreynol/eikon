//! Port of src/expr/array_store_all.{h,cpp}.
//!
//! Representation of a constant array (an array in which the element is the
//! same for all indices).

use crate::base::ostream::{StreamOut, ostream};
use crate::stream;
use std::cmp::Ordering;

use crate::Assert;
use crate::expr::node::Node;
use crate::expr::node::NodeHashFunction;
use crate::expr::type_node::TypeNode;
use crate::expr::type_node::TypeNodeHashFunction;

/// `operator==` and `operator!=` compare the type and the value; `operator<`
/// and the other comparisons compare them in that order (`PartialOrd`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ArrayStoreAll {
    d_type: TypeNode,
    d_value: Node,
}

impl ArrayStoreAll {
    /// @throws IllegalArgumentException if `type` is not an array or if `expr` is
    /// not a constant of type `type`.
    pub fn new(r#type: &TypeNode, value: &Node) -> ArrayStoreAll {
        // this check is stronger than the assertion check in the expr manager that
        // ArrayTypes are actually array types
        // because this check is done in production builds too
        Assert!(
            r#type.isArray(),
            "array store-all constants can only be created for array types"
        );
        // Assert(value.getType() == type.getArrayConstituentType()) and
        // Assert(value.isConst()): wait for expr/type_checker.

        // Delay allocation until the checks above have been performed. If these
        // fail, the memory for d_type and d_value should not leak. The alternative
        // is catch, delete and re-throw.
        ArrayStoreAll {
            d_type: r#type.clone(),
            d_value: value.clone(),
        }
    }

    pub fn getType(&self) -> &TypeNode {
        &self.d_type
    }

    pub fn getValue(&self) -> &Node {
        &self.d_value
    }
}

impl PartialOrd for ArrayStoreAll {
    fn partial_cmp(&self, asa: &ArrayStoreAll) -> Option<Ordering> {
        Some(
            self.getType()
                .cmp(asa.getType())
                .then_with(|| self.getValue().cmp(asa.getValue())),
        )
    }
}

/// `std::ostream& operator<<(std::ostream& out, const ArrayStoreAll& asa)`
impl StreamOut for ArrayStoreAll {
    fn stream_out(&self, out: &mut dyn ostream) {
        stream!(
            out,
            "__array_store_all__(",
            self.getType(),
            ", ",
            self.getValue(),
            ')'
        );
    }
}

/// Hash function for the ArrayStoreAll constants.
pub struct ArrayStoreAllHashFunction;

impl ArrayStoreAllHashFunction {
    pub fn hash(asa: &ArrayStoreAll) -> usize {
        TypeNodeHashFunction::hash(asa.getType())
            .wrapping_mul(NodeHashFunction::hash(asa.getValue()))
    }
}
