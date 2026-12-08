//! Port of src/util/uninterpreted_sort_value.{h,cpp}.
//!
//! Representation of constants of uninterpreted sorts.
//!
//! Not yet ported: `operator<<` and `getSymbol`, which print a TypeNode
//! through printer/printer.

use std::cmp::Ordering;

use crate::Assert;
use crate::expr::type_node::TypeNode;
use crate::util::integer::Integer;

/// `operator==` compares the type and the index. The other comparisons are
/// cvc5's: `<` compares the type, then the index; `<=` holds when the type
/// is less or equal, whatever the index; `>` and `>=` negate `<=` and `<`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct UninterpretedSortValue {
    /// The type of the abstract value
    d_type: TypeNode,
    /// The index of the abstract value
    d_index: Integer,
}

impl UninterpretedSortValue {
    pub fn new(r#type: &TypeNode, index: &Integer) -> UninterpretedSortValue {
        Assert!(
            r#type.isUninterpretedSort(),
            "uninterpreted constants can only be created for uninterpreted sorts"
        );
        Assert!(
            *index >= 0,
            "index >= 0 required for abstract value, not `{}'",
            index.toString(None)
        );
        UninterpretedSortValue {
            d_type: r#type.clone(),
            d_index: index.clone(),
        }
    }

    pub fn getIndex(&self) -> &Integer {
        &self.d_index
    }

    pub fn getType(&self) -> &TypeNode {
        &self.d_type
    }
}

impl PartialOrd for UninterpretedSortValue {
    /// eikon: the order `<` and `==` give; `le`, `gt` and `ge` are cvc5's.
    fn partial_cmp(&self, val: &UninterpretedSortValue) -> Option<Ordering> {
        if self == val {
            Some(Ordering::Equal)
        } else if self.lt(val) {
            Some(Ordering::Less)
        } else {
            Some(Ordering::Greater)
        }
    }

    fn lt(&self, val: &UninterpretedSortValue) -> bool {
        self.getType() < val.getType()
            || (self.getType() == val.getType() && self.d_index < val.d_index)
    }

    fn le(&self, val: &UninterpretedSortValue) -> bool {
        self.getType() <= val.getType()
            || (self.getType() == val.getType() && self.d_index <= val.d_index)
    }

    fn gt(&self, val: &UninterpretedSortValue) -> bool {
        !self.le(val)
    }

    fn ge(&self, val: &UninterpretedSortValue) -> bool {
        !self.lt(val)
    }
}

/// Hash function for abstract values.
pub struct UninterpretedSortValueHashFunction;

impl UninterpretedSortValueHashFunction {
    pub fn hash(val: &UninterpretedSortValue) -> usize {
        val.getIndex().hash()
    }
}
