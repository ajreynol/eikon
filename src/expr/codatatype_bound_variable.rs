//! Port of src/expr/codatatype_bound_variable.{h,cpp}.
//!
//! Representation of bound variables in codatatype values.
//!
//! Not yet ported: `operator<<`, which prints a TypeNode through
//! printer/printer.

use std::cmp::Ordering;

use crate::Assert;
use crate::expr::type_node::{TypeNode, TypeNodeHashFunction};
use crate::util::integer::Integer;

/// In theory, codatatype values are represented in using a MU-notation form,
/// where recursive values may contain free constants indexed by their de Bruijn
/// indices. This is sometimes written:
///    MU x. (cons 0 x).
/// where the MU binder is label for a term position, which x references.
/// Instead of constructing an explicit MU binder (which is problematic for
/// canonicity), we use de Bruijn indices for representing bound variables,
/// whose index indicates the level in which it is nested. For example, we
/// represent the above value as:
///    (cons 0 @cbv_0)
/// In the above value, @cbv_0 is a pointer to its direct parent, so the above
/// value represents the infinite list (cons 0 (cons 0 (cons 0 ... ))).
/// Another example, the value:
///    (cons 0 (cons 1 @cbv_1))
/// @cbv_1 is pointer to the top most node of this value, so this is value
/// represents the infinite list (cons 0 (cons 1 (cons 0 (cons 1 ...)))). The
/// value:
///    (cons 0 (cons 1 @cbv_0))
/// on the other hand represents the lasso:
///    (cons 0 (cons 1 (cons 1 (cons 1 ... ))))
///
/// This class is used for representing the indexed bound variables in the above
/// values. It is considered a constant (isConst is true). However, constants
/// of codatatype type are normalized by the rewriter (see datatypes rewriter
/// normalizeCodatatypeConstant) to ensure their canonicity, via a variant
/// of Hopcroft's algorithm.
///
/// `operator==` and `operator!=` compare the type and the index; `operator<`
/// and the other comparisons compare them in that order (`PartialOrd`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct CodatatypeBoundVariable {
    d_type: TypeNode,
    d_index: Integer,
}

impl CodatatypeBoundVariable {
    pub fn new(r#type: &TypeNode, index: Integer) -> CodatatypeBoundVariable {
        // Assert(type.isCodatatype()): waits for expr/dtype.
        Assert!(
            index >= 0,
            "index >= 0 required for codatatype bound variable index, not `{}'",
            index.toString(None)
        );
        CodatatypeBoundVariable {
            d_type: r#type.clone(),
            d_index: index,
        }
    }

    pub fn getType(&self) -> &TypeNode {
        &self.d_type
    }

    pub fn getIndex(&self) -> &Integer {
        &self.d_index
    }
}

impl PartialOrd for CodatatypeBoundVariable {
    fn partial_cmp(&self, cbv: &CodatatypeBoundVariable) -> Option<Ordering> {
        Some(
            self.getType()
                .cmp(cbv.getType())
                .then_with(|| Ord::cmp(&self.d_index, &cbv.d_index)),
        )
    }
}

/// Hash function for codatatype bound variables.
pub struct CodatatypeBoundVariableHashFunction;

impl CodatatypeBoundVariableHashFunction {
    pub fn hash(cbv: &CodatatypeBoundVariable) -> usize {
        TypeNodeHashFunction::hash(cbv.getType()).wrapping_mul(cbv.getIndex().hash())
    }
}
