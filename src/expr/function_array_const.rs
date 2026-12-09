//! Port of src/expr/function_array_const.{h,cpp}.
//!
//! Function array constant, which is an almost constant function.

use crate::base::ostream::{StreamOut, ostream};
use crate::stream;
use std::cmp::Ordering;

use crate::expr::node::{Node, NodeHashFunction};
use crate::expr::type_node::{TypeNode, TypeNodeHashFunction};

/// eikon: a function of function_array_const.cpp, not declared in its header.
#[allow(dead_code)]
fn isFunctionCompatibleWithArray(ftype: &TypeNode, atype: &TypeNode) -> bool {
    if !ftype.isFunction() {
        return false;
    }
    let argTypes = ftype.getArgTypes();
    let mut atc = atype.clone();
    for argType in &argTypes {
        if !atc.isArray() || *argType != atc.getArrayIndexType() {
            return false;
        }
        atc = atc.getArrayConstituentType();
    }
    true
}

/// A function array constant is the canonical form of an almost constant
/// function. It relies on the fact that array constants have a canonical
/// form.
///
/// `operator==` and `operator!=` compare the type and the array value;
/// `operator<` and the other comparisons compare them in that order
/// (`PartialOrd`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct FunctionArrayConst {
    /// The (function) type (-> T1 T2 ... Tn T)
    d_type: TypeNode,
    /// The value, which has type (Array T1 (Array T2 .. (Array Tn T)))
    d_avalue: Node,
}

impl FunctionArrayConst {
    /// Constructor
    ///
    /// @param type The function type of this function array constant
    /// @param avalue The array value of this function array constant
    ///
    /// It should be the case that avalue is a constant array. It further
    /// more should be the case that if avalue has type
    ///    (Array T1 (Array T2 .. (Array Tn T)))
    /// then type should be
    ///    (-> T1 T2 ... Tn T)
    /// Note that T may itself be an array, e.g. for functions returning arrays.
    pub fn new(r#type: &TypeNode, avalue: &Node) -> FunctionArrayConst {
        // Assert(avalue.isConst()), Assert(avalue.getType().isArray()) and
        // Assert(isFunctionCompatibleWithArray(type, avalue.getType())):
        // wait for expr/type_checker.
        FunctionArrayConst {
            d_type: r#type.clone(),
            d_avalue: avalue.clone(),
        }
    }

    pub fn getType(&self) -> &TypeNode {
        &self.d_type
    }

    pub fn getArrayValue(&self) -> &Node {
        &self.d_avalue
    }
}

impl PartialOrd for FunctionArrayConst {
    fn partial_cmp(&self, fc: &FunctionArrayConst) -> Option<Ordering> {
        Some(
            self.getType()
                .cmp(fc.getType())
                .then_with(|| self.getArrayValue().cmp(fc.getArrayValue())),
        )
    }
}

/// `std::ostream& operator<<(std::ostream& out, const FunctionArrayConst& fc)`
impl StreamOut for FunctionArrayConst {
    fn stream_out(&self, out: &mut dyn ostream) {
        stream!(
            out,
            "__function_constant(",
            self.getType(),
            ", ",
            self.getArrayValue(),
            ')'
        );
    }
}

/// Hash function for the FunctionArrayConst constants.
pub struct FunctionArrayConstHashFunction;

impl FunctionArrayConstHashFunction {
    pub fn hash(fc: &FunctionArrayConst) -> usize {
        TypeNodeHashFunction::hash(fc.getType())
            .wrapping_mul(NodeHashFunction::hash(fc.getArrayValue()))
    }
}
