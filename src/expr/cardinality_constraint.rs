//! Port of src/expr/cardinality_constraint.{h,cpp}.
//!
//! The cardinality constraint operator.

use std::fmt;

use crate::base::ostream::{StreamOut, ostream};
use crate::expr::type_node::{TypeNode, TypeNodeHashFunction};
use crate::util::integer::Integer;
use crate::{AlwaysAssert, stream};

/// A cardinality constraint, handled in the cardinality extension of the UF
/// solver, used for finite model finding.
///
/// `operator==` and `operator!=` compare the type and the upper bound.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct CardinalityConstraint {
    /// The type that the cardinality constraint is for
    d_type: TypeNode,
    /// The upper bound on the cardinality of the above type
    d_ubound: Integer,
}

impl CardinalityConstraint {
    /// Constructs a cardinality constraint of the specified type, which should
    /// be an uninterpreted sort.
    pub fn new(r#type: &TypeNode, ub: &Integer) -> CardinalityConstraint {
        // eikon: cvc5's message also prints the type, which waits for
        // printer/printer.
        AlwaysAssert!(
            r#type.isUninterpretedSort(),
            "Unexpected cardinality constraints for "
        );
        CardinalityConstraint {
            d_type: r#type.clone(),
            d_ubound: ub.clone(),
        }
    }

    /// Get the type of the cardinality constraint
    pub fn getType(&self) -> &TypeNode {
        &self.d_type
    }

    /// Get the upper bound value of the cardinality constraint
    pub fn getUpperBound(&self) -> &Integer {
        &self.d_ubound
    }
}

/// `std::ostream& operator<<(std::ostream& out, const CardinalityConstraint&
/// cc)`
impl StreamOut for CardinalityConstraint {
    fn stream_out(&self, out: &mut dyn ostream) {
        stream!(
            out,
            "(_ fmf.card ",
            self.getType(),
            " ",
            self.getUpperBound(),
            ')'
        );
    }
}

pub struct CardinalityConstraintHashFunction;

impl CardinalityConstraintHashFunction {
    pub fn hash(cc: &CardinalityConstraint) -> usize {
        TypeNodeHashFunction::hash(cc.getType()).wrapping_mul(cc.getUpperBound().hash())
    }
}

/// A combined cardinality constraint, handled in the cardinality extension of
/// the UF solver, used for finite model finding for bounding the sum of
/// cardinalities of all uninterpreted sorts.
///
/// `operator==` and `operator!=` compare the upper bound.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct CombinedCardinalityConstraint {
    /// The upper bound on the cardinality of the above type
    d_ubound: Integer,
}

impl CombinedCardinalityConstraint {
    /// Constructs a cardinality constraint of the specified type, which should
    /// be an uninterpreted sort.
    pub fn new(ub: &Integer) -> CombinedCardinalityConstraint {
        CombinedCardinalityConstraint {
            d_ubound: ub.clone(),
        }
    }

    /// Get the upper bound value of the cardinality constraint
    pub fn getUpperBound(&self) -> &Integer {
        &self.d_ubound
    }
}

/// `std::ostream& operator<<(std::ostream& out, const
/// CombinedCardinalityConstraint& cc)`
impl fmt::Display for CombinedCardinalityConstraint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "fmf.card({})", self.getUpperBound())
    }
}

pub struct CombinedCardinalityConstraintHashFunction;

impl CombinedCardinalityConstraintHashFunction {
    pub fn hash(cc: &CombinedCardinalityConstraint) -> usize {
        cc.getUpperBound().hash()
    }
}
