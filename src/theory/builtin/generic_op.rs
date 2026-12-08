//! Port of src/theory/builtin/generic_op.{h,cpp}.
//!
//! Generic operator.
//!
//! Not yet ported: `getIndicesForOperator`, `getOperatorForIndices` and
//! `getConcreteApp`, which need the floating-point payloads, expr/dtype and
//! theory/evaluator, and `operator<<`, which prints a Kind through
//! printer/printer.

use crate::expr::kind::{Kind, KindHashFunction};

/// The payload for abstract types, which carries a kind specifying the kind
/// of type this abstract type abstracts.
///
/// `operator==` compares the kinds.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct GenericOp {
    /// The kind of indexed operator this operator represents
    d_kind: Kind,
}

impl GenericOp {
    pub fn new(k: Kind) -> GenericOp {
        GenericOp { d_kind: k }
    }

    /// Return the kind of indexed operator this operator represents
    pub fn getKind(&self) -> Kind {
        self.d_kind
    }

    /// Is k a kind that is an indexed operator?
    pub fn isIndexedOperatorKind(k: Kind) -> bool {
        Self::isNumeralIndexedOperatorKind(k) || k == Kind::APPLY_UPDATER || k == Kind::APPLY_TESTER
    }

    /// Is k a kind that is an indexed operator?
    pub fn isNumeralIndexedOperatorKind(k: Kind) -> bool {
        k == Kind::DIVISIBLE
            || k == Kind::REGEXP_LOOP
            || k == Kind::REGEXP_REPEAT
            || k == Kind::BITVECTOR_EXTRACT
            || k == Kind::BITVECTOR_REPEAT
            || k == Kind::BITVECTOR_ZERO_EXTEND
            || k == Kind::BITVECTOR_SIGN_EXTEND
            || k == Kind::BITVECTOR_ROTATE_LEFT
            || k == Kind::BITVECTOR_ROTATE_RIGHT
            || k == Kind::INT_TO_BITVECTOR
            || k == Kind::BITVECTOR_BIT
            || k == Kind::IAND
            || k == Kind::FLOATINGPOINT_TO_FP_FROM_FP
            || k == Kind::FLOATINGPOINT_TO_FP_FROM_IEEE_BV
            || k == Kind::FLOATINGPOINT_TO_FP_FROM_SBV
            || k == Kind::FLOATINGPOINT_TO_FP_FROM_REAL
            || k == Kind::FLOATINGPOINT_TO_FP_FROM_UBV
            || k == Kind::FLOATINGPOINT_TO_SBV
            || k == Kind::FLOATINGPOINT_TO_UBV
            || k == Kind::FLOATINGPOINT_TO_SBV_TOTAL
            || k == Kind::FLOATINGPOINT_TO_UBV_TOTAL
            || k == Kind::RELATION_AGGREGATE
            || k == Kind::RELATION_PROJECT
            || k == Kind::RELATION_GROUP
            || k == Kind::TABLE_PROJECT
            || k == Kind::RELATION_TABLE_JOIN
            || k == Kind::TABLE_AGGREGATE
            || k == Kind::TABLE_JOIN
            || k == Kind::TABLE_GROUP
    }
}

/// Hash function for the GenericOp objects.
pub struct GenericOpHashFunction;

impl GenericOpHashFunction {
    pub fn hash(op: &GenericOp) -> usize {
        KindHashFunction::hash(&op.getKind())
    }
}
