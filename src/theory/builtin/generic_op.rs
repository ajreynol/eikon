//! Port of src/theory/builtin/generic_op.{h,cpp}.
//!
//! Generic operator.
//!
//! Not yet ported: `getIndicesForOperator`, `getOperatorForIndices` and
//! `getConcreteApp`, which need expr/dtype and theory/evaluator.
//! `getConcreteApp` is declared, since a type rule calls it, and stops with
//! `Unimplemented!` until it is ported.
//!
//! eikon: `isNumeralIndexedOperatorKind` lists only the kinds safe mode keeps
//! (not `IAND`, the floating-point conversions, the relation operators or
//! the bag tables; docs/porting.md, "Safe mode decides the scope").

use crate::base::ostream::{StreamOut, ostream};
use crate::expr::kind::{Kind, KindHashFunction};
use crate::expr::node::Node;
use crate::{Unimplemented, stream};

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
    }

    /// Get the concrete term corresponding to the application of
    /// APPLY_INDEXED_SYMBOLIC. Requires all indices to be constant.
    ///
    /// eikon: not yet ported (above).
    pub fn getConcreteApp(_app: &Node) -> Node {
        Unimplemented!("GenericOp::getConcreteApp is not yet ported")
    }
}

/// `std::ostream& operator<<(std::ostream& out, const GenericOp& op)`
impl StreamOut for GenericOp {
    fn stream_out(&self, out: &mut dyn ostream) {
        stream!(out, "(GenericOp ", self.getKind(), ')');
    }
}

/// Hash function for the GenericOp objects.
pub struct GenericOpHashFunction;

impl GenericOpHashFunction {
    pub fn hash(op: &GenericOp) -> usize {
        KindHashFunction::hash(&op.getKind())
    }
}
