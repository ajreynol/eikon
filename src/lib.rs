//! eikon's port of cvc5's `cvc5` library: everything under cvc5's `src/`
//! except `parser/` and `main/`, in safe mode. See docs/porting.md.
//!
//! This file has no cvc5 counterpart; every Rust crate needs a root. Each
//! directory of cvc5's `src/`, once ported, is declared here as a module of
//! the same name. Items of cvc5's namespace `cvc5::internal` are re-exported
//! here, so that `crate::Kind` names what `cvc5::internal::Kind` does.

pub mod base;
pub mod expr;
pub mod theory;
pub mod util;

pub use crate::expr::kind::{Kind, TypeConstant};
pub use crate::util::bitvector::{
    BitVector, BitVectorBit, BitVectorBitHashFunction, BitVectorExtract,
    BitVectorExtractHashFunction, BitVectorHashFunction, BitVectorRepeat, BitVectorRotateLeft,
    BitVectorRotateRight, BitVectorSignExtend, BitVectorSize, BitVectorZeroExtend, IntToBitVector,
    UnsignedHashFunction,
};
pub use crate::util::bool::BoolHashFunction;
pub use crate::util::cardinality::{
    Cardinality, CardinalityBeth, CardinalityComparison, CardinalityUnknown,
};
pub use crate::util::divisible::{Divisible, DivisibleHashFunction};
pub use crate::util::finite_field_value::{
    FfSize, FfSizeHashFunction, FiniteFieldValue, FiniteFieldValueHashFunction,
};
pub use crate::util::floatingpoint::{
    FloatingPoint, FloatingPointConvertSort, FloatingPointConvertSortHashFunction,
    FloatingPointHashFunction, FloatingPointToBV, FloatingPointToBVHashFunction,
    FloatingPointToFPFloatingPoint, FloatingPointToFPIEEEBitVector, FloatingPointToFPReal,
    FloatingPointToFPSignedBitVector, FloatingPointToFPUnsignedBitVector, FloatingPointToSBV,
    FloatingPointToSBVTotal, FloatingPointToUBV, FloatingPointToUBVTotal,
};
pub use crate::util::floatingpoint_literal::FloatingPointLiteral;
pub use crate::util::floatingpoint_literal_mpfr::FloatingPointLiteralMPFR;
pub use crate::util::floatingpoint_size::{
    FloatingPointSize, FloatingPointSizeHashFunction, validExponentSize, validSignificandSize,
};
pub use crate::util::iand::IntAnd;
pub use crate::util::indexed_root_predicate::{
    IndexedRootPredicate, IndexedRootPredicateHashFunction,
};
pub use crate::util::integer::Integer;
pub use crate::util::rational::{Rational, RationalHashFunction};
pub use crate::util::real_algebraic_number::{
    RealAlgebraicNumber, RealAlgebraicNumberHashFunction,
};
pub use crate::util::regexp::{
    RegExpLoop, RegExpLoopHashFunction, RegExpRepeat, RegExpRepeatHashFunction,
};
pub use crate::util::roundingmode::{
    CVC5_NUM_ROUNDING_MODES, RoundingMode, RoundingModeHashFunction,
};
pub use crate::util::string::{String, strings};
