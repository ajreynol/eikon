//! Port of src/util/floatingpoint_literal.{h,cpp}.
//!
//! Base class for floating-point literal implementations.
//!
//! cvc5 declares `FloatingPointLiteral` abstract and picks its one
//! implementation when it is built: `FPLit` is `FloatingPointLiteralMPFR`
//! with `CVC5_USE_MPFR`, as in the reference build, and
//! `FloatingPointLiteralSymFPU` otherwise. eikon has only the MPFR one, so the
//! virtual methods are the methods of [`FPLit`], called without dynamic
//! dispatch, and a `std::unique_ptr<FloatingPointLiteral>` is a `Box<FPLit>`.
//! The data and the non-virtual members of `FloatingPointLiteral` are the
//! struct below, which `FloatingPointLiteralMPFR` holds as its first field.
//! The nested `FloatingPointLiteral::SpecialConstKind` is [`SpecialConstKind`].
//!
//! Not ported, since safe mode rejects the floating-point operations and
//! reaches only the constants: `getUnpackedExponentWidth` and
//! `getUnpackedSignificandWidth` (which go through symfpu), the creation from
//! a bit-vector value with a rounding mode, `createFromRational`, and the
//! virtual methods other than those of `FloatingPointLiteralMPFR` that
//! [`crate::util::floatingpoint_literal_mpfr`] ports.

use crate::Assert;
use crate::util::bitvector::BitVector;
use crate::util::floatingpoint_literal_mpfr::FloatingPointLiteralMPFR;
use crate::util::floatingpoint_size::FloatingPointSize;

/// `using FPLit = FloatingPointLiteralMPFR;` (with `CVC5_USE_MPFR`)
pub type FPLit = FloatingPointLiteralMPFR;

/// The kind of floating-point special constants that can be created via the
/// corresponding constructor.
/// These are prefixed with FP because of name clashes with NAN.
///
/// `enum FloatingPointLiteral::SpecialConstKind`
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SpecialConstKind {
    FPINF,  // +-oo
    FPNAN,  // NaN
    FPZERO, // +-zero
}

/// `class FloatingPointLiteral`
#[derive(Debug)]
pub struct FloatingPointLiteral {
    /// The floating-point size of this floating-point literal.
    pub(crate) d_fp_size: FloatingPointSize,
}

impl FloatingPointLiteral {
    /// Create a FP literal from its IEEE bit-vector representation.
    /// @param exp_size The exponent size.
    /// @param sig_size The significand size.
    /// @param The bit-vector representation.
    pub fn create(exp_size: u32, sig_size: u32, bv: &BitVector) -> Box<FPLit> {
        Box::new(FPLit::new(exp_size, sig_size, bv))
    }

    /// Create a FP literal from its IEEE bit-vector representation.
    /// @param size The floating-point format.
    /// @param The bit-vector representation.
    pub fn create_size(size: &FloatingPointSize, bv: &BitVector) -> Box<FPLit> {
        Box::new(FPLit::new_size(size, bv))
    }

    /// Create a FP literal that represents a special constant.
    /// @param size The floating-point format.
    /// @param kind The special constant kind.
    ///
    /// `create(const FloatingPointSize& size, SpecialConstKind kind)` and
    /// `create(const FloatingPointSize& size, SpecialConstKind kind, bool
    /// sign)`: `sign` is given for the second.
    pub fn create_kind(
        size: &FloatingPointSize,
        kind: SpecialConstKind,
        sign: Option<bool>,
    ) -> Box<FPLit> {
        match sign {
            None => {
                Assert!(kind != SpecialConstKind::FPZERO && kind != SpecialConstKind::FPINF);
                Box::new(FPLit::new_kind(size, kind, None))
            }
            Some(sign) => {
                Assert!(kind == SpecialConstKind::FPZERO || kind == SpecialConstKind::FPINF);
                Box::new(FPLit::new_kind(size, kind, Some(sign)))
            }
        }
    }

    /// Constructor.
    /// @param exp_size The exponent size.
    /// @param sig_size The significand size.
    pub fn new(exp_size: u32, sig_size: u32) -> Self {
        FloatingPointLiteral {
            d_fp_size: FloatingPointSize::new(exp_size, sig_size),
        }
    }

    /// Constructor.
    /// @param size The floating-point format.
    pub fn new_size(size: &FloatingPointSize) -> Self {
        FloatingPointLiteral { d_fp_size: *size }
    }

    /// Return the size of this floating-point.
    pub fn getSize(&self) -> &FloatingPointSize {
        &self.d_fp_size
    }
}
