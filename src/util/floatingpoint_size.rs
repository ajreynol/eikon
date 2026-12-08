//! Port of src/util/floatingpoint_size.{h,cpp}.
//!
//! The class representing a floating-point format.
//!
//! cvc5's copy constructor asserts again what the constructor asserted; since
//! nothing else sets the two widths, it cannot fail, and eikon's
//! `FloatingPointSize` is `Copy`. Its printing, which cvc5 declares in
//! util/floatingpoint.h, is in [`crate::util::floatingpoint`].

use std::mem::size_of;

use crate::Assert;

// Inline these!
pub fn validExponentSize(e: u32) -> bool {
    e >= 2
}

pub fn validSignificandSize(s: u32) -> bool {
    s >= 2
}

/// Floating point sorts are parameterised by two constants > 1 giving the
/// width (in bits) of the exponent and significand (including the hidden bit).
/// So, IEEE-754 single precision, a.k.a. float, is described as 8 24.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FloatingPointSize {
    /// Exponent bit-width.
    d_exp_size: u32,
    /// Significand bit-width.
    d_sig_size: u32,
}

impl FloatingPointSize {
    /// Constructors.
    pub fn new(exp_size: u32, sig_size: u32) -> Self {
        Assert!(validExponentSize(exp_size));
        Assert!(validSignificandSize(sig_size));
        FloatingPointSize {
            d_exp_size: exp_size,
            d_sig_size: sig_size,
        }
    }

    // Implement the interface that symfpu uses for floating-point formats.

    /// Get the exponent bit-width of this floating-point format.
    pub fn exponentWidth(&self) -> u32 {
        self.d_exp_size
    }

    /// Get the significand bit-width of this floating-point format.
    pub fn significandWidth(&self) -> u32 {
        self.d_sig_size
    }

    /// Get the bit-width of the packed representation of this floating-point
    /// format (= exponent + significand bit-width, convenience wrapper).
    pub fn packedWidth(&self) -> u32 {
        self.exponentWidth().wrapping_add(self.significandWidth())
    }

    /// Get the exponent bit-width of the packed representation of this
    /// floating-point format (= exponent bit-width).
    pub fn packedExponentWidth(&self) -> u32 {
        self.exponentWidth()
    }

    /// Get the significand bit-width of the packed representation of this
    /// floating-point format (= significand bit-width - 1).
    pub fn packedSignificandWidth(&self) -> u32 {
        self.significandWidth().wrapping_sub(1)
    }
}

/// Hash function for floating point formats.
pub struct FloatingPointSizeHashFunction;

impl FloatingPointSizeHashFunction {
    pub fn ROLL(X: usize, N: usize) -> usize {
        // 8 * sizeof((X))
        (X << N) | (X >> (usize::BITS as usize - N))
    }

    pub fn hash(t: &FloatingPointSize) -> usize {
        Self::ROLL(t.exponentWidth() as usize, 4 * size_of::<u32>()) | t.significandWidth() as usize
    }
}
