//! Port of src/util/floatingpoint.{h,cpp}.
//!
//! A floating-point value.
//!
//! This file contains the data structures used by the constant and parametric
//! types of the floating point theory.
//!
//! A `FloatingPoint` holds its literal as a `Box<FPLit>`
//! ([`crate::util::floatingpoint_literal`]). The conversion sorts derive from
//! `FloatingPointConvertSort` or `FloatingPointToBV` and only wrap it: each
//! holds its base class as its first field, `base`, and dereferences to it,
//! so that the base's members and hash functions apply to it as in C++.
//!
//! Safe mode rejects the floating-point operations and reaches only the
//! constants. Not ported: `PartialFloatingPoint`, `PartialBitVector` and
//! `PartialRational`, `getUnpackedExponentWidth`,
//! `getUnpackedSignificandWidth`, `nextUp`, `nextDown`, the constructors from
//! a bit-vector value or a rational with a rounding mode,
//! `makeMinSubnormal`, `makeMaxSubnormal`, `makeMinNormal`,
//! `makeMaxNormal`, `getLiteral`, the arithmetic (`absolute`, `negate`,
//! `add`, `sub`, `mult`, `div`, `fma`, `sqrt`, `rti`, `rem`, `maxTotal`,
//! `minTotal`, `max`, `min`), `operator<=` and `operator<`,
//! `getUnpackedExponent`, `getUnpackedSignificand`, `getSign`,
//! `isSubnormal`, `isPositive`, the conversions (`convert`,
//! `convertToBVTotal`, `convertToRationalTotal`, `convertToBV`,
//! `convertToRational`), the constructor of `FloatingPointConvertSort` from a
//! `FloatingPointSize`, that of `FloatingPointToBV` from a `BitVectorSize`,
//! and those of the conversion sorts from their base class.

use std::fmt;
use std::ops::Deref;

use crate::util::bitvector::{
    BitVector, BitVectorHashFunction, BitVectorSize, UnsignedHashFunction,
};
use crate::util::floatingpoint_literal::{FPLit, FloatingPointLiteral, SpecialConstKind};
use crate::util::floatingpoint_size::{FloatingPointSize, FloatingPointSizeHashFunction};

/* -------------------------------------------------------------------------- */

/// `class FloatingPoint`
#[derive(Debug)]
pub struct FloatingPoint {
    /// The floating-point literal of this floating-point value.
    d_fpl: Box<FPLit>,
}

impl FloatingPoint {
    /// Create a FP value from its IEEE bit-vector representation.
    ///
    /// `FloatingPoint(uint32_t e, uint32_t s, const BitVector& bv)`
    pub fn new(d_exp_size: u32, d_sig_size: u32, bv: &BitVector) -> Self {
        FloatingPoint {
            d_fpl: FloatingPointLiteral::create(d_exp_size, d_sig_size, bv),
        }
    }

    /// `FloatingPoint(const FloatingPointSize& size, const BitVector& bv)`
    pub fn new_size(size: &FloatingPointSize, bv: &BitVector) -> Self {
        FloatingPoint {
            d_fpl: FloatingPointLiteral::create_size(size, bv),
        }
    }

    /// Constructor.
    ///
    /// Note: This constructor takes ownership of 'fpl' and is not intended for
    ///       public use.
    ///
    /// `FloatingPoint(std::unique_ptr<FloatingPointLiteral>&& fpl)`
    fn new_fpl(fpl: Box<FPLit>) -> Self {
        FloatingPoint { d_fpl: fpl }
    }

    /// Return the size of this FP value.
    pub fn getSize(&self) -> &FloatingPointSize {
        self.d_fpl.getSize()
    }

    /// Create a FP NaN value of given size.
    /// size: The FP size (format).
    pub fn makeNaN(size: &FloatingPointSize) -> FloatingPoint {
        FloatingPoint::new_fpl(FloatingPointLiteral::create_kind(
            size,
            SpecialConstKind::FPNAN,
            None,
        ))
    }

    /// Create a FP infinity value of given size.
    /// size: The FP size (format).
    /// sign: True for -oo, false otherwise.
    pub fn makeInf(size: &FloatingPointSize, sign: bool) -> FloatingPoint {
        FloatingPoint::new_fpl(FloatingPointLiteral::create_kind(
            size,
            SpecialConstKind::FPINF,
            Some(sign),
        ))
    }

    /// Create a FP zero value of given size.
    /// size: The FP size (format).
    /// sign: True for -zero, false otherwise.
    pub fn makeZero(size: &FloatingPointSize, sign: bool) -> FloatingPoint {
        FloatingPoint::new_fpl(FloatingPointLiteral::create_kind(
            size,
            SpecialConstKind::FPZERO,
            Some(sign),
        ))
    }

    /// Return true if this floating-point represents a normal value.
    pub fn isNormal(&self) -> bool {
        self.d_fpl.isNormal()
    }

    /// Return true if this floating-point represents a zero value.
    pub fn isZero(&self) -> bool {
        self.d_fpl.isZero()
    }

    /// Return true if this floating-point represents an infinite value.
    pub fn isInfinite(&self) -> bool {
        self.d_fpl.isInfinite()
    }

    /// Return true if this floating-point represents a NaN value.
    pub fn isNaN(&self) -> bool {
        self.d_fpl.isNaN()
    }

    /// Return true if this floating-point represents a negative value.
    pub fn isNegative(&self) -> bool {
        self.d_fpl.isNegative()
    }

    /// Return the packed (IEEE-754) representation of this floating-point.
    pub fn pack(&self) -> BitVector {
        self.d_fpl.pack()
    }

    /// Get the IEEE bit-vector representation of this floating-point value.
    /// Stores the sign bit in `sign`, the exponent in `exp` and the significand
    /// in `sig`.
    pub fn getIEEEBitvectors(
        &self,
        sign: &mut BitVector,
        exp: &mut BitVector,
        sig: &mut BitVector,
    ) {
        // retrieve BV value
        let bv = self.pack();
        // -1 for -inclusive, -1 for hidden
        let largestSignificandBit = self.getSize().significandWidth().wrapping_sub(2);
        let largestExponentBit = (self.getSize().exponentWidth().wrapping_sub(1))
            .wrapping_add(largestSignificandBit.wrapping_add(1));
        *sign = bv.extract(
            largestExponentBit.wrapping_add(1),
            largestExponentBit.wrapping_add(1),
        );
        *exp = bv.extract(largestExponentBit, largestSignificandBit.wrapping_add(1));
        *sig = bv.extract(largestSignificandBit, 0);
    }

    /// Return a string representation of this floating-point.
    ///
    /// If printAsIndexed is true then it prints the bit-vector components of the
    /// FP value as indexed symbols, otherwise in binary notation.
    pub fn toString(&self, printAsIndexed: Option<bool>) -> String {
        let printAsIndexed = printAsIndexed.unwrap_or(false);
        let mut str = String::new();
        // retrive BV value
        let mut v: [BitVector; 3] = Default::default();
        {
            let [v0, v1, v2] = &mut v;
            self.getIEEEBitvectors(v0, v1, v2);
        }
        str.push_str("(fp ");
        for (i, vi) in v.iter().enumerate() {
            if printAsIndexed {
                str.push_str("(_ bv");
                str.push_str(&vi.getValue().toString(None));
                str.push(' ');
                str.push_str(&vi.getSize().to_string());
                str.push(')');
            } else {
                str.push_str("#b");
                str.push_str(&vi.toString(None));
            }
            if i < 2 {
                str.push(' ');
            }
        }
        str.push(')');
        str
    }
}

impl Clone for FloatingPoint {
    /// Copy constructor.
    fn clone(&self) -> Self {
        FloatingPoint {
            d_fpl: self.d_fpl.clone(),
        }
    }
}

impl PartialEq for FloatingPoint {
    /// Equality (NOT: fp.eq but =) over floating-point values.
    fn eq(&self, fp: &FloatingPoint) -> bool {
        *self.d_fpl == *fp.d_fpl
    }
}

/// Hash function for floating-point values.
pub struct FloatingPointHashFunction;

impl FloatingPointHashFunction {
    pub fn hash(fp: &FloatingPoint) -> usize {
        FloatingPointSizeHashFunction::hash(fp.getSize()) ^ BitVectorHashFunction::hash(&fp.pack())
    }
}

/* -------------------------------------------------------------------------- */

/// The parameter type for the conversions to floating point.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FloatingPointConvertSort {
    /// The floating-point size of this sort.
    d_fp_size: FloatingPointSize,
}

impl FloatingPointConvertSort {
    /// Constructors.
    pub fn new(_e: u32, _s: u32) -> Self {
        FloatingPointConvertSort {
            d_fp_size: FloatingPointSize::new(_e, _s),
        }
    }

    /// Return the size of this FP convert sort.
    pub fn getSize(&self) -> FloatingPointSize {
        self.d_fp_size
    }
}

/// Hash function for conversion sorts.
pub struct FloatingPointConvertSortHashFunction<const key: u32>;

impl<const key: u32> FloatingPointConvertSortHashFunction<key> {
    pub fn hash(fpcs: &FloatingPointConvertSort) -> usize {
        FloatingPointSizeHashFunction::hash(&fpcs.getSize()) ^ (0x00005300 | (key << 24)) as usize
    }
}

/// A class that derives from `$base` and adds nothing to it but its
/// constructor `$name($params)`.
macro_rules! derived_class {
    ($(#[$doc:meta])* $name:ident : $base:ident ($($param:ident),*)) => {
        $(#[$doc])*
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub struct $name {
            pub base: $base,
        }

        impl $name {
            /// Constructors.
            pub fn new($($param: u32),*) -> Self {
                $name {
                    base: $base::new($($param),*),
                }
            }
        }

        impl Deref for $name {
            type Target = $base;

            fn deref(&self) -> &$base {
                &self.base
            }
        }

        impl fmt::Display for $name {
            /// `os << x` prints the base class.
            fn fmt(&self, os: &mut fmt::Formatter<'_>) -> fmt::Result {
                fmt::Display::fmt(&self.base, os)
            }
        }
    };
}

// As different conversions are different parameterised kinds, there
// is a need for different (C++) types for each one.

derived_class!(
    /// Conversion from floating-point to IEEE bit-vector (first bit represents the
    /// sign, the following exponent width bits the exponent, and the remaining bits
    /// the significand).
    FloatingPointToFPIEEEBitVector: FloatingPointConvertSort(_e, _s)
);

derived_class!(
    /// Conversion from floating-point to another floating-point (of possibly
    /// different size).
    FloatingPointToFPFloatingPoint: FloatingPointConvertSort(_e, _s)
);

derived_class!(
    /// Conversion from floating-point to Real.
    FloatingPointToFPReal: FloatingPointConvertSort(_e, _s)
);

derived_class!(
    /// Conversion from floating-point to signed bit-vector value.
    FloatingPointToFPSignedBitVector: FloatingPointConvertSort(_e, _s)
);

derived_class!(
    /// Conversion from floating-point to unsigned bit-vector value.
    FloatingPointToFPUnsignedBitVector: FloatingPointConvertSort(_e, _s)
);

/// Base type for floating-point to bit-vector conversion.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FloatingPointToBV {
    /// The bit-width of the bit-vector to converto to.
    pub d_bv_size: BitVectorSize,
}

impl FloatingPointToBV {
    /// Constructors.
    pub fn new(s: u32) -> Self {
        FloatingPointToBV {
            d_bv_size: BitVectorSize::new(s),
        }
    }
}

impl From<FloatingPointToBV> for u32 {
    /// Return the bit-width of the bit-vector to convert to.
    ///
    /// `operator uint32_t() const`
    fn from(x: FloatingPointToBV) -> u32 {
        u32::from(x.d_bv_size)
    }
}

derived_class!(
    /// Conversion from floating-point to unsigned bit-vector value.
    FloatingPointToUBV: FloatingPointToBV(_s)
);

derived_class!(
    /// Conversion from floating-point to signed bit-vector value.
    FloatingPointToSBV: FloatingPointToBV(_s)
);

derived_class!(
    /// Conversion from floating-point to unsigned bit-vector value (total version).
    FloatingPointToUBVTotal: FloatingPointToBV(_s)
);

derived_class!(
    /// Conversion from floating-point to signed bit-vector value (total version).
    FloatingPointToSBVTotal: FloatingPointToBV(_s)
);

/// Hash function for floating-point to bit-vector conversions.
pub struct FloatingPointToBVHashFunction<const key: u32>;

impl<const key: u32> FloatingPointToBVHashFunction<key> {
    pub fn hash(fptbv: &FloatingPointToBV) -> usize {
        (key ^ 0x46504256) as usize ^ UnsignedHashFunction::<BitVectorSize>::hash(&fptbv.d_bv_size)
    }
}

/* Note: It is not possible to pack a number without a size to pack to,
 * thus it is difficult to implement output stream operator overloads for
 * FloatingPointLiteral in a sensible way. Use FloatingPoint instead. */

impl fmt::Display for FloatingPoint {
    /// Output stream operator overloading for floating-point values.
    fn fmt(&self, os: &mut fmt::Formatter<'_>) -> fmt::Result {
        // print in binary notation
        os.write_str(&self.toString(None))
    }
}

impl fmt::Display for FloatingPointSize {
    /// Output stream operator overloading for floating-point formats.
    ///
    /// `std::ostream& operator<<(std::ostream& os, const FloatingPointSize& fps)`
    fn fmt(&self, os: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            os,
            "(_ FloatingPoint {} {})",
            self.exponentWidth(),
            self.significandWidth()
        )
    }
}

impl fmt::Display for FloatingPointConvertSort {
    /// Output stream operator overloading for floating-point conversion sorts.
    fn fmt(&self, os: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            os,
            "(_ to_fp {} {})",
            self.getSize().exponentWidth(),
            self.getSize().significandWidth()
        )
    }
}

impl fmt::Display for FloatingPointToBV {
    /// `os << x`: cvc5 declares no `operator<<` for it, so C++ converts it
    /// with `operator uint32_t()` and prints the number.
    fn fmt(&self, os: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(os, "{}", u32::from(*self))
    }
}
