//! Port of src/util/real_algebraic_number_poly_imp.{h,cpp}, as compiled without
//! `CVC5_POLY_IMP`.
//!
//! A real algebraic number constant.
//!
//! cvc5's safe build is built without libpoly (`CVC5_USE_POLY_IMP` is 0, so
//! util/real_algebraic_number.h leaves `CVC5_POLY_IMP` undefined), and there
//! the class is a wrapper around a Rational. Only that code is ported: not the
//! members, constructor and conversions guarded by `CVC5_POLY_IMP`
//! (`d_isRational`, `d_value`, `convertToPoly`, the poly::AlgebraicNumber
//! constructor), nor `friend class PolyConverter`. The constructors from a
//! polynomial and an interval exist without libpoly, and fail there.
//!
//! cvc5's unit test, test/unit/util/real_algebraic_number_black.cpp, is built
//! only with libpoly, so it has no port.

use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, AddAssign, Div, Mul, MulAssign, Neg, Sub, SubAssign};

use crate::util::integer::Integer;
use crate::util::rational::Rational;
use crate::{Assert, Unreachable};

/// Represents a real algebraic number based on poly::AlgebraicNumber.
/// This real algebraic number is represented by a (univariate) polynomial and an
/// isolating interval. The interval contains exactly one real root of the
/// polynomial, which is the number the real algebraic number as a whole
/// represents.
/// This representation can hold rationals (where the interval can be a point
/// interval and the polynomial is omitted), an irrational algebraic number (like
/// square roots), but no trancendentals (like pi).
/// Note that the interval representation uses dyadic rationals (denominators are
/// only powers of two).
///
/// If libpoly is not available, this class serves as a wrapper around Rational
/// to allow using RealAlgebraicNumber, even if libpoly is not enabled.
#[derive(Clone, Debug)]
pub struct RealAlgebraicNumber {
    /// Stores the rational, if applicable.
    d_rat: Rational,
}

/// `Unreachable() << "RealAlgebraicNumber is not available without libpoly."`
macro_rules! RAN_UNREACHABLE {
    () => {
        Unreachable!("RealAlgebraicNumber is not available without libpoly.")
    };
}

impl Default for RealAlgebraicNumber {
    /// Construct as zero.
    fn default() -> Self {
        RealAlgebraicNumber {
            d_rat: Rational::default(),
        }
    }
}

impl From<&Integer> for RealAlgebraicNumber {
    /// Copy from an Integer.
    ///
    /// `RealAlgebraicNumber(const Integer& i)`
    fn from(i: &Integer) -> Self {
        RealAlgebraicNumber {
            d_rat: Rational::from(i),
        }
    }
}

impl From<Integer> for RealAlgebraicNumber {
    /// `RealAlgebraicNumber(const Integer& i)`
    fn from(i: Integer) -> Self {
        RealAlgebraicNumber {
            d_rat: Rational::from(i),
        }
    }
}

impl From<&Rational> for RealAlgebraicNumber {
    /// Copy from a Rational.
    ///
    /// `RealAlgebraicNumber(const Rational& r)`
    fn from(r: &Rational) -> Self {
        RealAlgebraicNumber { d_rat: r.clone() }
    }
}

impl From<Rational> for RealAlgebraicNumber {
    /// `RealAlgebraicNumber(const Rational& r)`
    fn from(r: Rational) -> Self {
        RealAlgebraicNumber { d_rat: r }
    }
}

impl RealAlgebraicNumber {
    /// The constructors from one value: `RealAlgebraicNumber(const Integer&
    /// i)`, `RealAlgebraicNumber(const Rational& r)`, and the copy
    /// constructor.
    pub fn new(x: impl Into<RealAlgebraicNumber>) -> Self {
        x.into()
    }

    /// Construct from a polynomial with the given coefficients and an open
    /// interval with the given bounds.
    ///
    /// `RealAlgebraicNumber(const std::vector<long>& coefficients, long lower,
    /// long upper)`
    pub fn new_poly_long(coefficients: &[i64], _lower: i64, _upper: i64) -> Self {
        #[cfg(feature = "assertions")]
        for &c in coefficients {
            Assert!(
                i32::MIN as i64 <= c && c <= i32::MAX as i64,
                "Coefficients need to fit within 32 bit integers. Please use the constructor based on Integer instead."
            );
        }
        let _ = coefficients;
        RAN_UNREACHABLE!()
    }

    /// Construct from a polynomial with the given coefficients and an open
    /// interval with the given bounds. If the bounds are not dyadic, we need to
    /// perform refinement to find a suitable dyadic interval.
    /// See poly_utils::toRanWithRefinement for more details.
    ///
    /// `RealAlgebraicNumber(const std::vector<Integer>& coefficients, const
    /// Rational& lower, const Rational& upper)`
    pub fn new_poly_integer(
        _coefficients: &[Integer],
        _lower: &Rational,
        _upper: &Rational,
    ) -> Self {
        RAN_UNREACHABLE!()
    }

    /// Construct from a polynomial with the given coefficients and an open
    /// interval with the given bounds. If the bounds are not dyadic, we need to
    /// perform refinement to find a suitable dyadic interval.
    /// See poly_utils::toRanWithRefinement for more details.
    ///
    /// `RealAlgebraicNumber(const std::vector<Rational>& coefficients, const
    /// Rational& lower, const Rational& upper)`
    pub fn new_poly_rational(
        _coefficients: &[Rational],
        _lower: &Rational,
        _upper: &Rational,
    ) -> Self {
        RAN_UNREACHABLE!()
    }

    /// Check if this real algebraic number is actually rational.
    /// If true, the value is rational and toRational() can safely be called.
    /// If false, the value may still be rational, but was not recognized as
    /// such yet.
    pub fn isRational(&self) -> bool {
        true
    }

    /// Returns the stored value as a rational.
    /// The value is exact if isRational() returns true, otherwise it may only be a
    /// rational approximation (of unknown precision).
    pub fn toRational(&self) -> Rational {
        self.getRationalValue().clone()
    }

    pub fn toString(&self) -> String {
        self.getRationalValue().to_string()
    }

    /// Compute the sign of a real algebraic number.
    pub fn sgn(&self) -> i32 {
        self.getRationalValue().sgn()
    }

    /// Check whether a real algebraic number is zero.
    pub fn isZero(&self) -> bool {
        self.getRationalValue().isZero()
    }

    /// Check whether a real algebraic number is one.
    pub fn isOne(&self) -> bool {
        self.getRationalValue().isOne()
    }

    /// Compute the inverse of a real algebraic number.
    pub fn inverse(&self) -> RealAlgebraicNumber {
        Assert!(!self.isZero(), "Can not invert zero");
        RealAlgebraicNumber::from(self.getRationalValue().inverse())
    }

    /// Hash function
    pub fn hash(&self) -> usize {
        self.getRationalValue().hash()
    }

    /// Get the internal rational value as a const reference.
    ///
    /// cvc5's non-const overload, which returns a reference to modify, is the
    /// field `d_rat` itself here.
    fn getRationalValue(&self) -> &Rational {
        &self.d_rat
    }
}

impl PartialEq for RealAlgebraicNumber {
    /// Compare two real algebraic numbers.
    ///
    /// `operator==`; `operator!=` is its negation.
    fn eq(&self, rhs: &RealAlgebraicNumber) -> bool {
        self.getRationalValue() == rhs.getRationalValue()
    }
}

impl Eq for RealAlgebraicNumber {}

impl PartialOrd for RealAlgebraicNumber {
    fn partial_cmp(&self, rhs: &RealAlgebraicNumber) -> Option<Ordering> {
        Some(self.cmp(rhs))
    }
}

impl Ord for RealAlgebraicNumber {
    /// Compare two real algebraic numbers.
    ///
    /// `operator<`, `operator<=`, `operator>` and `operator>=`, which compare
    /// the rationals (`a > b` is `b < a`, and `a >= b` is `b <= a`).
    fn cmp(&self, rhs: &RealAlgebraicNumber) -> Ordering {
        Ord::cmp(self.getRationalValue(), rhs.getRationalValue())
    }
}

/// The traits of a binary operator of `RealAlgebraicNumber` for owned
/// operands, given its implementation for borrowed ones.
macro_rules! ran_binop {
    ($trait:ident, $method:ident) => {
        impl $trait<RealAlgebraicNumber> for &RealAlgebraicNumber {
            type Output = RealAlgebraicNumber;
            fn $method(self, rhs: RealAlgebraicNumber) -> RealAlgebraicNumber {
                $trait::$method(self, &rhs)
            }
        }
        impl $trait<&RealAlgebraicNumber> for RealAlgebraicNumber {
            type Output = RealAlgebraicNumber;
            fn $method(self, rhs: &RealAlgebraicNumber) -> RealAlgebraicNumber {
                $trait::$method(&self, rhs)
            }
        }
        impl $trait<RealAlgebraicNumber> for RealAlgebraicNumber {
            type Output = RealAlgebraicNumber;
            fn $method(self, rhs: RealAlgebraicNumber) -> RealAlgebraicNumber {
                $trait::$method(&self, &rhs)
            }
        }
    };
}

impl Add<&RealAlgebraicNumber> for &RealAlgebraicNumber {
    type Output = RealAlgebraicNumber;
    /// Add two real algebraic numbers.
    fn add(self, rhs: &RealAlgebraicNumber) -> RealAlgebraicNumber {
        RealAlgebraicNumber::from(self.getRationalValue() + rhs.getRationalValue())
    }
}
ran_binop!(Add, add);

impl Sub<&RealAlgebraicNumber> for &RealAlgebraicNumber {
    type Output = RealAlgebraicNumber;
    /// Subtract two real algebraic numbers.
    fn sub(self, rhs: &RealAlgebraicNumber) -> RealAlgebraicNumber {
        RealAlgebraicNumber::from(self.getRationalValue() - rhs.getRationalValue())
    }
}
ran_binop!(Sub, sub);

impl Neg for &RealAlgebraicNumber {
    type Output = RealAlgebraicNumber;
    /// Negate a real algebraic number.
    fn neg(self) -> RealAlgebraicNumber {
        RealAlgebraicNumber::from(-self.getRationalValue())
    }
}

impl Neg for RealAlgebraicNumber {
    type Output = RealAlgebraicNumber;
    fn neg(self) -> RealAlgebraicNumber {
        -&self
    }
}

impl Mul<&RealAlgebraicNumber> for &RealAlgebraicNumber {
    type Output = RealAlgebraicNumber;
    /// Multiply two real algebraic numbers.
    fn mul(self, rhs: &RealAlgebraicNumber) -> RealAlgebraicNumber {
        RealAlgebraicNumber::from(self.getRationalValue() * rhs.getRationalValue())
    }
}
ran_binop!(Mul, mul);

impl Div<&RealAlgebraicNumber> for &RealAlgebraicNumber {
    type Output = RealAlgebraicNumber;
    /// Divide two real algebraic numbers.
    fn div(self, rhs: &RealAlgebraicNumber) -> RealAlgebraicNumber {
        Assert!(!rhs.isZero(), "Can not divide by zero");
        RealAlgebraicNumber::from(self.getRationalValue() / rhs.getRationalValue())
    }
}
ran_binop!(Div, div);

/// `RealAlgebraicNumber& operator+=(const RealAlgebraicNumber& rhs)` and its
/// relatives, for a borrowed and an owned right operand.
macro_rules! ran_assign {
    ($trait:ident, $method:ident, $op:tt) => {
        impl $trait<&RealAlgebraicNumber> for RealAlgebraicNumber {
            fn $method(&mut self, rhs: &RealAlgebraicNumber) {
                self.d_rat = self.getRationalValue() $op rhs.getRationalValue();
            }
        }
        impl $trait<RealAlgebraicNumber> for RealAlgebraicNumber {
            fn $method(&mut self, rhs: RealAlgebraicNumber) {
                $trait::$method(self, &rhs)
            }
        }
    };
}
// Add and assign two real algebraic numbers.
ran_assign!(AddAssign, add_assign, +);
// Subtract and assign two real algebraic numbers.
ran_assign!(SubAssign, sub_assign, -);
// Multiply and assign two real algebraic numbers.
ran_assign!(MulAssign, mul_assign, *);

impl fmt::Display for RealAlgebraicNumber {
    /// Stream a real algebraic number to an output stream.
    ///
    /// `std::ostream& operator<<(std::ostream& os, const RealAlgebraicNumber& ran)`
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.toString())
    }
}

/// `using RealAlgebraicNumberHashFunction = std::hash<RealAlgebraicNumber>;`
pub struct RealAlgebraicNumberHashFunction;

impl RealAlgebraicNumberHashFunction {
    /// Computes a hash of the given real algebraic number. Given that the internal
    /// representation of real algebraic numbers are inherently mutable (th
    /// interval may be refined for comparisons) we hash a well-defined rational
    /// approximation.
    pub fn hash(ran: &RealAlgebraicNumber) -> usize {
        ran.hash()
    }
}

impl std::hash::Hash for RealAlgebraicNumber {
    /// `std::hash<cvc5::internal::RealAlgebraicNumber>`
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        state.write_usize(RealAlgebraicNumberHashFunction::hash(self));
    }
}
