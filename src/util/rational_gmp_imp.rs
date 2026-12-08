//! Port of src/util/rational_gmp_imp.{h,cpp}.
//!
//! A multi-precision rational constant.
//! This stores the rational as a pair of multi-precision integers,
//! one for the numerator and one for the denominator.
//! The number is always stored so that the gcd of the numerator and denominator
//! is 1.  (This is referred to as referred to as canonical form in GMP's
//! literature.) A consequence is that that the numerator and denominator may be
//! different than the values used to construct the Rational.
//!
//! cvc5 keeps it in GMP's `mpq_class`; eikon keeps it in malachite's
//! `Rational` (docs/porting.md, "Where Rust forces a difference").

use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, AddAssign, Div, DivAssign, Mul, MulAssign, Neg, Sub, SubAssign};

use malachite_base::num::arithmetic::traits::{CeilingDivMod, DivMod, Sign};
use malachite_base::num::conversion::traits::RoundingFrom;
use malachite_base::rounding_modes::RoundingMode;
use malachite_nz::integer::Integer as Mpz;
use malachite_q::Rational as Mpq;

use crate::base::stdexcept::invalid_argument;
use crate::util::gmp_util::{gmpz_hash, mpq_cmp, mpz_set_str};
use crate::util::integer_gmp_imp::{Integer, mpz_get_str};
use crate::{Assert, throw};

/// `class Rational`
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Default)]
pub struct Rational {
    /// Stores the value of the rational is stored in a C++ GMP rational class.
    /// Using this instead of mpq_t allows for easier destruction.
    d_value: Mpq,
}

/// `mpq_class(n, d)` followed by `canonicalize()`.
fn canonical(n: Mpz, d: Mpz) -> Mpq {
    if d == 0 {
        // GMP divides by zero, which raises SIGFPE.
        panic!("division by zero in Rational");
    }
    Mpq::from_integers(n, d)
}

/// `Rational(signed int n)`, and the other constructors from a numerator.
macro_rules! from_numerator {
    ($($t:ty),*) => {$(
        impl From<$t> for Rational {
            fn from(n: $t) -> Self {
                Rational { d_value: Mpq::from(n) }
            }
        }
        impl PartialEq<$t> for Rational {
            fn eq(&self, y: &$t) -> bool {
                self.d_value == *y
            }
        }
        impl PartialOrd<$t> for Rational {
            fn partial_cmp(&self, y: &$t) -> Option<Ordering> {
                self.d_value.partial_cmp(&Mpq::from(*y))
            }
        }
    )*};
}
from_numerator!(i32, u32, i64, u64);

impl From<Integer> for Rational {
    /// `Rational(const Integer& n)`
    fn from(n: Integer) -> Self {
        Rational {
            d_value: Mpq::from(n.d_value),
        }
    }
}

impl From<&Integer> for Rational {
    /// `Rational(const Integer& n)`
    fn from(n: &Integer) -> Self {
        Rational {
            d_value: Mpq::from(&n.d_value),
        }
    }
}

impl From<Mpq> for Rational {
    /// Constructs a Rational from a mpq_class object.
    /// Does a deep copy.
    /// Assumes that the value is in canonical form, and thus does not
    /// have to call canonicalize() on the value.
    fn from(val: Mpq) -> Self {
        Rational { d_value: val }
    }
}

impl Rational {
    /// Constructs a canonical Rational from a numerator: `Rational(signed int
    /// n)`, `Rational(const Integer& n)` and the others.
    pub fn new(n: impl Into<Rational>) -> Self {
        n.into()
    }

    /// Constructs a canonical Rational from a numerator and denominator:
    /// `Rational(signed int n, signed int d)`, `Rational(const Integer& n,
    /// const Integer& d)` and the others.
    pub fn new_frac(n: impl Into<Integer>, d: impl Into<Integer>) -> Self {
        Rational {
            d_value: canonical(n.into().d_value, d.into().d_value),
        }
    }

    /// Constructs a Rational from a C string in a given base (defaults to 10).
    ///
    /// Throws std::invalid_argument if the string is not a valid rational.
    /// For more information about what is a valid rational string,
    /// see GMP's documentation for mpq_set_str().
    pub fn new_str(s: &str, base: Option<u32>) -> Self {
        let base = base.unwrap_or(10);
        // mpq_set_str: a numerator, and a denominator after a '/'.
        let (num, den) = match s.find('/') {
            None => (mpz_set_str(s, base), Some(Mpz::from(1))),
            Some(i) => (mpz_set_str(&s[..i], base), mpz_set_str(&s[i + 1..], base)),
        };
        match (num, den) {
            (Some(n), Some(d)) => Rational {
                d_value: canonical(n, d),
            },
            _ => throw!(invalid_argument::new("mpq_set_str")),
        }
    }

    /// Creates a rational from a decimal string (e.g., <code>"1.5"</code>).
    ///
    /// @param dec a string encoding a decimal number in the format
    /// <code>[0-9]*\.[0-9]*</code>
    ///
    /// Computes a rational given a decimal string. The rational
    /// version of <code>xxx.yyy</code> is <code>xxxyyy/(10^3)</code>.
    pub fn fromDecimal(dec: &str) -> Rational {
        // Find the decimal point, if there is one
        match dec.find('.') {
            Some(i) => {
                // Erase the decimal point, so we have just the numerator.
                let mut s = dec.to_string();
                s.remove(i);
                let numerator = Integer::new_str(&s, None);
                // Compute the denominator: 10 raise to the number of decimal places
                let decPlaces = (dec.len() - (i + 1)) as u32;
                let denominator = Integer::new(10).pow(decPlaces);
                Rational::new_frac(numerator, denominator)
            }
            None => {
                // No decimal point, assume it's just an integer.
                Rational::new_str(dec, None)
            }
        }
    }

    /// Returns a copy of d_value to enable public access of GMP data.
    pub fn getValue(&self) -> &Mpq {
        &self.d_value
    }

    /// Returns the value of numerator of the Rational.
    /// Note that this makes a deep copy of the numerator.
    pub fn getNumerator(&self) -> Integer {
        let n = self.d_value.numerator_ref().clone();
        Integer::from(Mpz::from_sign_and_abs(self.d_value >= 0u32, n))
    }

    /// Returns the value of denominator of the Rational.
    /// Note that this makes a deep copy of the denominator.
    pub fn getDenominator(&self) -> Integer {
        Integer::from(self.d_value.denominator_ref().clone())
    }

    /// Return an exact rational for a double d.
    pub fn fromDouble(d: f64) -> Option<Rational> {
        if d.is_finite() {
            return Mpq::try_from(d).ok().map(Rational::from);
        }
        None
    }

    /// Get a double representation of this Rational, which is
    /// approximate: truncation may occur, overflow may result in
    /// infinity, and underflow may result in zero.
    pub fn getDouble(&self) -> f64 {
        f64::rounding_from(&self.d_value, RoundingMode::Down).0
    }

    pub fn inverse(&self) -> Rational {
        Rational::new_frac(self.getDenominator(), self.getNumerator())
    }

    pub fn cmp(&self, x: &Rational) -> i32 {
        // Don't use mpq_class's cmp() function.
        // The name ends up conflicting with this function.
        mpq_cmp(
            &self.getNumerator().d_value,
            self.d_value.denominator_ref(),
            &x.getNumerator().d_value,
            x.d_value.denominator_ref(),
        ) as i32
    }

    pub fn sgn(&self) -> i32 {
        match self.d_value.sign() {
            Ordering::Less => -1,
            Ordering::Equal => 0,
            Ordering::Greater => 1,
        }
    }

    pub fn isZero(&self) -> bool {
        self.sgn() == 0
    }

    pub fn isOne(&self) -> bool {
        self.d_value == 1u32
    }

    pub fn isNegativeOne(&self) -> bool {
        self.d_value == -1i32
    }

    pub fn abs(&self) -> Rational {
        if self.sgn() < 0 { -self } else { self.clone() }
    }

    pub fn floor(&self) -> Integer {
        let (n, d) = self.num_den();
        Integer::from(n.div_mod(d).0)
    }

    pub fn ceiling(&self) -> Integer {
        let (n, d) = self.num_den();
        Integer::from(n.ceiling_div_mod(d).0)
    }

    pub fn floor_frac(&self) -> Rational {
        self - &Rational::from(self.floor())
    }

    pub fn isIntegral(&self) -> bool {
        *self.d_value.denominator_ref() == 1u32
    }

    /// Returns a string representing the rational in the given base.
    pub fn toString(&self, base: Option<i32>) -> String {
        let base = base.unwrap_or(10);
        let (n, d) = self.num_den();
        if d == 1 {
            mpz_get_str(&n, base)
        } else {
            format!("{}/{}", mpz_get_str(&n, base), mpz_get_str(&d, base))
        }
    }

    /// Computes the hash of the rational from hashes of the numerator and the
    /// denominator.
    pub fn hash(&self) -> usize {
        let (n, d) = self.num_den();
        let numeratorHash = gmpz_hash(&n);
        let denominatorHash = gmpz_hash(&d);
        numeratorHash ^ denominatorHash
    }

    pub fn complexity(&self) -> u32 {
        let numLen = self.getNumerator().length() as u32;
        let denLen = self.getDenominator().length() as u32;
        numLen + denLen
    }

    /// Equivalent to calling (this->abs()).cmp(b.abs())
    pub fn absCmp(&self, q: &Rational) -> i32 {
        let r = self;
        let rsgn = r.sgn();
        let qsgn = q.sgn();
        if rsgn == 0 {
            if qsgn == 0 { 0 } else { -1 }
        } else if qsgn == 0 {
            Assert!(rsgn != 0);
            1
        } else if rsgn > 0 && qsgn > 0 {
            r.cmp(q)
        } else if rsgn < 0 && qsgn < 0 {
            // if r < q < 0, q.cmp(r) = +1, (r.abs()).cmp(q.abs()) = +1
            // if q < r < 0, q.cmp(r) = -1, (r.abs()).cmp(q.abs()) = -1
            // if q = r < 0, q.cmp(r) =  0, (r.abs()).cmp(q.abs()) =  0
            q.cmp(r)
        } else if rsgn < 0 && qsgn > 0 {
            let rpos = -r;
            rpos.cmp(q)
        } else {
            Assert!(rsgn > 0 && (qsgn < 0));
            let qpos = -q;
            r.cmp(&qpos)
        }
    }

    /// The numerator and the denominator as GMP integers.
    fn num_den(&self) -> (Mpz, Mpz) {
        (
            self.getNumerator().d_value,
            Mpz::from(self.d_value.denominator_ref().clone()),
        )
    }
}

/// `struct RationalHashFunction`
pub struct RationalHashFunction;

impl RationalHashFunction {
    pub fn hash(r: &Rational) -> usize {
        r.hash()
    }
}

impl fmt::Display for Rational {
    /// `std::ostream& operator<<(std::ostream& os, const Rational& n)`
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.toString(None))
    }
}

impl fmt::Debug for Rational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.toString(None))
    }
}

impl std::hash::Hash for Rational {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        state.write_usize(Rational::hash(self));
    }
}

impl Neg for &Rational {
    type Output = Rational;
    fn neg(self) -> Rational {
        Rational::from(-&self.d_value)
    }
}

impl Neg for Rational {
    type Output = Rational;
    fn neg(self) -> Rational {
        Rational::from(-self.d_value)
    }
}

/// `Rational operator+(const Rational& y) const` and its relatives, for each
/// combination of owned and borrowed operands.
macro_rules! rational_binop {
    ($trait:ident, $method:ident, $assign_trait:ident, $assign:ident, $op:tt) => {
        impl $trait<&Rational> for &Rational {
            type Output = Rational;
            fn $method(self, y: &Rational) -> Rational {
                Rational::from(&self.d_value $op &y.d_value)
            }
        }
        impl $trait<Rational> for &Rational {
            type Output = Rational;
            fn $method(self, y: Rational) -> Rational {
                Rational::from(&self.d_value $op y.d_value)
            }
        }
        impl $trait<&Rational> for Rational {
            type Output = Rational;
            fn $method(self, y: &Rational) -> Rational {
                Rational::from(self.d_value $op &y.d_value)
            }
        }
        impl $trait<Rational> for Rational {
            type Output = Rational;
            fn $method(self, y: Rational) -> Rational {
                Rational::from(self.d_value $op y.d_value)
            }
        }
        impl $assign_trait<&Rational> for Rational {
            fn $assign(&mut self, y: &Rational) {
                self.d_value = &self.d_value $op &y.d_value;
            }
        }
        impl $assign_trait<Rational> for Rational {
            fn $assign(&mut self, y: Rational) {
                self.d_value = &self.d_value $op y.d_value;
            }
        }
    };
}
rational_binop!(Add, add, AddAssign, add_assign, +);
rational_binop!(Sub, sub, SubAssign, sub_assign, -);
rational_binop!(Mul, mul, MulAssign, mul_assign, *);
rational_binop!(Div, div, DivAssign, div_assign, /);
