//! Port of src/util/integer_gmp_imp.{h,cpp}.
//!
//! A multi-precision integer constant. cvc5 keeps it in GMP's `mpz_class`;
//! eikon keeps it in malachite's `Integer` (docs/porting.md, "Where Rust
//! forces a difference"), and reproduces what GMP does where cvc5 shows it:
//! parsing, printing, hashing and the rounding of each division.
//!
//! Not ported: `mkRandom`, which only random number generation uses, outside
//! safe mode.

use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};

use malachite_base::num::arithmetic::traits::{
    CeilingDivMod, DivExact, DivMod, DivisibleBy, Pow, Sign, UnsignedAbs,
};
use malachite_base::num::conversion::traits::{ConvertibleFrom, ToStringBase, WrappingFrom};
use malachite_base::num::logic::traits::{BitAccess, CountOnes, SignificantBits};
use malachite_nz::integer::Integer as Mpz;
use malachite_nz::natural::Natural;

use crate::base::stdexcept::invalid_argument;
use crate::util::gmp_util::{gmpz_hash, mpz_probab_prime_p, mpz_set_str};
use crate::util::integer_parse::isValidIntegerLiteral;
use crate::{Assert, throw};

/// `class Integer`
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Default)]
pub struct Integer {
    /// The value of the rational is stored in a C++ GMP integer class.
    /// Using this instead of mpz_t allows for easier destruction.
    pub(crate) d_value: Mpz,
}

/// Construct the GMP value for s in the given base, rejecting anything outside
/// the syntax that both Integer implementations accept. GMP itself silently
/// ignores whitespace anywhere in the string, so that "1 2" reads as 12, and
/// reads a prefix with no digits such as "0x" as zero.
fn parseInt(s: &str, base: u32) -> Mpz {
    if !isValidIntegerLiteral(s, base) {
        throw!(invalid_argument::new(format!(
            "Integer() failed to parse value \"{s}\" in base {base}"
        )));
    }
    match mpz_set_str(s, base) {
        Some(v) => v,
        None => throw!(invalid_argument::new("mpz_set_str")),
    }
}

/// `Integer(signed int z)` and the other constructors from a machine
/// integer.
macro_rules! from_machine_integer {
    ($($t:ty),*) => {$(
        impl From<$t> for Integer {
            fn from(z: $t) -> Self {
                Integer { d_value: Mpz::from(z) }
            }
        }
        impl PartialEq<$t> for Integer {
            fn eq(&self, y: &$t) -> bool {
                self.d_value == *y
            }
        }
        impl PartialOrd<$t> for Integer {
            fn partial_cmp(&self, y: &$t) -> Option<Ordering> {
                self.d_value.partial_cmp(&Mpz::from(*y))
            }
        }
    )*};
}
from_machine_integer!(i32, u32, i64, u64);

impl From<Mpz> for Integer {
    /// Constructs an Integer by copying a GMP C++ primitive.
    fn from(val: Mpz) -> Self {
        Integer { d_value: val }
    }
}

impl From<Natural> for Integer {
    fn from(val: Natural) -> Self {
        Integer {
            d_value: Mpz::from(val),
        }
    }
}

impl Integer {
    /// eikon only: `Integer(z)` in a constant expression. A `static const`
    /// member of a cvc5 class that holds an Integer (`Cardinality::INTEGERS`)
    /// is an associated `const` in eikon, which needs a `const fn` to build.
    pub const fn new_const(z: i64) -> Integer {
        Integer {
            d_value: Mpz::const_from_signed(z),
        }
    }
}

impl Integer {
    /// `Integer(signed int z)`, `Integer(unsigned long int z)`, and the other
    /// constructors from a machine integer.
    pub fn new(z: impl Into<Integer>) -> Self {
        z.into()
    }

    /// `Integer(const std::string& s, unsigned base = 10)` and
    /// `Integer(const char* s, unsigned base = 10)`.
    ///
    /// Throws std::invalid_argument if the string is not a valid integer.
    pub fn new_str(s: &str, base: Option<u32>) -> Self {
        Integer {
            d_value: parseInt(s, base.unwrap_or(10)),
        }
    }

    /// Returns a copy of d_value to enable public access of GMP data.
    pub fn getValue(&self) -> &Mpz {
        &self.d_value
    }

    /// Return the bit-wise or of this and the given Integer.
    pub fn bitwiseOr(&self, y: &Integer) -> Integer {
        Integer::from(&self.d_value | &y.d_value)
    }

    /// Return the bit-wise and of this and the given Integer.
    pub fn bitwiseAnd(&self, y: &Integer) -> Integer {
        Integer::from(&self.d_value & &y.d_value)
    }

    /// Return the bit-wise exclusive or of this and the given Integer.
    pub fn bitwiseXor(&self, y: &Integer) -> Integer {
        Integer::from(&self.d_value ^ &y.d_value)
    }

    /// Return the bit-wise not of this Integer.
    pub fn bitwiseNot(&self) -> Integer {
        Integer::from(!&self.d_value)
    }

    /// Return this*(2^pow).
    pub fn multiplyByPow2(&self, pow: u32) -> Integer {
        Integer::from(&self.d_value << pow)
    }

    /// Set the ith bit of the current Integer to 'value'.
    pub fn setBit(&mut self, i: u32, value: bool) {
        if value {
            self.d_value.set_bit(i as u64);
        } else {
            self.d_value.clear_bit(i as u64);
        }
    }

    /// Return true if bit at index 'i' is 1, and false otherwise.
    pub fn isBitSet(&self, i: u32) -> bool {
        !self.extractBitRange(1, i).isZero()
    }

    /// Returns the integer with the binary representation of 'size' bits
    /// extended with 'amount' 1's.
    pub fn oneExtend(&self, size: u32, amount: u32) -> Integer {
        // check that the size is accurate
        Assert!(*self < Integer::new(1).multiplyByPow2(size));
        let mut res = self.d_value.clone();
        // `size + amount` is a sum of unsigned ints, which wraps.
        for i in size..size.wrapping_add(amount) {
            res.set_bit(i as u64);
        }
        Integer::from(res)
    }

    /// Return a 32 bit unsigned integer representation of this Integer.
    ///
    /// As `mpz_get_ui`: the least significant bits of the absolute value.
    pub fn toUnsignedInt(&self) -> u32 {
        u64::wrapping_from(self.d_value.unsigned_abs_ref()) as u32
    }

    /// Extract a range of bits from index 'low' to (excluding) 'low + bitCount'.
    /// Note: corresponds to the extract operator of theory BV.
    pub fn extractBitRange(&self, bitCount: u32, low: u32) -> Integer {
        // bitCount = high-low+1
        let high = low.wrapping_add(bitCount).wrapping_sub(1);
        let rem = fdiv_r_2exp(&self.d_value, high.wrapping_add(1) as u64);
        Integer::from(rem >> low)
    }

    /// Returns the floor(this / y)
    pub fn floorDivideQuotient(&self, y: &Integer) -> Integer {
        Integer::from((&self.d_value).div_mod(&y.d_value).0)
    }

    /// Returns r == this - floor(this/y)*y
    pub fn floorDivideRemainder(&self, y: &Integer) -> Integer {
        Integer::from((&self.d_value).div_mod(&y.d_value).1)
    }

    /// Computes a floor quotient and remainder for x divided by y.
    pub fn floorQR(q: &mut Integer, r: &mut Integer, x: &Integer, y: &Integer) {
        let (qv, rv) = (&x.d_value).div_mod(&y.d_value);
        q.d_value = qv;
        r.d_value = rv;
    }

    /// Returns the ceil(this / y).
    pub fn ceilingDivideQuotient(&self, y: &Integer) -> Integer {
        Integer::from((&self.d_value).ceiling_div_mod(&y.d_value).0)
    }

    /// Returns the ceil(this / y).
    pub fn ceilingDivideRemainder(&self, y: &Integer) -> Integer {
        Integer::from((&self.d_value).ceiling_div_mod(&y.d_value).1)
    }

    /// Computes a quotient and remainder according to Boute's Euclidean
    /// definition. euclidianDivideQuotient, euclidianDivideRemainder.
    ///
    /// Boute, Raymond T. (April 1992).
    /// The Euclidean definition of the functions div and mod.
    /// ACM Transactions on Programming Languages and Systems (TOPLAS)
    /// ACM Press. 14 (2): 127 - 144. doi:10.1145/128861.128862.
    pub fn euclidianQR(q: &mut Integer, r: &mut Integer, x: &Integer, y: &Integer) {
        // compute the floor and then fix the value up if needed.
        Self::floorQR(q, r, x, y);

        if r.strictlyNegative() {
            // if r < 0
            // abs(r) < abs(y)
            // - abs(y) < r < 0, then 0 < r + abs(y) < abs(y)
            // n = y * q + r
            // n = y * q - abs(y) + r + abs(y)
            if r.sgn() >= 0 {
                // y = abs(y)
                // n = y * q - y + r + y
                // n = y * (q-1) + (r+y)
                *q -= &Integer::new(1);
                *r += y;
            } else {
                // y = -abs(y)
                // n = y * q + y + r - y
                // n = y * (q+1) + (r-y)
                *q += &Integer::new(1);
                *r -= y;
            }
        }
    }

    /// Returns the quotient according to Boute's Euclidean definition.
    /// See the documentation for euclidianQR.
    pub fn euclidianDivideQuotient(&self, y: &Integer) -> Integer {
        let (mut q, mut r) = (Integer::default(), Integer::default());
        Self::euclidianQR(&mut q, &mut r, self, y);
        q
    }

    /// Returns the remainder according to Boute's Euclidean definition.
    /// See the documentation for euclidianQR.
    pub fn euclidianDivideRemainder(&self, y: &Integer) -> Integer {
        let (mut q, mut r) = (Integer::default(), Integer::default());
        Self::euclidianQR(&mut q, &mut r, self, y);
        r
    }

    /// If y divides *this, then exactQuotient returns (this/y).
    pub fn exactQuotient(&self, y: &Integer) -> Integer {
        Assert!(y.divides(self));
        Integer::from((&self.d_value).div_exact(&y.d_value))
    }

    /// Returns y mod 2^exp.
    pub fn modByPow2(&self, exp: u32) -> Integer {
        Integer::from(fdiv_r_2exp(&self.d_value, exp as u64))
    }

    /// Returns y / 2^exp.
    pub fn divByPow2(&self, exp: u32) -> Integer {
        Integer::from(&self.d_value >> exp)
    }

    /// Return 1 if this is > 0, 0 if it is 0, and -1 if it is < 0.
    pub fn sgn(&self) -> i32 {
        match self.d_value.sign() {
            Ordering::Less => -1,
            Ordering::Equal => 0,
            Ordering::Greater => 1,
        }
    }

    /// Return true if this is > 0.
    pub fn strictlyPositive(&self) -> bool {
        self.sgn() > 0
    }

    /// Return true if this is < 0.
    pub fn strictlyNegative(&self) -> bool {
        self.sgn() < 0
    }

    /// Return true if this is 0.
    pub fn isZero(&self) -> bool {
        self.sgn() == 0
    }

    /// Return true if this is 1.
    pub fn isOne(&self) -> bool {
        self.d_value == 1
    }

    /// Return true if this is -1.
    pub fn isNegativeOne(&self) -> bool {
        self.d_value == -1
    }

    /// Raise this Integer to the power 'exp'.
    pub fn pow(&self, exp: u32) -> Integer {
        Integer::from((&self.d_value).pow(exp as u64))
    }

    /// Return the greatest common divisor of this integer with another.
    pub fn gcd(&self, y: &Integer) -> Integer {
        use malachite_base::num::arithmetic::traits::Gcd;
        Integer::from(
            self.d_value
                .unsigned_abs_ref()
                .gcd(y.d_value.unsigned_abs_ref()),
        )
    }

    /// Return the least common multiple of this integer with another.
    pub fn lcm(&self, y: &Integer) -> Integer {
        use malachite_base::num::arithmetic::traits::Lcm;
        Integer::from(
            self.d_value
                .unsigned_abs_ref()
                .lcm(y.d_value.unsigned_abs_ref()),
        )
    }

    /// Compute addition of this Integer x + y modulo m.
    pub fn modAdd(&self, y: &Integer, m: &Integer) -> Integer {
        Integer::from(mpz_mod(&(&self.d_value + &y.d_value), &m.d_value))
    }

    /// Compute multiplication of this Integer x * y modulo m.
    pub fn modMultiply(&self, y: &Integer, m: &Integer) -> Integer {
        Integer::from(mpz_mod(&(&self.d_value * &y.d_value), &m.d_value))
    }

    /// Compute modular inverse x^-1 of this Integer x modulo m with m > 0.
    /// Returns a value x^-1 with 0 <= x^-1 < m such that x * x^-1 = 1 modulo m
    /// if such an inverse exists, and -1 otherwise.
    ///
    /// Such an inverse only exists if
    ///   - x is non-zero
    ///   - x and m are coprime, i.e., if gcd (x, m) = 1
    ///
    /// Note that if x and m are coprime, then x^-1 > 0 if m > 1 and x^-1 = 0
    /// if m = 1 (the zero ring).
    pub fn modInverse(&self, m: &Integer) -> Integer {
        Assert!(*m > 0, "m must be greater than zero");
        // As mpz_invert: the cofactor of x in gcdext(x, m), made positive.
        let (mut g, mut s, mut t) = (Integer::default(), Integer::default(), Integer::default());
        Self::extendedGcd(&mut g, &mut s, &mut t, self, m);
        if !g.isOne() {
            return Integer::new(-1);
        }
        if s.strictlyNegative() {
            if m.strictlyNegative() {
                return &s - m;
            }
            return &s + m;
        }
        s
    }

    /// Return true if 'y' divides this integer.
    /// Note: All non-zero integers devide zero, and zero does not divide zero.
    pub fn divides(&self, y: &Integer) -> bool {
        // mpz_divisible_p(y, this): whether y = q * this for some q; zero
        // divides only zero.
        (&y.d_value).divisible_by(&self.d_value)
    }

    /// Return the absolute value of this integer.
    pub fn abs(&self) -> Integer {
        if self.d_value >= 0 {
            self.clone()
        } else {
            -self
        }
    }

    /// Return a string representation of this Integer.
    pub fn toString(&self, base: Option<i32>) -> String {
        mpz_get_str(&self.d_value, base.unwrap_or(10))
    }

    /// Return true if this Integer fits into a signed int.
    pub fn fitsSignedInt(&self) -> bool {
        i32::convertible_from(&self.d_value)
    }

    /// Return true if this Integer fits into an unsigned int.
    pub fn fitsUnsignedInt(&self) -> bool {
        u32::convertible_from(&self.d_value)
    }

    /// Return the signed int representation of this Integer.
    pub fn getSignedInt(&self) -> i32 {
        // ensure there isn't overflow
        Assert!(
            self.fitsSignedInt(),
            "Overflow detected in Integer::getSignedInt()."
        );
        self.getLong() as i32
    }

    /// Return the unsigned int representation of this Integer.
    pub fn getUnsignedInt(&self) -> u32 {
        // ensure there isn't overflow
        Assert!(
            self.fitsUnsignedInt(),
            "Overflow detected in Integer::getUnsignedInt()"
        );
        self.getUnsignedLong() as u32
    }

    /// Return the signed long representation of this Integer.
    ///
    /// As `mpz_get_si` where it does not fit: the least significant bits of
    /// the absolute value, with the sign.
    pub fn getLong(&self) -> i64 {
        // ensure there it fits
        Assert!(
            i64::convertible_from(&self.d_value),
            "Overflow detected in Integer::getLong()."
        );
        // mpz_get_si
        let zl = u64::wrapping_from(self.d_value.unsigned_abs_ref());
        match self.sgn() {
            1 => (zl & i64::MAX as u64) as i64,
            -1 => -1 - (zl.wrapping_sub(1) & i64::MAX as u64) as i64,
            _ => 0,
        }
    }

    /// Return the unsigned long representation of this Integer.
    ///
    /// As `mpz_get_ui` where it does not fit: the least significant bits of
    /// the absolute value.
    pub fn getUnsignedLong(&self) -> u64 {
        // ensure that it fits
        Assert!(
            u64::convertible_from(&self.d_value),
            "Overflow detected in Integer::getUnsignedLong()."
        );
        u64::wrapping_from(self.d_value.unsigned_abs_ref())
    }

    /// Return the int64_t representation of this Integer.
    pub fn getSigned64(&self) -> i64 {
        // On the platforms cvc5 is built for, int64_t and signed long have
        // the same size.
        self.getLong()
    }

    /// Return the uint64_t representation of this Integer.
    pub fn getUnsigned64(&self) -> u64 {
        self.getUnsignedLong()
    }

    /// Computes the hash of the node from the first word of the
    /// numerator, the denominator.
    pub fn hash(&self) -> usize {
        gmpz_hash(&self.d_value)
    }

    /// Returns true iff bit n is set.
    ///
    /// @param n the bit to test (0 == least significant bit)
    /// @return true if bit n is set in this integer; false otherwise
    pub fn testBit(&self, n: u32) -> bool {
        self.d_value.get_bit(n as u64)
    }

    /// Returns k if the integer is equal to 2^(k-1)
    /// @return k if the integer is equal to 2^(k-1) and 0 otherwise
    pub fn isPow2(&self) -> u32 {
        if self.d_value <= 0 {
            return 0;
        }
        let n = self.d_value.unsigned_abs_ref();
        // check that the number of ones in the binary representation is 1
        if n.count_ones() == 1 {
            // return the index of the first one plus 1
            return n.significant_bits() as u32;
        }
        0
    }

    /// If x != 0, returns the smallest n s.t. 2^{n-1} <= abs(x) < 2^{n}.
    /// If x == 0, returns 1.
    pub fn length(&self) -> usize {
        if self.sgn() == 0 {
            1
        } else {
            self.d_value.unsigned_abs_ref().significant_bits() as usize
        }
    }

    /// Returns whether `x` is probably a prime.
    ///
    /// A false result is always accurate, but a true result may be inaccurate
    /// with small (approximately 2^{-60}) probability.
    ///
    /// GMP tests the absolute value, so that -7 is prime.
    pub fn isProbablePrime(&self) -> bool {
        mpz_probab_prime_p(&self.d_value, 30) > 0
    }

    /// Return the greatest common divisor of a and b, and in addition set s and t
    /// to coefficients satisfying a*s + b*t = g.
    ///
    /// Note: The returned Integer is always positive, even if one or both of a
    ///       and b are negative (or zero if both inputs are zero). For more
    ///       details, see https://gmplib.org/manual/Number-Theoretic-Functions.
    ///
    /// The coefficients are GMP's: normally |s| < |b|/(2g) and |t| < |a|/(2g),
    /// which defines them uniquely; if |a| = |b|, then s = 0 and t = sgn(b);
    /// otherwise s = sgn(a) if b = 0 or |b| = 2g, and t = sgn(b) if a = 0 or
    /// |a| = 2g.
    pub fn extendedGcd(
        g: &mut Integer,
        s: &mut Integer,
        t: &mut Integer,
        a: &Integer,
        b: &Integer,
    ) {
        let (gv, sv, tv) = gcdext(&a.d_value, &b.d_value);
        g.d_value = gv;
        s.d_value = sv;
        t.d_value = tv;
    }

    /// Returns a reference to the minimum of two integers.
    pub fn min<'a>(a: &'a Integer, b: &'a Integer) -> &'a Integer {
        if a <= b { a } else { b }
    }

    /// Returns a reference to the maximum of two integers.
    pub fn max<'a>(a: &'a Integer, b: &'a Integer) -> &'a Integer {
        if a >= b { a } else { b }
    }
}

/// `mpz_fdiv_r_2exp(r, n, b)`: n mod 2^b, rounding the quotient down.
fn fdiv_r_2exp(n: &Mpz, b: u64) -> Mpz {
    use malachite_base::num::arithmetic::traits::ModPowerOf2;
    Mpz::from(n.mod_power_of_2(b))
}

/// `mpz_mod(r, n, d)`: n mod |d|, which is never negative.
fn mpz_mod(n: &Mpz, d: &Mpz) -> Mpz {
    let d = Mpz::from(d.unsigned_abs());
    n.div_mod(&d).1
}

/// `mpz_get_str(NULL, base, x)`: digits in lower case for a positive base,
/// upper case for a negative one, with a leading '-' for a negative value.
pub(crate) fn mpz_get_str(x: &Mpz, base: i32) -> String {
    let b = base.unsigned_abs().max(2) as u8;
    let s = x.to_string_base(b);
    if base < 0 { s.to_uppercase() } else { s }
}

/// `mpz_gcdext(g, s, t, a, b)`, with GMP's choice of cofactors.
fn gcdext(a: &Mpz, b: &Mpz) -> (Mpz, Mpz, Mpz) {
    use malachite_base::num::arithmetic::traits::ExtendedGcd;
    let sgn = |x: &Mpz| -> Mpz {
        match x.sign() {
            Ordering::Less => Mpz::from(-1),
            Ordering::Equal => Mpz::from(0),
            Ordering::Greater => Mpz::from(1),
        }
    };
    let aa = a.unsigned_abs_ref();
    let ab = b.unsigned_abs_ref();
    if aa == ab {
        return (Mpz::from(aa.clone()), Mpz::from(0), sgn(b));
    }
    if *ab == 0u32 {
        return (Mpz::from(aa.clone()), sgn(a), Mpz::from(0));
    }
    if *aa == 0u32 {
        return (Mpz::from(ab.clone()), Mpz::from(0), sgn(b));
    }
    let (g, s0, _) = aa.clone().extended_gcd(ab.clone());
    let g = Mpz::from(g);
    let two_g = &g * Mpz::from(2);
    // The cofactor of |a| is unique modulo |b|/g; choose the one with
    // |s| < |b|/(2g), or s = 1 if |b| = 2g.
    let s = if two_g == *ab {
        Mpz::from(1)
    } else {
        let m = Mpz::from(ab.clone()).div_exact(&g);
        let mut s = s0.div_mod(&m).1;
        if &s * Mpz::from(2) > m {
            s -= &m;
        }
        s
    };
    // a*s + b*t = g, with the signs of a and b.
    let s = if a.sign() == Ordering::Less { -s } else { s };
    let t = (&g - a * &s).div_exact(b);
    (g, s, t)
}

impl fmt::Display for Integer {
    /// `std::ostream& operator<<(std::ostream& os, const Integer& n)`
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.toString(None))
    }
}

impl fmt::Debug for Integer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.toString(None))
    }
}

impl std::hash::Hash for Integer {
    /// `std::hash<cvc5::internal::Integer>`
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        state.write_usize(Integer::hash(self));
    }
}

impl Neg for &Integer {
    type Output = Integer;
    /// Overload negation operator.
    fn neg(self) -> Integer {
        Integer::from(-&self.d_value)
    }
}

impl Neg for Integer {
    type Output = Integer;
    fn neg(self) -> Integer {
        Integer::from(-self.d_value)
    }
}

/// `Integer operator+(const Integer& y) const` and its relatives, for each
/// combination of owned and borrowed operands.
macro_rules! integer_binop {
    ($trait:ident, $method:ident, $assign_trait:ident, $assign:ident, $op:tt) => {
        impl $trait<&Integer> for &Integer {
            type Output = Integer;
            fn $method(self, y: &Integer) -> Integer {
                Integer::from(&self.d_value $op &y.d_value)
            }
        }
        impl $trait<Integer> for &Integer {
            type Output = Integer;
            fn $method(self, y: Integer) -> Integer {
                Integer::from(&self.d_value $op y.d_value)
            }
        }
        impl $trait<&Integer> for Integer {
            type Output = Integer;
            fn $method(self, y: &Integer) -> Integer {
                Integer::from(self.d_value $op &y.d_value)
            }
        }
        impl $trait<Integer> for Integer {
            type Output = Integer;
            fn $method(self, y: Integer) -> Integer {
                Integer::from(self.d_value $op y.d_value)
            }
        }
        impl $assign_trait<&Integer> for Integer {
            fn $assign(&mut self, y: &Integer) {
                self.d_value = &self.d_value $op &y.d_value;
            }
        }
        impl $assign_trait<Integer> for Integer {
            fn $assign(&mut self, y: Integer) {
                self.d_value = &self.d_value $op y.d_value;
            }
        }
    };
}
integer_binop!(Add, add, AddAssign, add_assign, +);
integer_binop!(Sub, sub, SubAssign, sub_assign, -);
integer_binop!(Mul, mul, MulAssign, mul_assign, *);
