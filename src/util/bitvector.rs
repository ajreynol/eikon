//! Port of src/util/bitvector.{h,cpp}.
//!
//! A fixed-size bit-vector, implemented as a wrapper around Integer.
//!
//! The sizes and indices are C++ `uint32_t`, whose arithmetic wraps; it is
//! written with `wrapping_add` and `wrapping_sub` here.
//!
//! Not ported: `BitVector::mkRandom`, which nothing in cvc5 calls and which
//! needs `Integer::mkRandom`, not ported either.

use std::cmp::Ordering;
use std::fmt;
use std::marker::PhantomData;
use std::ops::{Add, BitAnd, BitOr, BitXor, Mul, Neg, Not, Sub};

use crate::Assert;
use crate::util::hash::PairHashFunction;
use crate::util::integer::Integer;

/// `class BitVector`
#[derive(Clone, Debug)]
pub struct BitVector {
    /// Class invariants:
    ///  - no overflows: d_value < 2^d_size
    ///  - no negative numbers: d_value >= 0
    d_size: u32,
    d_value: Integer,
}

impl Default for BitVector {
    /// `BitVector(uint32_t size = 0)`, with the default size.
    fn default() -> Self {
        BitVector::new_size(0)
    }
}

impl BitVector {
    /// `BitVector(uint32_t size, const Integer& val)`, and the constructors
    /// from a 32-bit and from a 64-bit unsigned integer, `BitVector(uint32_t
    /// size, uint32_t z)` and `BitVector(uint32_t size, uint64_t z)`.
    ///
    /// Note: we use an explicit bit-width here to be consistent across
    /// platforms (long is 32-bit when compiling 64-bit binaries on
    /// Windows but 64-bit on Linux) and to prevent ambiguous overloads.
    pub fn new(size: u32, val: impl Into<Integer>) -> Self {
        BitVector {
            d_size: size,
            d_value: val.into().modByPow2(size),
        }
    }

    /// `BitVector(uint32_t size = 0)`
    pub fn new_size(size: u32) -> Self {
        BitVector {
            d_size: size,
            d_value: Integer::new(0),
        }
    }

    /// `BitVector(uint32_t size, const BitVector& q)`
    pub fn new_bv(size: u32, q: &BitVector) -> Self {
        BitVector {
            d_size: size,
            d_value: q.d_value.modByPow2(size),
        }
    }

    /// BitVector constructor.
    ///
    /// The value of the bit-vector is passed in as string of base 2, 10 or 16.
    /// The size of resulting bit-vector is
    /// - base  2: the size of the binary string
    /// - base 10: the min. size required to represent the decimal as a bit-vector
    /// - base 16: the max. size required to represent the hexadecimal as a
    ///   bit-vector (4 * size of the given value string)
    ///
    /// @param num The value of the bit-vector in string representation.
    ///            This cannot be a negative value.
    /// @param base The base of the string representation.
    ///
    /// `BitVector(const std::string& num, uint32_t base = 2)`
    pub fn new_str(num: &str, base: Option<u32>) -> Self {
        let base = base.unwrap_or(2);
        Assert!(base == 2 || base == 10 || base == 16);
        // num[0] of an empty std::string is '\0'.
        Assert!(num.bytes().next() != Some(b'-'));
        let d_value = Integer::new_str(num, Some(base));
        Assert!(d_value == d_value.abs());
        // Compute the length, *without* any negative sign.
        let d_size = match base {
            10 => d_value.length() as u32,
            16 => (num.len() * 4) as u32,
            _ => num.len() as u32,
        };
        BitVector { d_size, d_value }
    }

    /// Get size (bit-width).
    pub fn getSize(&self) -> u32 {
        self.d_size
    }

    /// Get value.
    pub fn getValue(&self) -> &Integer {
        &self.d_value
    }

    /// Return value.
    pub fn toInteger(&self) -> Integer {
        self.d_value.clone()
    }

    /// Return Integer corresponding to two's complement interpretation of this.
    pub fn toSignedInteger(&self) -> Integer {
        let size = self.d_size;
        let sign_bit = self.d_value.extractBitRange(1, size.wrapping_sub(1));
        let val = self.d_value.extractBitRange(size.wrapping_sub(1), 0);
        Integer::new(-1) * sign_bit.multiplyByPow2(size.wrapping_sub(1)) + val
    }

    /// Return (binary) string representation.
    pub fn toString(&self, base: Option<u32>) -> String {
        let base = base.unwrap_or(2);
        let str = self.d_value.toString(Some(base as i32));
        if base == 2 && self.d_size as usize > str.len() {
            let zeroes = "0".repeat(self.d_size as usize - str.len());
            zeroes + &str
        } else {
            str
        }
    }

    /// Return hash value.
    pub fn hash(&self) -> usize {
        PairHashFunction::hash(self.d_value.hash(), self.d_size as usize)
    }

    /// Set bit at index 'i' to given value.
    /// Returns a reference to this bit-vector to allow for chaining.
    ///
    /// value: True to set bit to 1, and false to set it to 0.
    ///
    /// Note: Least significant bit is at index 0.
    pub fn setBit(&mut self, i: u32, value: bool) -> &mut BitVector {
        Assert!(i < self.d_size);
        self.d_value.setBit(i, value);
        self
    }

    /// Return true if bit at index 'i' is 1, and false otherwise.
    pub fn isBitSet(&self, i: u32) -> bool {
        Assert!(i < self.d_size);
        self.d_value.isBitSet(i)
    }

    /// Return k if the value of this is equal to 2^{k-1}, and zero otherwise.
    pub fn isPow2(&self) -> u32 {
        self.d_value.isPow2()
    }

    /// @return True if this bit-vector represents value 1.
    pub fn is_one(&self) -> bool {
        self.d_value == Integer::new(1)
    }

    /* -----------------------------------------------------------------------
     ** Operators
     * ----------------------------------------------------------------------- */

    /* String Operations ----------------------------------------------------- */

    /// Return the concatenation of this and bit-vector 'other'.
    pub fn concat(&self, other: &BitVector) -> BitVector {
        BitVector::new(
            self.d_size.wrapping_add(other.d_size),
            self.d_value.multiplyByPow2(other.d_size) + &other.d_value,
        )
    }

    /// Return the bit range from index 'high' to index 'low'.
    pub fn extract(&self, high: u32, low: u32) -> BitVector {
        Assert!(high < self.d_size);
        Assert!(low <= high);
        BitVector::new(
            high.wrapping_sub(low).wrapping_add(1),
            self.d_value
                .extractBitRange(high.wrapping_sub(low).wrapping_add(1), low),
        )
    }

    /* Unsigned Inequality --------------------------------------------------- */

    /// Return true if this is unsigned less than bit-vector 'y'.
    /// This function is a synonym for operator < but performs additional
    /// argument checks.
    pub fn unsignedLessThan(&self, y: &BitVector) -> bool {
        Assert!(self.d_size == y.d_size);
        Assert!(self.d_value >= 0);
        Assert!(y.d_value >= 0);
        self.d_value < y.d_value
    }

    /// Return true if this is unsigned less than or equal to bit-vector 'y'.
    /// This function is a synonym for operator >= but performs additional
    /// argument checks.
    pub fn unsignedLessThanEq(&self, y: &BitVector) -> bool {
        Assert!(self.d_size == y.d_size);
        Assert!(self.d_value >= 0);
        Assert!(y.d_value >= 0);
        self.d_value <= y.d_value
    }

    /* Signed Inequality ----------------------------------------------------- */

    /// Return true if this is signed less than bit-vector 'y'.
    pub fn signedLessThan(&self, y: &BitVector) -> bool {
        Assert!(self.d_size == y.d_size);
        Assert!(self.d_value >= 0);
        Assert!(y.d_value >= 0);
        let a = self.toSignedInteger();
        let b = y.toSignedInteger();

        a < b
    }

    /// Return true if this is signed less than or equal to bit-vector 'y'.
    pub fn signedLessThanEq(&self, y: &BitVector) -> bool {
        Assert!(self.d_size == y.d_size);
        Assert!(self.d_value >= 0);
        Assert!(y.d_value >= 0);
        let a = self.toSignedInteger();
        let b = y.toSignedInteger();

        a <= b
    }

    /* Arithmetic operations ------------------------------------------------- */

    /// Total division function.
    /// Returns a bit-vector representing 2^d_size-1 (signed: -1) when the
    /// denominator is zero, and a bit-vector representing the unsigned division
    /// (this / y), otherwise.
    pub fn unsignedDivTotal(&self, y: &BitVector) -> BitVector {
        Assert!(self.d_size == y.d_size);
        // d_value / 0 = -1 = 2^d_size - 1
        if y.d_value == 0 {
            return BitVector::new(
                self.d_size,
                Integer::new(1).oneExtend(1, self.d_size.wrapping_sub(1)),
            );
        }
        Assert!(self.d_value >= 0);
        Assert!(y.d_value > 0);
        BitVector::new(self.d_size, self.d_value.floorDivideQuotient(&y.d_value))
    }

    /// Total remainder function.
    /// Returns this when the denominator is zero, and the unsigned remainder
    /// (this % y), otherwise.
    pub fn unsignedRemTotal(&self, y: &BitVector) -> BitVector {
        Assert!(self.d_size == y.d_size);
        if y.d_value == 0 {
            return BitVector::new(self.d_size, self.d_value.clone());
        }
        Assert!(self.d_value >= 0);
        Assert!(y.d_value > 0);
        BitVector::new(self.d_size, self.d_value.floorDivideRemainder(&y.d_value))
    }

    /* Extend operations ----------------------------------------------------- */

    /// Return a bit-vector representing this extended by 'n' zero bits.
    pub fn zeroExtend(&self, n: u32) -> BitVector {
        BitVector::new(self.d_size.wrapping_add(n), self.d_value.clone())
    }

    /// Return a bit-vector representing this extended by 'n' bits of the value
    /// of the signed bit.
    pub fn signExtend(&self, n: u32) -> BitVector {
        let sign_bit = self.d_value.extractBitRange(1, self.d_size.wrapping_sub(1));
        if sign_bit == Integer::new(0) {
            return BitVector::new(self.d_size.wrapping_add(n), self.d_value.clone());
        }
        let val = self.d_value.oneExtend(self.d_size, n);
        BitVector::new(self.d_size.wrapping_add(n), val)
    }

    /* Shift operations ------------------------------------------------------ */

    /// Return a bit-vector representing a left shift of this by 'y'.
    pub fn leftShift(&self, y: &BitVector) -> BitVector {
        if y.d_value > Integer::new(self.d_size) {
            return BitVector::new(self.d_size, Integer::new(0));
        }
        if y.d_value == 0 {
            return self.clone();
        }
        // making sure we don't lose information casting
        Assert!(y.d_value < Integer::new(1).multiplyByPow2(32));
        let amount = y.d_value.toUnsignedInt();
        let res = self.d_value.multiplyByPow2(amount);
        BitVector::new(self.d_size, res)
    }

    /// Return a bit-vector representing a logical right shift of this by 'y'.
    pub fn logicalRightShift(&self, y: &BitVector) -> BitVector {
        if y.d_value > Integer::new(self.d_size) {
            return BitVector::new(self.d_size, Integer::new(0));
        }
        // making sure we don't lose information casting
        Assert!(y.d_value < Integer::new(1).multiplyByPow2(32));
        let amount = y.d_value.toUnsignedInt();
        let res = self.d_value.divByPow2(amount);
        BitVector::new(self.d_size, res)
    }

    /// Return a bit-vector representing an arithmetic right shift of this
    /// by 'y'.
    pub fn arithRightShift(&self, y: &BitVector) -> BitVector {
        let sign_bit = self.d_value.extractBitRange(1, self.d_size.wrapping_sub(1));
        if y.d_value > Integer::new(self.d_size) {
            if sign_bit == Integer::new(0) {
                return BitVector::new(self.d_size, Integer::new(0));
            } else {
                return BitVector::new(
                    self.d_size,
                    Integer::new(self.d_size).multiplyByPow2(self.d_size) - Integer::new(1),
                );
            }
        }

        if y.d_value == 0 {
            return self.clone();
        }

        // making sure we don't lose information casting
        Assert!(y.d_value < Integer::new(1).multiplyByPow2(32));

        let amount = y.d_value.toUnsignedInt();
        let rest = self.d_value.divByPow2(amount);

        if sign_bit == Integer::new(0) {
            return BitVector::new(self.d_size, rest);
        }
        let res = rest.oneExtend(self.d_size.wrapping_sub(amount), amount);
        BitVector::new(self.d_size, res)
    }

    /* -----------------------------------------------------------------------
     ** Static helpers.
     * ----------------------------------------------------------------------- */

    /// Create zero bit-vector of given size.
    /// @param size The bit-width.
    /// @return The bit-vector.
    pub fn mkZero(size: u32) -> BitVector {
        Assert!(size > 0);
        BitVector::new_size(size)
    }

    /// Create bit-vector representing value 1 of given size.
    /// @param size The bit-width.
    /// @return The bit-vector.
    pub fn mkOne(size: u32) -> BitVector {
        Assert!(size > 0);
        BitVector::new(size, 1u32)
    }

    /// Create bit-vector of ones of given size.
    /// @param size The bit-width.
    /// @return The bit-vector.
    pub fn mkOnes(size: u32) -> BitVector {
        Assert!(size > 0);
        BitVector::new(1, Integer::new(1)).signExtend(size.wrapping_sub(1))
    }

    /// Create bit-vector representing the minimum signed value of given size.
    /// @param size The bit-width.
    /// @return The bit-vector.
    pub fn mkMinSigned(size: u32) -> BitVector {
        Assert!(size > 0);
        let mut res = BitVector::new_size(size);
        res.setBit(size.wrapping_sub(1), true);
        res
    }

    /// Create bit-vector representing the maximum signed value of given size.
    /// @param size The bit-width.
    /// @return The bit-vector.
    pub fn mkMaxSigned(size: u32) -> BitVector {
        Assert!(size > 0);
        !BitVector::mkMinSigned(size)
    }
}

/* (Dis)Equality --------------------------------------------------------- */

impl PartialEq for BitVector {
    /// @return True if bit-vector `a` is equal to bit-vector `b`.
    ///
    /// `bool operator==(const BitVector& a, const BitVector& b)`; `operator!=`
    /// is its negation.
    fn eq(&self, b: &BitVector) -> bool {
        let a = self;
        if a.getSize() != b.getSize() {
            return false;
        }
        a.getValue() == b.getValue()
    }
}

impl Eq for BitVector {}

/* Unsigned Inequality --------------------------------------------------- */

impl PartialOrd for BitVector {
    /// `operator<`, `operator<=`, `operator>` and `operator>=`: whether
    /// bit-vector `a` is unsigned less than (or equal to, greater than, greater
    /// than or equal to) bit-vector `b`.
    ///
    /// As in cvc5, they compare the values and not the sizes, so two
    /// bit-vectors of different sizes and the same value are neither equal
    /// nor ordered: `a <= b` and `a >= b` hold, and `a == b` does not.
    fn partial_cmp(&self, b: &BitVector) -> Option<Ordering> {
        self.getValue().partial_cmp(b.getValue())
    }
}

/// The traits of a binary operator of `BitVector` for owned operands, given
/// its implementation for borrowed ones.
macro_rules! bitvector_binop {
    ($trait:ident, $method:ident) => {
        impl $trait<BitVector> for &BitVector {
            type Output = BitVector;
            fn $method(self, b: BitVector) -> BitVector {
                $trait::$method(self, &b)
            }
        }
        impl $trait<&BitVector> for BitVector {
            type Output = BitVector;
            fn $method(self, b: &BitVector) -> BitVector {
                $trait::$method(&self, b)
            }
        }
        impl $trait<BitVector> for BitVector {
            type Output = BitVector;
            fn $method(self, b: BitVector) -> BitVector {
                $trait::$method(&self, &b)
            }
        }
    };
}

/* Bit-wise operations --------------------------------------------------- */

impl BitXor<&BitVector> for &BitVector {
    type Output = BitVector;
    /// @return A bit-vector representing the bit-wise xor of bit-vectors `a`
    ///         and `b`.
    fn bitxor(self, b: &BitVector) -> BitVector {
        let a = self;
        Assert!(a.getSize() == b.getSize());
        BitVector::new(a.getSize(), a.getValue().bitwiseXor(b.getValue()))
    }
}
bitvector_binop!(BitXor, bitxor);

impl BitOr<&BitVector> for &BitVector {
    type Output = BitVector;
    /// @return A bit-vector representing the bit-wise or of bit-vectors `a`
    ///         and `b`.
    fn bitor(self, b: &BitVector) -> BitVector {
        let a = self;
        Assert!(a.getSize() == b.getSize());
        BitVector::new(a.getSize(), a.getValue().bitwiseOr(b.getValue()))
    }
}
bitvector_binop!(BitOr, bitor);

impl BitAnd<&BitVector> for &BitVector {
    type Output = BitVector;
    /// @return A bit-vector representing the bit-wise and of bit-vectors `a`
    ///         and `b`.
    fn bitand(self, b: &BitVector) -> BitVector {
        let a = self;
        Assert!(a.getSize() == b.getSize());
        BitVector::new(a.getSize(), a.getValue().bitwiseAnd(b.getValue()))
    }
}
bitvector_binop!(BitAnd, bitand);

impl Not for &BitVector {
    type Output = BitVector;
    /// @return A bit-vector representing the bit-wise not of bit-vector `a`.
    ///
    /// `BitVector operator~(const BitVector& a)`
    fn not(self) -> BitVector {
        let a = self;
        BitVector::new(a.getSize(), a.getValue().bitwiseNot())
    }
}

impl Not for BitVector {
    type Output = BitVector;
    fn not(self) -> BitVector {
        !&self
    }
}

/* Arithmetic operations ------------------------------------------------- */

impl Add<&BitVector> for &BitVector {
    type Output = BitVector;
    /// @return A bit-vector representing the addition of bit-vectors `a` and `b`.
    fn add(self, b: &BitVector) -> BitVector {
        let a = self;
        Assert!(a.getSize() == b.getSize());
        let sum = a.getValue() + b.getValue();
        BitVector::new(a.getSize(), sum)
    }
}
bitvector_binop!(Add, add);

impl Sub<&BitVector> for &BitVector {
    type Output = BitVector;
    /// @return A bit-vector representing the subtraction of bit-vectors `a` and `b`.
    fn sub(self, b: &BitVector) -> BitVector {
        let a = self;
        Assert!(a.getSize() == b.getSize());
        // to maintain the invariant that we are only adding BitVectors of the
        // same size
        let one = BitVector::new(a.getSize(), Integer::new(1));
        a + !b + &one
    }
}
bitvector_binop!(Sub, sub);

impl Neg for &BitVector {
    type Output = BitVector;
    /// @return A bit-vector representing the negation of bit-vector `a`.
    fn neg(self) -> BitVector {
        let a = self;
        let one = BitVector::new(a.getSize(), Integer::new(1));
        !a + &one
    }
}

impl Neg for BitVector {
    type Output = BitVector;
    fn neg(self) -> BitVector {
        -&self
    }
}

impl Mul<&BitVector> for &BitVector {
    type Output = BitVector;
    /// @return A bit-vector representing the multiplication of bit-vectors `a`
    ///         and `b`.
    fn mul(self, b: &BitVector) -> BitVector {
        let a = self;
        Assert!(a.getSize() == b.getSize());
        let prod = a.getValue() * b.getValue();
        BitVector::new(a.getSize(), prod)
    }
}
bitvector_binop!(Mul, mul);

/* -----------------------------------------------------------------------
 * BitVector structs
 * ----------------------------------------------------------------------- */

/// The structure representing the extraction operation for bit-vectors. The
/// operation maps bit-vectors to bit-vector of size <code>high - low + 1</code>
/// by taking the bits at indices <code>high ... low</code>
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BitVectorExtract {
    /// The high bit of the range for this extract
    pub d_high: u32,
    /// The low bit of the range for this extract
    pub d_low: u32,
}

impl BitVectorExtract {
    pub fn new(high: u32, low: u32) -> Self {
        BitVectorExtract {
            d_high: high,
            d_low: low,
        }
    }
}

/// The structure representing the extraction of one Boolean bit.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BitVectorBit {
    /// The index of the bit
    pub d_bitIndex: u32,
}

impl BitVectorBit {
    pub fn new(i: u32) -> Self {
        BitVectorBit { d_bitIndex: i }
    }
}

/// The structs of one `uint32_t` with a conversion to it: `struct $name {
/// uint32_t $field; $name(uint32_t $param); operator uint32_t() const; }`.
/// cvc5 defines no `operator==` for them, so `==` compares the converted
/// values, which is the derived `PartialEq`.
macro_rules! uint32_struct {
    ($(#[$doc:meta])* $name:ident, $field:ident, $param:ident) => {
        $(#[$doc])*
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub struct $name {
            pub $field: u32,
        }

        impl $name {
            pub fn new($param: u32) -> Self {
                $name { $field: $param }
            }
        }

        impl From<$name> for u32 {
            /// `operator uint32_t() const`
            fn from(x: $name) -> u32 {
                x.$field
            }
        }
    };
}

uint32_struct!(
    /// `struct BitVectorSize`
    BitVectorSize,
    d_size,
    size
);
uint32_struct!(
    /// `struct BitVectorRepeat`
    BitVectorRepeat,
    d_repeatAmount,
    repeatAmount
);
uint32_struct!(
    /// `struct BitVectorZeroExtend`
    BitVectorZeroExtend,
    d_zeroExtendAmount,
    zeroExtendAmount
);
uint32_struct!(
    /// `struct BitVectorSignExtend`
    BitVectorSignExtend,
    d_signExtendAmount,
    signExtendAmount
);
uint32_struct!(
    /// `struct BitVectorRotateLeft`
    BitVectorRotateLeft,
    d_rotateLeftAmount,
    rotateLeftAmount
);
uint32_struct!(
    /// `struct BitVectorRotateRight`
    BitVectorRotateRight,
    d_rotateRightAmount,
    rotateRightAmount
);
uint32_struct!(
    /// `struct IntToBitVector`
    IntToBitVector,
    d_size,
    size
);

/* -----------------------------------------------------------------------
 * Hash Function structs
 * ----------------------------------------------------------------------- */

/// Hash function for the BitVector constants.
pub struct BitVectorHashFunction;

impl BitVectorHashFunction {
    pub fn hash(bv: &BitVector) -> usize {
        bv.hash()
    }
}

/// Hash function for the BitVectorExtract objects.
pub struct BitVectorExtractHashFunction;

impl BitVectorExtractHashFunction {
    pub fn hash(extract: &BitVectorExtract) -> usize {
        let mut hash = extract.d_low as usize;
        // `extract.d_high + 0x9e3779b9` is a sum of two 32-bit unsigned
        // integers, which wraps before it is widened to size_t.
        hash ^= (extract.d_high.wrapping_add(0x9e3779b9) as usize)
            .wrapping_add(hash << 6)
            .wrapping_add(hash >> 2);
        hash
    }
}

/// Hash function for the BitVectorBit objects.
pub struct BitVectorBitHashFunction;

impl BitVectorBitHashFunction {
    pub fn hash(b: &BitVectorBit) -> usize {
        b.d_bitIndex as usize
    }
}

/// `template <typename T> struct UnsignedHashFunction`
pub struct UnsignedHashFunction<T>(PhantomData<T>);

impl<T: Copy + Into<u32>> UnsignedHashFunction<T> {
    pub fn hash(x: &T) -> usize {
        let x: u32 = (*x).into();
        x as usize
    }
}

/* -----------------------------------------------------------------------
 * Output stream
 * ----------------------------------------------------------------------- */

impl fmt::Display for BitVector {
    /// `std::ostream& operator<<(std::ostream& os, const BitVector& bv)`
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.toString(None))
    }
}

impl fmt::Display for BitVectorExtract {
    /// `std::ostream& operator<<(std::ostream& os, const BitVectorExtract& bv)`
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}:{}]", self.d_high, self.d_low)
    }
}

impl fmt::Display for BitVectorBit {
    /// `std::ostream& operator<<(std::ostream& os, const BitVectorBit& bv)`
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}]", self.d_bitIndex)
    }
}

impl fmt::Display for IntToBitVector {
    /// `std::ostream& operator<<(std::ostream& os, const IntToBitVector& bv)`
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}]", self.d_size)
    }
}

/// `os << x` for the structs that have no `operator<<` of their own: C++
/// converts them with `operator uint32_t()` and prints the number.
macro_rules! uint32_struct_display {
    ($($name:ident),*) => {$(
        impl fmt::Display for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, "{}", u32::from(*self))
            }
        }
    )*};
}
uint32_struct_display!(
    BitVectorSize,
    BitVectorRepeat,
    BitVectorZeroExtend,
    BitVectorSignExtend,
    BitVectorRotateLeft,
    BitVectorRotateRight
);
