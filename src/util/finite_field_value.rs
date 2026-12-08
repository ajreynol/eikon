//! Port of src/util/finite_field_value.{h,cpp}.
//!
//! A finite-field element, implemented as a wrapper around Integer.
//!
//! TODOs:
//! * extend to non-prime fields
//!   (https://github.com/cvc5/cvc5-wishues/issues/139)
//! * consider montgomery form (https://github.com/cvc5/cvc5-wishues/issues/140)
//!
//! cvc5 defines `==` on the value and the field size, but `<`, `<=`, `>` and
//! `>=` on the value alone; [`PartialOrd`] keeps those four as they are, and
//! its `partial_cmp` agrees with them and with `==` (it is `None` for equal
//! values of different fields).

use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, AddAssign, Div, DivAssign, Mul, MulAssign, Neg, Sub, SubAssign};

use crate::Assert;
use crate::util::hash::PairHashFunction;
use crate::util::integer::Integer;

/// Stores a field size that have been validated to be prime
#[derive(Clone, Debug)]
pub struct FfSize {
    pub d_val: Integer,
}

impl FfSize {
    /// `FfSize(Integer size)`, `FfSize(int size)` and `FfSize(size_t size)`
    pub fn new(size: impl Into<Integer>) -> Self {
        let d_val = size.into();
        // we only support prime fields right now
        Assert!(d_val.isProbablePrime(), "not prime: {}", d_val);
        FfSize { d_val }
    }
}

impl<'a> From<&'a FfSize> for &'a Integer {
    /// `operator const Integer&() const`
    fn from(size: &'a FfSize) -> &'a Integer {
        &size.d_val
    }
}

/// `bool operator==(const FfSize& y) const` and `operator!=`
impl PartialEq for FfSize {
    fn eq(&self, y: &FfSize) -> bool {
        self.d_val == y.d_val
    }
}

impl Eq for FfSize {}

/// `class FiniteFieldValue`
#[derive(Clone, Debug)]
pub struct FiniteFieldValue {
    /// Class invariants:
    ///  - no overflows: d_value < d_modulus
    ///  - no negative numbers: d_value >= 0
    d_size: FfSize,
    d_value: Integer,
}

impl FiniteFieldValue {
    /// `FiniteFieldValue(const Integer& val, const FfSize& size)`
    pub fn new(val: &Integer, size: &FfSize) -> Self {
        FiniteFieldValue {
            d_size: size.clone(),
            // normalize value into [0, size)
            d_value: val.floorDivideRemainder(&size.d_val),
        }
    }

    /// Construct the zero in this field: `FiniteFieldValue(const FfSize&
    /// size)`.
    pub fn new_zero(size: &FfSize) -> Self {
        FiniteFieldValue {
            d_size: size.clone(),
            d_value: Integer::new(0),
        }
    }

    /// Get value.
    pub fn getValue(&self) -> &Integer {
        &self.d_value
    }

    /// Is zero?
    pub fn isZero(&self) -> bool {
        self.d_value.isZero()
    }

    /// Is one?
    pub fn isOne(&self) -> bool {
        self.d_value.isOne()
    }

    /// Get field size.
    pub fn getFieldSize(&self) -> &Integer {
        (&self.d_size).into()
    }

    /// Return value.
    pub fn toInteger(&self) -> Integer {
        self.d_value.clone()
    }

    /// Return Integer of smallest absolute value that represents this.
    ///
    /// For fields of odd size, there is always a unique representative of
    /// smallest absolute value.
    ///
    /// For GF(2), the multiplicative identity is represented as "1", not "-1".
    pub fn toSignedInteger(&self) -> Integer {
        let half_size = self.d_size.d_val.divByPow2(1) + Integer::new(1);
        if self.d_value < half_size {
            self.d_value.clone()
        } else {
            &self.d_value - &self.d_size.d_val
        }
    }

    /// Return string representation (of the value as a signed integer).
    pub fn toString(&self) -> std::string::String {
        self.toSignedInteger().toString(None)
    }

    /// Return hash value.
    pub fn hash(&self) -> usize {
        PairHashFunction::hash(self.d_value.hash(), self.d_size.d_val.hash())
    }

    /// Reciprocal. Crashes on 0.
    pub fn recip(&self) -> FiniteFieldValue {
        Assert!(!self.d_value.isZero());
        FiniteFieldValue::new(&self.d_value.modInverse(&self.d_size.d_val), &self.d_size)
    }

    // -----------------------------------------------------------------------
    // Static helpers.
    // -----------------------------------------------------------------------

    /// Create zero bit-vector of given size.
    pub fn mkZero(size: &Integer) -> FiniteFieldValue {
        FiniteFieldValue::new(&Integer::new(0), &FfSize::new(size.clone()))
    }

    /// Create bit-vector representing value 1 of given size.
    pub fn mkOne(size: &Integer) -> FiniteFieldValue {
        FiniteFieldValue::new(&Integer::new(1), &FfSize::new(size.clone()))
    }

    /// bring d_value back into the range below
    fn normalize(&mut self) {
        self.d_value = self.d_value.floorDivideRemainder(&self.d_size.d_val);
    }
}

/// Hash function for the FfSize constants.
pub struct FfSizeHashFunction;

impl FfSizeHashFunction {
    pub fn hash(to: &FfSize) -> usize {
        to.d_val.hash()
    }
}

/// Hash function for the FiniteFieldValue.
pub struct FiniteFieldValueHashFunction;

impl FiniteFieldValueHashFunction {
    pub fn hash(ff: &FiniteFieldValue) -> usize {
        ff.hash()
    }
}

// -----------------------------------------------------------------------
// Operators
// -----------------------------------------------------------------------

// (Dis)Equality ---------------------------------------------------------

/// Return true if x is equal to 'y', and with `!=`, if x is not equal to 'y'
/// (which cvc5 writes out as the negation of this).
impl PartialEq for FiniteFieldValue {
    fn eq(&self, y: &FiniteFieldValue) -> bool {
        if self.d_size != y.d_size {
            return false;
        }
        self.d_value == y.d_value
    }
}

impl Eq for FiniteFieldValue {}

// Unsigned Inequality ---------------------------------------------------

impl PartialOrd for FiniteFieldValue {
    fn partial_cmp(&self, y: &FiniteFieldValue) -> Option<Ordering> {
        if self == y {
            Some(Ordering::Equal)
        } else if self < y {
            Some(Ordering::Less)
        } else if self > y {
            Some(Ordering::Greater)
        } else {
            None
        }
    }

    /// Return true if x is unsigned less than finite field 'y'.
    fn lt(&self, y: &FiniteFieldValue) -> bool {
        self.d_value < y.d_value
    }

    /// Return true if x is unsigned less than or equal to finite field 'y'.
    fn le(&self, y: &FiniteFieldValue) -> bool {
        self.d_value <= y.d_value
    }

    /// Return true if x is unsigned greater than finite field 'y'.
    fn gt(&self, y: &FiniteFieldValue) -> bool {
        self.d_value > y.d_value
    }

    /// Return true if x is unsigned greater than or equal to finite field 'y'.
    fn ge(&self, y: &FiniteFieldValue) -> bool {
        self.d_value >= y.d_value
    }
}

// Arithmetic operations -------------------------------------------------

impl Add<&FiniteFieldValue> for &FiniteFieldValue {
    type Output = FiniteFieldValue;
    /// Return a finite field representing the addition (x + y).
    fn add(self, y: &FiniteFieldValue) -> FiniteFieldValue {
        let x = self;
        Assert!(
            x.d_size == y.d_size,
            "Size mismatch: {} != {}",
            x.d_size,
            y.d_size
        );
        let sum = x.d_value.modAdd(&y.d_value, &x.d_size.d_val);
        FiniteFieldValue::new(&sum, &x.d_size)
    }
}

impl Sub<&FiniteFieldValue> for &FiniteFieldValue {
    type Output = FiniteFieldValue;
    /// Return a finite field representing the subtraction (x - y).
    fn sub(self, y: &FiniteFieldValue) -> FiniteFieldValue {
        let x = self;
        Assert!(
            x.d_size == y.d_size,
            "Size mismatch: {} != {}",
            x.d_size,
            y.d_size
        );
        FiniteFieldValue::new(&(&x.d_value - &y.d_value), &x.d_size)
    }
}

impl Neg for &FiniteFieldValue {
    type Output = FiniteFieldValue;
    /// Return a finite field representing the negation of x.
    fn neg(self) -> FiniteFieldValue {
        let x = self;
        FiniteFieldValue::new(&(&x.d_size.d_val - &x.d_value), &x.d_size)
    }
}

impl Neg for FiniteFieldValue {
    type Output = FiniteFieldValue;
    fn neg(self) -> FiniteFieldValue {
        -&self
    }
}

impl Mul<&FiniteFieldValue> for &FiniteFieldValue {
    type Output = FiniteFieldValue;
    /// Return a finite field representing the multiplication (x * y).
    fn mul(self, y: &FiniteFieldValue) -> FiniteFieldValue {
        let x = self;
        Assert!(
            x.d_size == y.d_size,
            "Size mismatch: {} != {}",
            x.d_size,
            y.d_size
        );
        let prod = x.d_value.modMultiply(&y.d_value, &x.d_size.d_val);
        FiniteFieldValue::new(&prod, &x.d_size)
    }
}

impl Div<&FiniteFieldValue> for &FiniteFieldValue {
    type Output = FiniteFieldValue;
    /// Return a finite field representing the division (x / y).
    #[allow(clippy::suspicious_arithmetic_impl)]
    fn div(self, y: &FiniteFieldValue) -> FiniteFieldValue {
        self * &y.recip()
    }
}

/// The binary operators above for owned operands.
macro_rules! ffv_binop_owned {
    ($trait:ident, $method:ident) => {
        impl $trait<FiniteFieldValue> for &FiniteFieldValue {
            type Output = FiniteFieldValue;
            fn $method(self, y: FiniteFieldValue) -> FiniteFieldValue {
                self.$method(&y)
            }
        }
        impl $trait<&FiniteFieldValue> for FiniteFieldValue {
            type Output = FiniteFieldValue;
            fn $method(self, y: &FiniteFieldValue) -> FiniteFieldValue {
                (&self).$method(y)
            }
        }
        impl $trait<FiniteFieldValue> for FiniteFieldValue {
            type Output = FiniteFieldValue;
            fn $method(self, y: FiniteFieldValue) -> FiniteFieldValue {
                (&self).$method(&y)
            }
        }
    };
}
ffv_binop_owned!(Add, add);
ffv_binop_owned!(Sub, sub);
ffv_binop_owned!(Mul, mul);
ffv_binop_owned!(Div, div);

// In-Place Arithmetic ---------------------------------------------------

impl AddAssign<&FiniteFieldValue> for FiniteFieldValue {
    fn add_assign(&mut self, y: &FiniteFieldValue) {
        Assert!(
            self.d_size == y.d_size,
            "Size mismatch: {} != {}",
            self.d_size,
            y.d_size
        );
        self.d_value += &y.d_value;
        self.normalize();
    }
}

impl SubAssign<&FiniteFieldValue> for FiniteFieldValue {
    fn sub_assign(&mut self, y: &FiniteFieldValue) {
        Assert!(
            self.d_size == y.d_size,
            "Size mismatch: {} != {}",
            self.d_size,
            y.d_size
        );
        self.d_value -= &y.d_value;
        self.normalize();
    }
}

impl MulAssign<&FiniteFieldValue> for FiniteFieldValue {
    fn mul_assign(&mut self, y: &FiniteFieldValue) {
        Assert!(
            self.d_size == y.d_size,
            "Size mismatch: {} != {}",
            self.d_size,
            y.d_size
        );
        self.d_value *= &y.d_value;
        self.normalize();
    }
}

impl DivAssign<&FiniteFieldValue> for FiniteFieldValue {
    fn div_assign(&mut self, y: &FiniteFieldValue) {
        Assert!(
            self.d_size == y.d_size,
            "Size mismatch: {} != {}",
            self.d_size,
            y.d_size
        );
        self.d_value *= y.d_value.modInverse(&self.d_size.d_val);
        self.normalize();
    }
}

// -----------------------------------------------------------------------
// Output stream
// -----------------------------------------------------------------------

impl fmt::Display for FiniteFieldValue {
    /// `std::ostream& operator<<(std::ostream& os, const FiniteFieldValue& ff)`
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.toString())
    }
}

impl fmt::Display for FfSize {
    /// `std::ostream& operator<<(std::ostream& os, const FfSize& ff)`
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.d_val)
    }
}
