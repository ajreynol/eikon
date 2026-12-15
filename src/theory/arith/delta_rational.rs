//! Port of src/theory/arith/delta_rational.{h,cpp}.
//!
//! The arithmetic operators are Rust's operator traits on `&DeltaRational`,
//! as for `Rational`; `cmp` and `compare` keep their names, and the
//! comparison operators are `PartialEq` and `PartialOrd`, in cvc5's terms
//! (`<=` compares the standard parts, then the infinitesimal ones).

use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, AddAssign, Div, DivAssign, Mul, MulAssign, Neg, Sub};

use crate::base::exception::Exception;
use crate::util::integer::Integer;
use crate::util::rational::Rational;
use crate::{Assert, exception_class, throw};

#[derive(Clone, Debug)]
pub struct DeltaRationalException {
    pub(crate) base: Exception,
}

exception_class!(DeltaRationalException: Exception, base);

impl DeltaRationalException {
    pub fn new(op: &str, a: &DeltaRational, b: &DeltaRational) -> DeltaRationalException {
        DeltaRationalException {
            base: Exception::new(format!(
                "Operation [{op}] between DeltaRational values {a} and {b} is not a DeltaRational."
            )),
        }
    }
}

/// A DeltaRational is a pair of rationals (c,k) that represent the number
///   c + kd
/// where d is an implicit system wide symbolic infinitesimal.
#[derive(Clone, Debug, Default)]
pub struct DeltaRational {
    c: Rational,
    k: Rational,
}

impl From<Rational> for DeltaRational {
    fn from(base: Rational) -> DeltaRational {
        DeltaRational {
            c: base,
            k: Rational::default(),
        }
    }
}

impl From<&Rational> for DeltaRational {
    fn from(base: &Rational) -> DeltaRational {
        DeltaRational::from(base.clone())
    }
}

impl DeltaRational {
    pub fn new(base: &Rational, coeff: &Rational) -> DeltaRational {
        DeltaRational {
            c: base.clone(),
            k: coeff.clone(),
        }
    }

    pub fn getInfinitesimalPart(&self) -> &Rational {
        &self.k
    }

    pub fn getNoninfinitesimalPart(&self) -> &Rational {
        &self.c
    }

    pub fn sgn(&self) -> i32 {
        let s = self.getNoninfinitesimalPart().sgn();
        if s == 0 { self.infinitesimalSgn() } else { s }
    }

    pub fn infinitesimalSgn(&self) -> i32 {
        self.getInfinitesimalPart().sgn()
    }

    pub fn infinitesimalIsZero(&self) -> bool {
        self.getInfinitesimalPart().isZero()
    }

    pub fn noninfinitesimalIsZero(&self) -> bool {
        self.getNoninfinitesimalPart().isZero()
    }

    pub fn isZero(&self) -> bool {
        self.noninfinitesimalIsZero() && self.infinitesimalIsZero()
    }

    pub fn cmp(&self, other: &DeltaRational) -> i32 {
        let cmp = self.c.cmp(&other.c);
        if cmp == 0 { self.k.cmp(&other.k) } else { cmp }
    }

    pub fn abs(&self) -> DeltaRational {
        if self.sgn() >= 0 {
            self.clone()
        } else {
            self * &Rational::from(-1)
        }
    }

    pub fn compare(&self, other: &DeltaRational) -> i32 {
        let cmpRes = self.c.cmp(&other.c);
        if cmpRes != 0 {
            cmpRes
        } else {
            self.k.cmp(&other.k)
        }
    }

    pub fn isIntegral(&self) -> bool {
        if self.infinitesimalIsZero() {
            self.getNoninfinitesimalPart().isIntegral()
        } else {
            false
        }
    }

    pub fn floor(&self) -> Integer {
        if self.getNoninfinitesimalPart().isIntegral() {
            if self.getInfinitesimalPart().sgn() >= 0 {
                self.getNoninfinitesimalPart().getNumerator()
            } else {
                self.getNoninfinitesimalPart().getNumerator() - Integer::from(1)
            }
        } else {
            self.getNoninfinitesimalPart().floor()
        }
    }

    pub fn ceiling(&self) -> Integer {
        if self.getNoninfinitesimalPart().isIntegral() {
            if self.getInfinitesimalPart().sgn() <= 0 {
                self.getNoninfinitesimalPart().getNumerator()
            } else {
                self.getNoninfinitesimalPart().getNumerator() + Integer::from(1)
            }
        } else {
            self.getNoninfinitesimalPart().ceiling()
        }
    }

    /// Only well defined if both this and y are integral.
    pub fn euclidianDivideQuotient(&self, y: &DeltaRational) -> Integer {
        if self.isIntegral() && y.isIntegral() {
            let ti = self.floor();
            let yi = y.floor();
            ti.euclidianDivideQuotient(&yi)
        } else {
            throw!(DeltaRationalException::new(
                "euclidianDivideQuotient",
                self,
                y
            ))
        }
    }

    /// Only well defined if both this and y are integral.
    pub fn euclidianDivideRemainder(&self, y: &DeltaRational) -> Integer {
        if self.isIntegral() && y.isIntegral() {
            let ti = self.floor();
            let yi = y.floor();
            ti.euclidianDivideRemainder(&yi)
        } else {
            throw!(DeltaRationalException::new(
                "euclidianDivideRemainder",
                self,
                y
            ))
        }
    }

    pub fn toString(&self) -> String {
        format!(
            "({},{})",
            self.getNoninfinitesimalPart().toString(None),
            self.getInfinitesimalPart().toString(None)
        )
    }

    pub fn substituteDelta(&self, d: &Rational) -> Rational {
        self.getNoninfinitesimalPart() + &(d * self.getInfinitesimalPart())
    }

    /// Computes a sufficient upperbound to separate two DeltaRationals.
    /// This value is stored in res.
    /// For any rational d such that
    ///   0 < d < res
    /// then
    ///   a < b if and only if substituteDelta(a, d) < substituteDelta(b,d).
    /// (Similar relationships hold for for a == b and a > b.)
    /// Precondition: res > 0
    pub fn seperatingDelta(res: &mut Rational, a: &DeltaRational, b: &DeltaRational) {
        Assert!(res.sgn() > 0);

        let cmp = a.cmp(b);
        if cmp != 0 {
            let aLeqB = cmp < 0;

            let min = if aLeqB { a } else { b };
            let max = if aLeqB { b } else { a };

            let pinf = min.getInfinitesimalPart();
            let cinf = max.getInfinitesimalPart();

            let pmaj = min.getNoninfinitesimalPart();
            let cmaj = max.getNoninfinitesimalPart();

            if pmaj == cmaj {
                Assert!(pinf < cinf);
                // any value of delta preserves the order
            } else if pinf == cinf {
                Assert!(pmaj < cmaj);
                // any value of delta preserves the order
            } else {
                Assert!(pinf != cinf && pmaj != cmaj);
                let denDiffAbs = (cinf - pinf).abs();

                let numDiff = cmaj - pmaj;
                Assert!(numDiff.sgn() >= 0);
                Assert!(denDiffAbs.sgn() > 0);
                let ratio = &numDiff / &denDiffAbs;
                Assert!(ratio.sgn() > 0);

                if ratio < *res {
                    *res = ratio;
                }
            }
        }
    }

    pub fn complexity(&self) -> u32 {
        self.c.complexity() + self.k.complexity()
    }

    pub fn approx(&self, deltaSub: f64) -> f64 {
        let maj = self.getNoninfinitesimalPart().getDouble();
        let min = deltaSub * self.getInfinitesimalPart().getDouble();
        maj + min
    }
}

impl Add<&DeltaRational> for &DeltaRational {
    type Output = DeltaRational;
    fn add(self, other: &DeltaRational) -> DeltaRational {
        let tmpC = &self.c + &other.c;
        let tmpK = &self.k + &other.k;
        DeltaRational { c: tmpC, k: tmpK }
    }
}

impl Mul<&Rational> for &DeltaRational {
    type Output = DeltaRational;
    fn mul(self, a: &Rational) -> DeltaRational {
        let tmpC = a * &self.c;
        let tmpK = a * &self.k;
        DeltaRational { c: tmpC, k: tmpK }
    }
}

/// Multiplies (this->c + this->k * delta) * (a.c + a.k * delta)
/// This can be done whenever this->k or a.k is 0.
/// Otherwise, the result is not a DeltaRational and a DeltaRationalException
/// is thrown.
impl Mul<&DeltaRational> for &DeltaRational {
    type Output = DeltaRational;
    fn mul(self, a: &DeltaRational) -> DeltaRational {
        if self.infinitesimalIsZero() {
            a * self.getNoninfinitesimalPart()
        } else if a.infinitesimalIsZero() {
            self * a.getNoninfinitesimalPart()
        } else {
            throw!(DeltaRationalException::new("operator*", self, a))
        }
    }
}

impl Sub<&DeltaRational> for &DeltaRational {
    type Output = DeltaRational;
    fn sub(self, a: &DeltaRational) -> DeltaRational {
        let negOne = Rational::from(Integer::from(-1));
        self + &(a * &negOne)
    }
}

impl Neg for &DeltaRational {
    type Output = DeltaRational;
    fn neg(self) -> DeltaRational {
        DeltaRational {
            c: -&self.c,
            k: -&self.k,
        }
    }
}

impl Div<&Rational> for &DeltaRational {
    type Output = DeltaRational;
    fn div(self, a: &Rational) -> DeltaRational {
        let tmpC = &self.c / a;
        let tmpK = &self.k / a;
        DeltaRational { c: tmpC, k: tmpK }
    }
}

impl Div<&Integer> for &DeltaRational {
    type Output = DeltaRational;
    fn div(self, a: &Integer) -> DeltaRational {
        let a = Rational::from(a);
        let tmpC = &self.c / &a;
        let tmpK = &self.k / &a;
        DeltaRational { c: tmpC, k: tmpK }
    }
}

/// Divides (*this) / (a.c + a.k * delta)
/// This can be done when a.k is 0 and a.c is non-zero.
/// Otherwise, the result is not a DeltaRational and a DeltaRationalException
/// is thrown.
impl Div<&DeltaRational> for &DeltaRational {
    type Output = DeltaRational;
    fn div(self, a: &DeltaRational) -> DeltaRational {
        if a.infinitesimalIsZero() {
            self / a.getNoninfinitesimalPart()
        } else {
            throw!(DeltaRationalException::new("operator/", self, a))
        }
    }
}

impl PartialEq for DeltaRational {
    fn eq(&self, other: &DeltaRational) -> bool {
        (self.k == other.k) && (self.c == other.c)
    }
}

impl Eq for DeltaRational {}

impl PartialOrd for DeltaRational {
    fn partial_cmp(&self, other: &DeltaRational) -> Option<Ordering> {
        Some(Ord::cmp(self, other))
    }
}

/// eikon: `operator<=` compares the standard parts, then the infinitesimal
/// ones, and `<`, `>=` and `>` are defined from it; this is the order they
/// make.
impl Ord for DeltaRational {
    fn cmp(&self, other: &DeltaRational) -> Ordering {
        DeltaRational::cmp(self, other).cmp(&0)
    }
}

impl MulAssign<&Rational> for DeltaRational {
    fn mul_assign(&mut self, a: &Rational) {
        self.c *= a;
        self.k *= a;
    }
}

impl AddAssign<&DeltaRational> for DeltaRational {
    fn add_assign(&mut self, other: &DeltaRational) {
        self.c += &other.c;
        self.k += &other.k;
    }
}

impl DivAssign<&Rational> for DeltaRational {
    fn div_assign(&mut self, a: &Rational) {
        Assert!(!a.isZero());
        self.c /= a;
        self.k /= a;
    }
}

impl fmt::Display for DeltaRational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "({},{})",
            self.getNoninfinitesimalPart(),
            self.getInfinitesimalPart()
        )
    }
}
