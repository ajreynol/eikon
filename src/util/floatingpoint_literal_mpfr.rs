//! Port of src/util/floatingpoint_literal_mpfr.{h,cpp}.
//!
//! MPFR-based floating-point literal implementation.
//!
//! Ported from Bitwuzla's MPFR floating-point implementation, see
//! https://github.com/bitwuzla/bitwuzla/blob/main/src/solver/fp/floating_point.cpp
//! (Copyright (C) 2022 by the Bitwuzla authors, MIT license).
//!
//! This is the `FPLit` of the reference build ([`crate::util::floatingpoint_literal`]).
//! It holds its base class `FloatingPointLiteral` as its first field, and
//! dereferences to it. MPFR itself is not bound: the MPFR 4.2.2 functions
//! that this file calls (4.2.2 is the version the reference build links) are
//! reproduced on [`Integer`] in the module [`mpfr`] at the end of the file,
//! including MPFR's exponent range, which, as in MPFR, is state of the thread
//! that `setMpfrEminmax` sets. The arithmetic of cvc5's code here is that of
//! its C++ types (`uint32_t`, `uint64_t`, `int64_t`): it wraps, written with
//! `wrapping_*`, including where C++ leaves an overflow or an over-wide
//! shift undefined, which the reference build compiles to the machine's
//! wrapping operations.
//!
//! Safe mode rejects the floating-point operations and reaches only the
//! constants: the literal of an IEEE bit-vector, the special constants,
//! `pack`, `==` and the classification that those need. Not ported: the
//! constructor from a bit-vector value with a rounding mode, `fromRational`,
//! the assignment operators, the arithmetic (`absolute`, `negate`, `add`,
//! `sub`, `mult`, `div`, `fma`, `sqrt`, `rti`, `rem`, `maxTotal`,
//! `minTotal`), `operator<=` and `operator<`, `getUnpackedExponent` and
//! `getUnpackedSignificand` (which go through symfpu), `getSign`,
//! `isSubnormal`, `isPositive`, the conversions (`convert`,
//! `convertToSBVTotal`, `convertToUBVTotal`, `convertToRational`), and the
//! helpers only they use (`rm2mpfr`, `rmToMpfr`, `toMpz`, `toInteger`).
//! `asMPFR`, which casts a `FloatingPointLiteral` to this class, is the
//! identity here. `clone()`, the polymorphic copy, is `Clone` of a
//! `Box<FPLit>`, and the destructor's `mpfr_clear` is the drop of `d_mpfr`.

use std::ops::Deref;

use crate::Assert;
use crate::util::bitvector::BitVector;
use crate::util::floatingpoint_literal::{FloatingPointLiteral, SpecialConstKind};
use crate::util::floatingpoint_size::FloatingPointSize;
use crate::util::integer::Integer;

use self::mpfr::{
    MPFR_RNDN, mpfr_equal_p, mpfr_exp_t, mpfr_get_emax_max, mpfr_get_emin_min, mpfr_get_exp,
    mpfr_get_str, mpfr_inf_p, mpfr_init2, mpfr_nan_p, mpfr_prec_t, mpfr_regular_p, mpfr_set,
    mpfr_set_emax, mpfr_set_emin, mpfr_set_exp, mpfr_set_inf, mpfr_set_nan, mpfr_set_str,
    mpfr_set_zero, mpfr_signbit, mpfr_t, mpfr_zero_p,
};

/* -------------------------------------------------------------------------- */

/// Maximum IEEE exponent value (= bias).
fn ieeeExpMax(expSize: u32) -> i64 {
    // mp_bits_per_limb == 64
    Assert!(expSize < 64);
    let one: u64 = 1;
    (one.wrapping_shl((expSize as u64).wrapping_sub(one) as u32)).wrapping_sub(one) as i64
}

/// Minimum IEEE exponent value.
fn ieeeExpMin(expSize: u32) -> i64 {
    1i64.wrapping_sub(ieeeExpMax(expSize))
}

/// Maximum MPFR exponent value.
fn mpfrExpMax(expSize: u32) -> i64 {
    ieeeExpMax(expSize).wrapping_add(1)
}

/// Minimum MPFR exponent value.
fn mpfrExpMin(expSize: u32, sigSize: u32) -> i64 {
    ieeeExpMin(expSize)
        .wrapping_sub(sigSize as i64)
        .wrapping_add(2)
}

/// IEEE exponent bias.
fn expBias(expSize: u32) -> i64 {
    ieeeExpMax(expSize)
}

/// Convert IEEE exponent to MPFR exponent.
fn ieee2mpfrExp(expSize: u32, ieeeExp: u64) -> mpfr_exp_t {
    ieeeExp
        .wrapping_sub(expBias(expSize) as u64)
        .wrapping_add(1) as mpfr_exp_t
}

/// Convert MPFR exponent to IEEE exponent.
fn mpfr2ieeeExp(expSize: u32, mpfrExp: mpfr_exp_t) -> i64 {
    mpfrExp.wrapping_add(expBias(expSize)).wrapping_sub(1)
}

/// Set MPFR emin/emax for the given FP format.
fn setMpfrEminmax(expSize: u32, sigSize: u32) {
    let emin = mpfrExpMin(expSize, sigSize);
    let emax = mpfrExpMax(expSize);
    let mut status: i32;
    status = mpfr_set_emax(emax);
    Assert!(status == 0);
    status = mpfr_set_emin(emin);
    Assert!(status == 0);
    Assert!(emin <= emax);
}

/// Reset MPFR emin/emax to maximum range.
fn resetMpfrFormat() {
    mpfr_set_emax(mpfr_get_emax_max());
    mpfr_set_emin(mpfr_get_emin_min());
}

/// Subnormal threshold (exponents at or below this are subnormal).
fn subThreshold(expSize: u32) -> i64 {
    expBias(expSize).wrapping_sub(1).wrapping_neg()
}

/* -------------------------------------------------------------------------- */

/// `class FloatingPointLiteralMPFR : public FloatingPointLiteral`
#[derive(Debug)]
pub struct FloatingPointLiteralMPFR {
    base: FloatingPointLiteral,
    /// The underlying MPFR representation.
    d_mpfr: mpfr_t,
}

impl Deref for FloatingPointLiteralMPFR {
    type Target = FloatingPointLiteral;

    fn deref(&self) -> &FloatingPointLiteral {
        &self.base
    }
}

impl FloatingPointLiteralMPFR {
    /// Create a FP literal from its IEEE bit-vector representation.
    pub fn new(exp_size: u32, sig_size: u32, bv: &BitVector) -> Self {
        let mut this = FloatingPointLiteralMPFR {
            base: FloatingPointLiteral::new(exp_size, sig_size),
            d_mpfr: mpfr_t::default(),
        };
        this.initMpfr();

        Assert!(exp_size.wrapping_add(sig_size) == bv.getSize());

        // Extract sign, exponent, significand from IEEE BV
        let bw = bv.getSize();
        let bvsign = bv.extract(bw.wrapping_sub(1), bw.wrapping_sub(1));
        let bvexp = bv.extract(
            bw.wrapping_sub(2),
            bw.wrapping_sub(1).wrapping_sub(exp_size),
        );
        let bvsig = bv.extract(sig_size.wrapping_sub(2), 0);

        let sign: i32 = if bvsign == BitVector::mkOne(1) { -1 } else { 1 };

        if bvexp == BitVector::mkOnes(exp_size) {
            // Exponent all ones: infinity or NaN
            if bvsig == BitVector::mkZero(sig_size.wrapping_sub(1)) {
                mpfr_set_inf(&mut this.d_mpfr, sign);
            } else {
                mpfr_set_nan(&mut this.d_mpfr);
            }
        } else if bvexp == BitVector::mkZero(exp_size) {
            if bvsig == BitVector::mkZero(sig_size.wrapping_sub(1)) {
                // Zero
                mpfr_set_zero(&mut this.d_mpfr, sign);
            } else {
                // Subnormal: 0.significand * 2^(1-bias)
                let signStr = if sign < 0 { "-" } else { "" };
                let s = format!("{}0.{}", signStr, bvsig.toString(None));
                mpfr_set_str(&mut this.d_mpfr, &s, 2, MPFR_RNDN);
                let exp: mpfr_exp_t = mpfr_get_exp(&this.d_mpfr);
                mpfr_set_exp(
                    &mut this.d_mpfr,
                    exp.wrapping_add(ieee2mpfrExp(exp_size, 0)),
                );
            }
        } else {
            // Normal: 1.significand * 2^(exp-bias)
            let signStr = if sign < 0 { "-" } else { "" };
            let s = format!("{}1.{}", signStr, bvsig.toString(None));
            mpfr_set_str(&mut this.d_mpfr, &s, 2, MPFR_RNDN);
            mpfr_set_exp(
                &mut this.d_mpfr,
                ieee2mpfrExp(exp_size, bvexp.toInteger().toUnsignedInt() as u64),
            );
        }
        this
    }

    /// `FloatingPointLiteralMPFR(const FloatingPointSize& size, const
    /// BitVector& bv)`
    pub fn new_size(size: &FloatingPointSize, bv: &BitVector) -> Self {
        FloatingPointLiteralMPFR::new(size.exponentWidth(), size.significandWidth(), bv)
    }

    /// Create a FP literal that represents a special constant.
    ///
    /// `FloatingPointLiteralMPFR(const FloatingPointSize& size,
    /// SpecialConstKind kind)` and `FloatingPointLiteralMPFR(const
    /// FloatingPointSize& size, SpecialConstKind kind, bool sign)`: `sign` is
    /// given for the second.
    pub fn new_kind(size: &FloatingPointSize, kind: SpecialConstKind, sign: Option<bool>) -> Self {
        let mut this = FloatingPointLiteralMPFR {
            base: FloatingPointLiteral::new_size(size),
            d_mpfr: mpfr_t::default(),
        };
        match sign {
            None => {
                Assert!(kind == SpecialConstKind::FPNAN);
                this.initMpfr();
                mpfr_set_nan(&mut this.d_mpfr);
            }
            Some(sign) => {
                Assert!(kind == SpecialConstKind::FPINF || kind == SpecialConstKind::FPZERO);
                this.initMpfr();
                if kind == SpecialConstKind::FPINF {
                    mpfr_set_inf(&mut this.d_mpfr, if sign { -1 } else { 1 });
                } else {
                    mpfr_set_zero(&mut this.d_mpfr, if sign { -1 } else { 1 });
                }
            }
        }
        this
    }

    /* ---------------------------------------------------------------------- */
    /* FloatingPointLiteral interface                                         */
    /* ---------------------------------------------------------------------- */

    /// @return The packed (IEEE-754) representation of this literal.
    pub fn pack(&self) -> BitVector {
        let expSize = self.d_fp_size.exponentWidth();
        let sigSize = self.d_fp_size.significandWidth();

        if self.isNaN() {
            // Canonical NaN: sign=0, exp=all-1s, sig=10...0 (matches symfpu)
            let bvsign = BitVector::mkZero(1);
            let bvexp = BitVector::mkOnes(expSize);
            let bvsig = BitVector::mkMinSigned(sigSize.wrapping_sub(1));
            return bvsign.concat(&bvexp).concat(&bvsig);
        }

        let neg = self.isNegative();
        let bvsign = if neg {
            BitVector::mkOne(1)
        } else {
            BitVector::mkZero(1)
        };

        if self.isZero() {
            return bvsign
                .concat(&BitVector::mkZero(expSize))
                .concat(&BitVector::mkZero(sigSize.wrapping_sub(1)));
        }

        if self.isInfinite() {
            return bvsign
                .concat(&BitVector::mkOnes(expSize))
                .concat(&BitVector::mkZero(sigSize.wrapping_sub(1)));
        }

        self.setMpfrFormat();

        let mut exp: mpfr_exp_t = 0;
        let str = mpfr_get_str(&mut exp, 2, sigSize as usize, &self.d_mpfr, MPFR_RNDN);
        Assert!(str.len() > 1 && (!str.starts_with('-') || str.len() > 2));

        let mut bvexp = BitVector::mkZero(expSize);
        // `BitVector bvsig(sigSize - 1);`, which both branches below assign.
        let mut bvsig: BitVector;

        if self.isNormal() {
            // Normal: skip sign char and leading '1', take rest as significand
            let sigStr = if str.starts_with('-') {
                &str[2..]
            } else {
                &str[1..]
            };
            let ieeeExp = mpfr2ieeeExp(expSize, exp);
            bvexp = BitVector::new(expSize, Integer::new(ieeeExp));
            bvsig = BitVector::new_str(sigStr, None);
            // Ensure proper width (the string may be exactly sigSize-1 chars)
            if bvsig.getSize() < sigSize.wrapping_sub(1) {
                bvsig = bvsig.zeroExtend(sigSize.wrapping_sub(1).wrapping_sub(bvsig.getSize()));
            } else if bvsig.getSize() > sigSize.wrapping_sub(1) {
                bvsig = bvsig.extract(sigSize.wrapping_sub(2), 0);
            }
        } else {
            // Subnormal: the string includes leading digit
            let mut sigStr = str.strip_prefix('-').unwrap_or(&str).to_string();
            // Resize to sigSize-1 chars (pad with zeros on right if needed)
            let n = sigSize.wrapping_sub(1) as usize;
            if sigStr.len() > n {
                sigStr.truncate(n);
            } else {
                sigStr.extend(std::iter::repeat_n('0', n - sigStr.len()));
            }
            let shiftAmt: i64 = mpfr2ieeeExp(expSize, exp).wrapping_neg();
            Assert!(shiftAmt >= 0);
            bvsig = BitVector::new_str(&sigStr, None);
            if bvsig.getSize() < sigSize.wrapping_sub(1) {
                bvsig = bvsig.zeroExtend(sigSize.wrapping_sub(1).wrapping_sub(bvsig.getSize()));
            }
            // Right-shift to account for subnormal exponent offset
            if shiftAmt > 0 {
                bvsig = bvsig.logicalRightShift(&BitVector::new(bvsig.getSize(), shiftAmt as u32));
            }
        }

        Assert!(bvexp.getSize() == expSize);
        Assert!(bvsig.getSize() == sigSize.wrapping_sub(1));

        bvsign.concat(&bvexp).concat(&bvsig)
    }

    /* ---------------------------------------------------------------------- */

    /// Return true if this represents a normal value.
    pub fn isNormal(&self) -> bool {
        mpfr_regular_p(&self.d_mpfr) != 0
            && mpfr_get_exp(&self.d_mpfr) > subThreshold(self.d_fp_size.exponentWidth())
    }

    /// Return true if this represents a zero value.
    pub fn isZero(&self) -> bool {
        mpfr_zero_p(&self.d_mpfr) != 0
    }

    /// Return true if this represents an infinite value.
    pub fn isInfinite(&self) -> bool {
        mpfr_inf_p(&self.d_mpfr) != 0
    }

    /// Return true if this represents a NaN value.
    pub fn isNaN(&self) -> bool {
        mpfr_nan_p(&self.d_mpfr) != 0
    }

    /// Return true if this represents a negative value.
    pub fn isNegative(&self) -> bool {
        !self.isNaN() && mpfr_signbit(&self.d_mpfr) != 0
    }

    /* ---------------------------------------------------------------------- */

    /// Initialize the MPFR variable for the given format.
    /// Called by constructors.
    fn initMpfr(&mut self) {
        resetMpfrFormat();
        // MPFR precision = significandWidth (includes hidden bit).
        let prec = self.d_fp_size.significandWidth() as mpfr_prec_t;
        mpfr_init2(&mut self.d_mpfr, prec);
        self.setMpfrFormat();
    }

    /// Set MPFR emin/emax globals for this literal's format.
    fn setMpfrFormat(&self) {
        setMpfrEminmax(
            self.d_fp_size.exponentWidth(),
            self.d_fp_size.significandWidth(),
        );
    }
}

impl Clone for FloatingPointLiteralMPFR {
    /// Copy constructor.
    fn clone(&self) -> Self {
        let mut this = FloatingPointLiteralMPFR {
            base: FloatingPointLiteral::new_size(&self.d_fp_size),
            d_mpfr: mpfr_t::default(),
        };
        this.initMpfr();
        mpfr_set(&mut this.d_mpfr, &self.d_mpfr, MPFR_RNDN);
        this
    }
}

impl PartialEq for FloatingPointLiteralMPFR {
    /// Equality (NOT: fp.eq but =) over floating-point values.
    ///
    /// `bool operator==(const FloatingPointLiteral& fp) const`
    fn eq(&self, fp: &FloatingPointLiteralMPFR) -> bool {
        let other = fp;
        if !(self.d_fp_size == other.d_fp_size) {
            return false;
        }

        let nan1 = self.isNaN();
        let nan2 = other.isNaN();
        if nan1 || nan2 {
            // Syntactic equality: NaN == NaN is true
            return nan1 == nan2;
        }

        let zero1 = self.isZero();
        let zero2 = other.isZero();
        if zero1 || zero2 {
            // Distinguish +0 from -0
            return zero1 == zero2 && self.isNegative() == other.isNegative();
        }

        mpfr_equal_p(&self.d_mpfr, &other.d_mpfr) != 0
    }
}

/* -------------------------------------------------------------------------- */

/// eikon only: the functions of MPFR 4.2.2 that this file calls, on a
/// `mpfr_t` whose fields are MPFR's. A regular number's significand
/// `_mpfr_d` is an [`Integer`] of exactly `_mpfr_prec` bits, the most
/// significant set, where MPFR stores the same bits left-aligned in limbs;
/// its value is `_mpfr_d / 2^_mpfr_prec * 2^_mpfr_exp`. The exceptional
/// values are told by `_mpfr_exp`, as in MPFR. MPFR's flags (inexact,
/// underflow, ...) are not kept, since nothing here reads them.
///
/// Only what cvc5's code passes is reproduced: base 2, round to nearest, and
/// values that `mpfr_set_str`, `mpfr_get_str` and `mpfr_set` represent
/// exactly in the precision at hand. Anything else stops with
/// `Unimplemented`.
pub mod mpfr {
    use std::cell::Cell;

    use crate::util::integer::Integer;
    use crate::{AlwaysAssert, Unimplemented};

    /// `mpfr_prec_t` (`long`)
    pub type mpfr_prec_t = i64;
    /// `mpfr_exp_t` (`long`)
    pub type mpfr_exp_t = i64;

    /// `mpfr_rnd_t`: the rounding modes used here.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub enum mpfr_rnd_t {
        /// round to nearest, with ties to even
        MPFR_RNDN,
        /// round toward zero
        MPFR_RNDZ,
    }
    pub use self::mpfr_rnd_t::{MPFR_RNDN, MPFR_RNDZ};

    // mpfr.h
    const MPFR_PREC_MIN: mpfr_prec_t = 1;
    const MPFR_PREC_MAX: mpfr_prec_t = i64::MAX - 256;
    const MPFR_EMAX_DEFAULT: mpfr_exp_t = (1 << 30) - 1;
    const MPFR_EMIN_DEFAULT: mpfr_exp_t = -MPFR_EMAX_DEFAULT;
    const __MPFR_EXP_MAX: mpfr_exp_t = i64::MAX;
    const __MPFR_EXP_NAN: mpfr_exp_t = 1 - __MPFR_EXP_MAX;
    const __MPFR_EXP_ZERO: mpfr_exp_t = 0 - __MPFR_EXP_MAX;
    const __MPFR_EXP_INF: mpfr_exp_t = 2 - __MPFR_EXP_MAX;

    // mpfr-impl.h
    const MPFR_EXP_INVALID: mpfr_exp_t = 1 << 62;
    const MPFR_EMIN_MIN: mpfr_exp_t = 1 - MPFR_EXP_INVALID;
    const MPFR_EMIN_MAX: mpfr_exp_t = MPFR_EXP_INVALID - 1;
    const MPFR_EMAX_MIN: mpfr_exp_t = 1 - MPFR_EXP_INVALID;
    const MPFR_EMAX_MAX: mpfr_exp_t = MPFR_EXP_INVALID - 1;
    const MPFR_SIGN_POS: i32 = 1;
    const MPFR_SIGN_NEG: i32 = -1;

    thread_local! {
        /// `__gmpfr_emin` (exceptions.c); the reference build's MPFR is
        /// thread-safe, so it is per thread.
        static __gmpfr_emin: Cell<mpfr_exp_t> = const { Cell::new(MPFR_EMIN_DEFAULT) };
        /// `__gmpfr_emax` (exceptions.c)
        static __gmpfr_emax: Cell<mpfr_exp_t> = const { Cell::new(MPFR_EMAX_DEFAULT) };
    }

    /// `mpfr_t` (`__mpfr_struct`)
    #[derive(Debug)]
    pub struct mpfr_t {
        _mpfr_prec: mpfr_prec_t,
        _mpfr_sign: i32,
        _mpfr_exp: mpfr_exp_t,
        _mpfr_d: Integer,
    }

    impl Default for mpfr_t {
        /// The declaration `mpfr_t x;`: storage that `mpfr_init2` initializes.
        fn default() -> Self {
            mpfr_t {
                _mpfr_prec: 0,
                _mpfr_sign: MPFR_SIGN_POS,
                _mpfr_exp: MPFR_EXP_INVALID,
                _mpfr_d: Integer::new(0),
            }
        }
    }

    /// `MPFR_IS_SINGULAR(x)`
    fn MPFR_IS_SINGULAR(x: &mpfr_t) -> bool {
        x._mpfr_exp <= __MPFR_EXP_INF
    }

    /// `MPFR_IS_PURE_FP(x)`
    fn MPFR_IS_PURE_FP(x: &mpfr_t) -> bool {
        !MPFR_IS_SINGULAR(x)
    }

    /// `MPFR_IS_LIKE_RNDZ(rnd, neg)`, for the rounding modes used here.
    fn MPFR_IS_LIKE_RNDZ(rnd: mpfr_rnd_t, _neg: bool) -> bool {
        rnd == MPFR_RNDZ
    }

    /// `2^n`
    fn pow2(n: mpfr_prec_t) -> Integer {
        Integer::new(1).multiplyByPow2(n as u32)
    }

    /* exceptions.c */

    /// `mpfr_get_emin_min`
    pub fn mpfr_get_emin_min() -> mpfr_exp_t {
        MPFR_EMIN_MIN
    }

    /// `mpfr_set_emin`
    pub fn mpfr_set_emin(exponent: mpfr_exp_t) -> i32 {
        if (MPFR_EMIN_MIN..=MPFR_EMIN_MAX).contains(&exponent) {
            __gmpfr_emin.set(exponent);
            0
        } else {
            1
        }
    }

    /// `mpfr_get_emax_max`
    pub fn mpfr_get_emax_max() -> mpfr_exp_t {
        MPFR_EMAX_MAX
    }

    /// `mpfr_set_emax`
    pub fn mpfr_set_emax(exponent: mpfr_exp_t) -> i32 {
        if (MPFR_EMAX_MIN..=MPFR_EMAX_MAX).contains(&exponent) {
            __gmpfr_emax.set(exponent);
            0
        } else {
            1
        }
    }

    /// `mpfr_check_range`
    fn mpfr_check_range(x: &mut mpfr_t, t: i32, mut rnd_mode: mpfr_rnd_t) -> i32 {
        if !MPFR_IS_SINGULAR(x) {
            // x is a non-zero FP
            let exp = x._mpfr_exp;
            let emin = __gmpfr_emin.get();
            if exp < emin {
                // The following test is necessary because in the rounding to
                // the nearest mode, mpfr_underflow always rounds away from 0.
                // In this rounding mode, we need to round to 0 if:
                //   _ |x| < 2^(emin-2), or
                //   _ |x| = 2^(emin-2) and the absolute value of the exact
                //     result is <= 2^(emin-2).
                if rnd_mode == MPFR_RNDN
                    && (exp + 1 < emin
                        || (mpfr_powerof2_raw(x)
                            && (if x._mpfr_sign < 0 { t <= 0 } else { t >= 0 })))
                {
                    rnd_mode = MPFR_RNDZ;
                }
                let sign = x._mpfr_sign;
                return mpfr_underflow(x, rnd_mode, sign);
            }
            if exp > __gmpfr_emax.get() {
                let sign = x._mpfr_sign;
                return mpfr_overflow(x, rnd_mode, sign);
            }
        }
        // propagate inexact ternary value, unlike most functions
        t
    }

    /// `mpfr_underflow`
    fn mpfr_underflow(x: &mut mpfr_t, rnd_mode: mpfr_rnd_t, sign: i32) -> i32 {
        let inex = if MPFR_IS_LIKE_RNDZ(rnd_mode, sign < 0) {
            x._mpfr_exp = __MPFR_EXP_ZERO;
            -1
        } else {
            mpfr_setmin(x, __gmpfr_emin.get());
            1
        };
        x._mpfr_sign = sign;
        if sign > 0 { inex } else { -inex }
    }

    /// `mpfr_overflow`
    fn mpfr_overflow(x: &mut mpfr_t, rnd_mode: mpfr_rnd_t, sign: i32) -> i32 {
        let inex = if MPFR_IS_LIKE_RNDZ(rnd_mode, sign < 0) {
            mpfr_setmax(x, __gmpfr_emax.get());
            -1
        } else {
            x._mpfr_exp = __MPFR_EXP_INF;
            1
        };
        x._mpfr_sign = sign;
        if sign > 0 { inex } else { -inex }
    }

    /* setmin.c, setmax.c, powerof2.c */

    /// `mpfr_setmin`: the least positive number of exponent `e`.
    fn mpfr_setmin(x: &mut mpfr_t, e: mpfr_exp_t) {
        x._mpfr_exp = e;
        x._mpfr_d = pow2(x._mpfr_prec - 1);
    }

    /// `mpfr_setmax`: the greatest number of exponent `e`.
    fn mpfr_setmax(x: &mut mpfr_t, e: mpfr_exp_t) {
        x._mpfr_exp = e;
        x._mpfr_d = &pow2(x._mpfr_prec) - &Integer::new(1);
    }

    /// `mpfr_powerof2_raw`
    fn mpfr_powerof2_raw(x: &mpfr_t) -> bool {
        x._mpfr_d == pow2(x._mpfr_prec - 1)
    }

    /* init2.c, set_nan.c, set_inf.c, set_zero.c, set.c */

    /// `mpfr_init2`
    pub fn mpfr_init2(x: &mut mpfr_t, p: mpfr_prec_t) {
        AlwaysAssert!((MPFR_PREC_MIN..=MPFR_PREC_MAX).contains(&p));
        x._mpfr_prec = p;
        x._mpfr_exp = MPFR_EXP_INVALID;
        x._mpfr_sign = MPFR_SIGN_POS;
        x._mpfr_d = Integer::new(0);
        x._mpfr_exp = __MPFR_EXP_NAN;
    }

    /// `mpfr_set_nan`
    pub fn mpfr_set_nan(x: &mut mpfr_t) {
        x._mpfr_exp = __MPFR_EXP_NAN;
    }

    /// `mpfr_set_inf`
    pub fn mpfr_set_inf(x: &mut mpfr_t, sign: i32) {
        x._mpfr_exp = __MPFR_EXP_INF;
        x._mpfr_sign = if sign >= 0 {
            MPFR_SIGN_POS
        } else {
            MPFR_SIGN_NEG
        };
    }

    /// `mpfr_set_zero`, which sets +0 with `mpfr_set_ui (x, 0, MPFR_RNDN)`.
    pub fn mpfr_set_zero(x: &mut mpfr_t, sign: i32) {
        x._mpfr_exp = __MPFR_EXP_ZERO;
        x._mpfr_sign = MPFR_SIGN_POS;
        if sign < 0 {
            x._mpfr_sign = MPFR_SIGN_NEG;
        }
    }

    /// `mpfr_set` (`mpfr_set4 (a, b, rnd, MPFR_SIGN (b))`), between numbers
    /// of the same precision.
    pub fn mpfr_set(a: &mut mpfr_t, b: &mpfr_t, _rnd_mode: mpfr_rnd_t) -> i32 {
        // Sign is ALWAYS copied
        a._mpfr_sign = b._mpfr_sign;
        // Exponent is also always copied since if the number is singular,
        // the exponent field determined the number.
        a._mpfr_exp = b._mpfr_exp;
        if MPFR_IS_SINGULAR(b) {
            return 0;
        }
        if b._mpfr_prec != a._mpfr_prec {
            Unimplemented!(
                "mpfr_set between precisions {} and {}",
                b._mpfr_prec,
                a._mpfr_prec
            );
        }
        // Same precision and b is not singular: just copy the mantissa. The
        // result is exact.
        a._mpfr_d = b._mpfr_d.clone();
        0
    }

    /* set_str.c, strtofr.c */

    /// `mpfr_set_str`, in base 2, of an optionally signed string of binary
    /// digits with at most one point: the strings cvc5 passes.
    pub fn mpfr_set_str(x: &mut mpfr_t, str: &str, base: i32, rnd: mpfr_rnd_t) -> i32 {
        if str.is_empty() {
            return -1;
        }
        let end = mpfr_strtofr(x, str, base, rnd);
        if end == str.len() { 0 } else { -1 }
    }

    /// `mpfr_strtofr`: sets `x`, and returns the index of the first
    /// character not read.
    fn mpfr_strtofr(x: &mut mpfr_t, string: &str, base: i32, rnd: mpfr_rnd_t) -> usize {
        if base != 2 {
            Unimplemented!("mpfr_strtofr in base {}", base);
        }
        // If an error occurred, it must return 0.
        x._mpfr_exp = __MPFR_EXP_ZERO;
        x._mpfr_sign = MPFR_SIGN_POS;

        // parse_string
        let s = string.as_bytes();
        let mut i = 0;
        // Optional leading whitespace
        while i < s.len() && matches!(s[i], b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r') {
            i += 1;
        }
        // An optional sign `+' or `-'
        let negative = i < s.len() && s[i] == b'-';
        if i < s.len() && (s[i] == b'-' || s[i] == b'+') {
            i += 1;
        }
        // Read mantissa digits
        let mut mant: Vec<u8> = Vec::new();
        let mut point = false;
        let mut exp_base: mpfr_exp_t = 0;
        while i < s.len() {
            let c = s[i];
            if c == b'.' {
                if point {
                    // Second '.': stop parsing
                    break;
                }
                point = true;
                i += 1;
                continue;
            }
            if c != b'0' && c != b'1' {
                break;
            }
            mant.push(c);
            if !point {
                exp_base += 1;
            }
            i += 1;
        }
        if mant.is_empty() && i == s.len() {
            // Invalid entry: x is set to 0, and nothing is read.
            return 0;
        }
        // NaN, infinities, the prefix 0b, exponents and trailing characters
        // are not reproduced.
        if i != s.len() {
            Unimplemented!("mpfr_strtofr of {:?}", string);
        }
        // Remove 0's at the beginning and end of mantissa
        let first = mant.iter().position(|&c| c != b'0');
        let Some(first) = first else {
            // x = 0
            x._mpfr_exp = __MPFR_EXP_ZERO;
            x._mpfr_sign = if negative {
                MPFR_SIGN_NEG
            } else {
                MPFR_SIGN_POS
            };
            return i;
        };
        exp_base -= first as mpfr_exp_t;
        let last = mant.iter().rposition(|&c| c != b'0').unwrap();
        let digits = std::str::from_utf8(&mant[first..=last]).unwrap();

        // parsed_string_to_mpfr: the value is 0.digits * 2^exp_base, which
        // is representable exactly when it has at most prec digits.
        let n = digits.len() as mpfr_prec_t;
        if n > x._mpfr_prec {
            Unimplemented!("mpfr_strtofr rounding {} digits to {}", n, x._mpfr_prec);
        }
        x._mpfr_d = Integer::new_str(digits, Some(2)).multiplyByPow2((x._mpfr_prec - n) as u32);
        x._mpfr_sign = if negative {
            MPFR_SIGN_NEG
        } else {
            MPFR_SIGN_POS
        };
        x._mpfr_exp = exp_base;
        mpfr_check_range(x, 0, rnd);
        i
    }

    /* get_str.c */

    /// `mpfr_get_str (NULL, e, b, m, x, rnd)`, in base 2 with `m` at least
    /// the precision of `x`, where it is exact.
    pub fn mpfr_get_str(
        e: &mut mpfr_exp_t,
        b: i32,
        m: usize,
        x: &mpfr_t,
        _rnd: mpfr_rnd_t,
    ) -> String {
        if b != 2 {
            Unimplemented!("mpfr_get_str in base {}", b);
        }
        if mpfr_nan_p(x) != 0 {
            return "@NaN@".to_string();
        }
        let neg = x._mpfr_sign < 0;
        if mpfr_inf_p(x) != 0 {
            return if neg { "-@Inf@" } else { "@Inf@" }.to_string();
        }
        if m == 0 {
            Unimplemented!("mpfr_get_str of the default number of digits");
        }
        let mut s = String::new();
        if neg {
            s.push('-');
        }
        if mpfr_zero_p(x) != 0 {
            s.extend(std::iter::repeat_n('0', m));
            // a bit like frexp() in ISO C99
            *e = 0;
            return s;
        }
        if (m as mpfr_prec_t) < x._mpfr_prec {
            Unimplemented!(
                "mpfr_get_str rounding precision {} to {} digits",
                x._mpfr_prec,
                m
            );
        }
        // The significand, followed by zeros to m digits; the exponent of s
        // is that of x.
        s.push_str(&x._mpfr_d.toString(Some(2)));
        s.extend(std::iter::repeat_n('0', m - x._mpfr_prec as usize));
        *e = x._mpfr_exp;
        s
    }

    /* set_exp.c, and the macros of mpfr.h */

    /// `mpfr_get_exp`, the macro of mpfr.h, which reads the exponent field
    /// of any number.
    pub fn mpfr_get_exp(x: &mpfr_t) -> mpfr_exp_t {
        x._mpfr_exp
    }

    /// `mpfr_set_exp`
    pub fn mpfr_set_exp(x: &mut mpfr_t, exponent: mpfr_exp_t) -> i32 {
        if MPFR_IS_PURE_FP(x) && exponent >= __gmpfr_emin.get() && exponent <= __gmpfr_emax.get() {
            x._mpfr_exp = exponent;
            0
        } else {
            1
        }
    }

    /// `mpfr_nan_p`
    pub fn mpfr_nan_p(x: &mpfr_t) -> i32 {
        (x._mpfr_exp == __MPFR_EXP_NAN) as i32
    }

    /// `mpfr_inf_p`
    pub fn mpfr_inf_p(x: &mpfr_t) -> i32 {
        (x._mpfr_exp == __MPFR_EXP_INF) as i32
    }

    /// `mpfr_zero_p`
    pub fn mpfr_zero_p(x: &mpfr_t) -> i32 {
        (x._mpfr_exp == __MPFR_EXP_ZERO) as i32
    }

    /// `mpfr_regular_p`
    pub fn mpfr_regular_p(x: &mpfr_t) -> i32 {
        (x._mpfr_exp > __MPFR_EXP_INF) as i32
    }

    /// `mpfr_signbit`
    pub fn mpfr_signbit(x: &mpfr_t) -> i32 {
        (x._mpfr_sign < 0) as i32
    }

    /* comparisons.c, cmp.c */

    /// `mpfr_equal_p`
    pub fn mpfr_equal_p(x: &mpfr_t, y: &mpfr_t) -> i32 {
        if mpfr_nan_p(x) != 0 || mpfr_nan_p(y) != 0 {
            0
        } else {
            (mpfr_cmp(x, y) == 0) as i32
        }
    }

    /// `mpfr_cmp (b, c)`, which is `mpfr_cmp3 (b, c, 1)`; neither is NaN.
    fn mpfr_cmp(b: &mpfr_t, c: &mpfr_t) -> i32 {
        let s = c._mpfr_sign;
        if MPFR_IS_SINGULAR(b) || MPFR_IS_SINGULAR(c) {
            if mpfr_inf_p(b) != 0 {
                return if mpfr_inf_p(c) != 0 && s == b._mpfr_sign {
                    0
                } else {
                    b._mpfr_sign
                };
            } else if mpfr_inf_p(c) != 0 {
                return -s;
            } else if mpfr_zero_p(b) != 0 {
                return if mpfr_zero_p(c) != 0 { 0 } else { -s };
            } else {
                // necessarily c=0
                return b._mpfr_sign;
            }
        }
        // b and c are real numbers
        if s != b._mpfr_sign {
            return b._mpfr_sign;
        }
        // now signs are equal
        if b._mpfr_exp > c._mpfr_exp {
            return s;
        }
        if b._mpfr_exp < c._mpfr_exp {
            return -s;
        }
        // both signs and exponents are equal: compare the significands,
        // aligned at their most significant bits
        let bp = b._mpfr_d.multiplyByPow2(c._mpfr_prec as u32);
        let cp = c._mpfr_d.multiplyByPow2(b._mpfr_prec as u32);
        if bp > cp {
            s
        } else if bp < cp {
            -s
        } else {
            0
        }
    }
}
