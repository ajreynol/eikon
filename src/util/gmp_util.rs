//! Port of src/util/gmp_util.h.
//!
//! eikon has no GMP: malachite stands in for it (docs/porting.md, "Where Rust
//! forces a difference"). What cvc5 takes from GMP's behaviour, rather than
//! from its own code, is reproduced here: the hash of an integer, the
//! syntax `mpz_set_str` accepts, and the value of `mpq_cmp`. (Not the
//! primality test of `mpz_probab_prime_p`: only finite fields, which safe
//! mode excludes, call `Integer::isProbablePrime`.)

use malachite_base::num::conversion::traits::FromStringBase;
use malachite_nz::integer::Integer as Mpz;
use malachite_nz::natural::Natural;

/// Hashes the gmp integer primitive in a word by word fashion.
///
/// GMP's limbs are the 64-bit words of the absolute value, least significant
/// first, which are malachite's limbs too.
pub fn gmpz_hash(toHash: &Mpz) -> usize {
    let mut hash: usize = 0;
    for limb in toHash.unsigned_abs_ref().to_limbs_asc() {
        hash = hash.wrapping_mul(2);
        hash ^= limb as usize;
    }
    hash
}

/// The value of a digit, as GMP's `digit_value` table gives it for `base`:
/// letters of either case are 10 to 35 up to base 36; above it, upper case is
/// 10 to 35 and lower case 36 to 61.
fn digit_value(c: u8, base: u32) -> u32 {
    match c {
        b'0'..=b'9' => (c - b'0') as u32,
        b'A'..=b'Z' => (c - b'A') as u32 + 10,
        b'a'..=b'z' if base <= 36 => (c - b'a') as u32 + 10,
        b'a'..=b'z' => (c - b'a') as u32 + 36,
        _ => u32::MAX,
    }
}

/// C's `isspace` in the "C" locale.
fn isspace(c: u8) -> bool {
    matches!(c, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r')
}

/// `mpz_set_str(x, str, base)`: the value of `s` read as GMP reads it, or
/// `None` where GMP returns -1. GMP skips white space anywhere, reads a sign
/// and, in base 0, a base prefix; `base` is 0 or in 2..=62.
pub fn mpz_set_str(s: &str, base: u32) -> Option<Mpz> {
    let s = s.as_bytes();
    let mut i = 0;
    let next = |i: &mut usize| -> u8 {
        let c = s.get(*i).copied().unwrap_or(0);
        *i += 1;
        c
    };
    // Skip whitespace.
    let mut c = next(&mut i);
    while isspace(c) {
        c = next(&mut i);
    }
    let mut negative = false;
    if c == b'-' {
        negative = true;
        c = next(&mut i);
    }
    if digit_value(c, base) >= (if base == 0 { 10 } else { base }) {
        // error if no valid digits
        return None;
    }
    let mut base = base;
    // If BASE is 0, try to find out the base by looking at the initial
    // characters.
    if base == 0 {
        base = 10;
        if c == b'0' {
            base = 8;
            c = next(&mut i);
            if c == b'x' || c == b'X' {
                base = 16;
                c = next(&mut i);
            } else if c == b'b' || c == b'B' {
                base = 2;
                c = next(&mut i);
            }
        }
    }
    // Skip leading zeros and white space.
    while c == b'0' || isspace(c) {
        c = next(&mut i);
    }
    // Make sure the string does not become empty.
    if c == 0 {
        return Some(Mpz::from(0));
    }
    let mut digits = String::new();
    loop {
        if c == 0 {
            break;
        }
        if !isspace(c) {
            let d = digit_value(c, base);
            if d >= base {
                return None;
            }
            digits.push(char::from_digit(d, 36).unwrap_or('0'));
            if base > 36 {
                // malachite reads at most base 36; such digits are handled below.
                digits.pop();
                digits.push_str(&format!("{d},"));
            }
        }
        c = next(&mut i);
    }
    let magnitude = if base <= 36 {
        Natural::from_string_base(base as u8, &digits)?
    } else {
        let mut n = Natural::from(0u32);
        for d in digits.split(',').filter(|d| !d.is_empty()) {
            n = n * Natural::from(base) + Natural::from(d.parse::<u32>().ok()?);
        }
        n
    };
    Some(Mpz::from_sign_and_abs(!negative, magnitude))
}

/// `SIZ(x)`: the number of limbs of `x`, negated if `x` is negative.
fn siz(x: &Mpz) -> i64 {
    let n = x.unsigned_abs_ref().limb_count() as i64;
    if *x < 0 { -n } else { n }
}

/// `mpq_cmp(op1, op2)` of GMP 6.3.0 (mpq/cmp.c): positive if op1 > op2, zero
/// if equal, negative if op1 < op2. The value is GMP's, not only its sign:
/// where the signs or the sizes decide, it is a signed limb count, and cvc5's
/// `Rational::cmp` and `absCmp` return it.
pub fn mpq_cmp(num1: &Mpz, den1: &Natural, num2: &Mpz, den2: &Natural) -> i64 {
    use malachite_base::num::logic::traits::SignificantBits;
    let sign_of = |o: std::cmp::Ordering| -> i64 {
        match o {
            std::cmp::Ordering::Less => -1,
            std::cmp::Ordering::Equal => 0,
            std::cmp::Ordering::Greater => 1,
        }
    };
    let num1_size = siz(num1);
    let num2_size = siz(num2);
    if num1_size == 0 {
        return -num2_size;
    }
    if num2_size == 0 {
        return num1_size;
    }
    if (num1_size ^ num2_size) < 0 {
        // I.e. are the signs different?
        return num1_size;
    }
    let num1_sign = num1_size;
    let a1 = num1.unsigned_abs_ref();
    let a2 = num2.unsigned_abs_ref();
    let op1_is_int = *den1 == 1u32;
    let op2_is_int = *den2 == 1u32;
    if op1_is_int && op2_is_int {
        // Both ops are integers
        // Cannot use num1_sign - num2_size, may overflow an "int"
        if num1_sign != num2_size {
            return if num1_sign > num2_size { 1 } else { -1 };
        }
        let cmp = sign_of(a1.cmp(a2));
        return if num1_sign > 0 { cmp } else { -cmp };
    }
    let op2_is_int = op2_is_int as i64;
    let tmp1_size = a1.limb_count() as i64 + den2.limb_count() as i64;
    let tmp2_size = a2.limb_count() as i64 + den1.limb_count() as i64;
    // 1. Check to see if we can tell which operand is larger by just looking
    // at the number of limbs.
    if tmp1_size > tmp2_size + 1 {
        // NUM1 x DEN2 is surely larger in magnitude than NUM2 x DEN1.
        return num1_sign;
    }
    if tmp2_size + op2_is_int > tmp1_size + 1 {
        // NUM1 x DEN2 is surely smaller in magnitude than NUM2 x DEN1.
        return -num1_sign;
    }
    // 2. Same, but compare the number of significant bits.
    let bits1 = (a1.significant_bits() + den2.significant_bits()) as i64;
    let bits2 = (a2.significant_bits() + den1.significant_bits()) as i64;
    if bits1 > bits2 + 1 {
        return num1_sign;
    }
    if bits2 + op2_is_int > bits1 + 1 {
        return -num1_sign;
    }
    // 3. Finally, cross multiply and compare. The size of a product is that
    // of its limbs without a leading zero limb.
    let p1 = if op2_is_int == 1 {
        a1.clone()
    } else {
        a1 * den2
    };
    let p2 = a2 * den1;
    let size1 = p1.limb_count() as i64;
    let size2 = p2.limb_count() as i64;
    let cc = if size1 - size2 != 0 {
        size1 - size2
    } else {
        sign_of(p1.cmp(&p2))
    };
    if num1_sign < 0 { -cc } else { cc }
}
