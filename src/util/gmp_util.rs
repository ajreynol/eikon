//! Port of src/util/gmp_util.h.
//!
//! eikon has no GMP: malachite stands in for it (docs/porting.md, "Where Rust
//! forces a difference"). What cvc5 takes from GMP's behaviour, rather than
//! from its own code, is reproduced here: the hash of an integer, the
//! syntax `mpz_set_str` accepts, and the primality test of
//! `mpz_probab_prime_p`.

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

/// `isprime(t)` of GMP 6.3.0 (mpz/pprime_p.c): trial division of an odd
/// `t >= 3`.
fn isprime(t: u64) -> bool {
    let mut d: u64 = 3;
    loop {
        let q = t / d;
        let r = t - q * d;
        if q < d {
            return true;
        }
        d += 2;
        if r == 0 {
            return false;
        }
    }
}

/// `mpz_probab_prime_p(n, reps)` of GMP 6.3.0 (mpz/pprime_p.c and
/// mpz/millerrabin.c): 2 if `n` is prime, 1 if it is probably prime, 0 if it
/// is composite. GMP tests `|n|`: up to 1000000 by trial division; above, by
/// trial division by small primes and then the Baillie-PSW test (a strong
/// probable-prime test to base 2 and a strong Lucas test), answering 2 for a
/// number below 52 * 2^40 that passes and 1 for a larger one.
///
/// For a number of more than 64 bits that passes Baillie-PSW, GMP then runs
/// `reps - 24` more Miller-Rabin tests with bases drawn from its default
/// random generator. Those are not reproduced: they can only turn the answer
/// to 0 for a composite number that passes Baillie-PSW, and no such number is
/// known.
pub fn mpz_probab_prime_p(n: &Mpz, reps: i32) -> i32 {
    use malachite_base::num::arithmetic::traits::Parity;
    use malachite_base::num::logic::traits::SignificantBits;
    let _ = reps;
    // Handle small and negative n: GMP tests the absolute value.
    let n = n.unsigned_abs_ref();
    if *n <= 1000000u32 {
        let n0 = u64::try_from(n).unwrap_or(0);
        let is_prime = if n0 & 1 == 1 && n0 > 1 {
            isprime(n0)
        } else {
            n0 == 2
        };
        return if is_prime { 2 } else { 0 };
    }

    // If n is now even, it is not a prime.
    if n.even() {
        return 0;
    }

    // Check if n has small factors: PP is the product of the odd primes up
    // to 53.
    const PP: u64 = 0xE221F97C30E94E1D;
    let r = u64::try_from(&(n % Natural::from(PP))).unwrap_or(0);
    for p in [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53] {
        if r % p == 0 {
            return 0;
        }
    }

    // Do more dividing. We collect small primes, using umul_ppmm, until we
    // overflow a single limb. We divide our number by the small primes
    // product, and look for factors in the remainder. (As in GMP, the primes
    // still collected when the loop ends are not tried.)
    {
        const PP_FIRST_OMITTED: u64 = 59;
        let ln2 = n.significant_bits();
        let mut primes: Vec<u64> = Vec::new();
        let mut p: u64 = 1;
        let mut q = PP_FIRST_OMITTED;
        while q < ln2 {
            if isprime(q) {
                let prod = u128::from(p) * u128::from(q);
                if prod >> 64 != 0 {
                    let r = u64::try_from(&(n % Natural::from(p))).unwrap_or(0);
                    while let Some(prime) = primes.pop() {
                        if r % prime == 0 {
                            return 0;
                        }
                    }
                    p = q;
                } else {
                    p = prod as u64;
                }
                primes.push(q);
            }
            q += 2;
        }
    }

    // Perform a number of Miller-Rabin tests: mpz_millerrabin. Find q and k,
    // where q is odd and n = 1 + 2**k * q.
    let nm = n >> 1u32;
    let k = nm.trailing_zeros().unwrap_or(0);
    let q = &nm >> k;
    let k = k + 1;
    // BPSW test
    let is_prime = millerrabin(n, &Natural::from(2u32), &q, k) && mpz_stronglucas(n);
    if !is_prime {
        return 0;
    }
    // Consider numbers up to 35*2^46 that pass the SPRP test as primes.
    if *n < 52u64 << 40 {
        return 2;
    }
    1
}

/// `millerrabin(n, x, y, q, k)` of GMP 6.3.0 (mpz/millerrabin.c): the strong
/// probable-prime test to base `x` of `n = 1 + 2^k * q`.
fn millerrabin(n: &Natural, x: &Natural, q: &Natural, k: u64) -> bool {
    use malachite_base::num::arithmetic::traits::{ModPow, ModSquare};
    let mut y = x.mod_pow(q, n);
    let nm1 = n - Natural::from(1u32);
    if y == 1u32 || y == nm1 {
        return true;
    }
    for _ in 1..k {
        y = (&y).mod_square(n);
        if y == nm1 {
            return true;
        }
        // y == 1 means that the previous y was a non-trivial square root
        // of 1 (mod n). y == 0 means that n is a power of the base.
        // In either case, n is not prime.
        if y <= 1u32 {
            return false;
        }
    }
    false
}

/// The Jacobi symbol (a/b) of an odd b > 0.
fn jacobi(a: u64, b: u64) -> i32 {
    let (mut a, mut b) = (a % b, b);
    let mut result = 1;
    while a != 0 {
        while a % 2 == 0 {
            a /= 2;
            if b % 8 == 3 || b % 8 == 5 {
                result = -result;
            }
        }
        std::mem::swap(&mut a, &mut b);
        if a % 4 == 3 && b % 4 == 3 {
            result = -result;
        }
        a %= b;
    }
    if b == 1 { result } else { 0 }
}

/// `mpz_stronglucas(n)` of GMP 6.3.0 (mpz/stronglucas.c): the strong Lucas
/// test of an odd `n` prime to 6, with the parameters suggested for the BPSW
/// test: P = 1 and Q = (1 - D) / 4, for the first D of 5, -7, 9, -11, ...
/// with (D/n) = -1. A square, and an `n` with a factor in common with a D
/// met before that one, are composite.
fn mpz_stronglucas(n: &Natural) -> bool {
    use malachite_base::num::arithmetic::traits::{CheckedSqrt, DivMod, Parity};
    use malachite_base::num::logic::traits::{BitAccess, SignificantBits};
    if n.checked_sqrt().is_some() {
        // A square is composite.
        return false;
    }
    // For the Ds of the sequence, which are 1 modulo 4, (D/n) = (n/|D|).
    let mut absD: u64 = 5;
    let mut negative = false;
    let D: i64 = loop {
        let r = u64::try_from(&(n % Natural::from(absD))).unwrap_or(0);
        match jacobi(r, absD) {
            -1 => {
                break if negative {
                    -(absD as i64)
                } else {
                    absD as i64
                };
            }
            0 => return false,
            _ => {}
        }
        absD += 2;
        negative = !negative;
    };
    let P: i64 = 1;
    let Q: i64 = (1 - D) / 4;
    let nn = Mpz::from(n.clone());
    let modn = |x: Mpz| -> Mpz { x.div_mod(&nn).1 };
    let half = |x: Mpz| -> Mpz {
        if x.even() {
            x >> 1u32
        } else {
            (x + &nn) >> 1u32
        }
    };
    // n + 1 = d * 2^s, with d odd.
    let np1 = n + Natural::from(1u32);
    let s = np1.trailing_zeros().unwrap_or(0);
    let d = &np1 >> s;
    // U_k, V_k and Q^k for k = 1, then for the longer prefixes of the bits
    // of d, up to k = d.
    let mut U = Mpz::from(1);
    let mut V = Mpz::from(P);
    let mut Qk = modn(Mpz::from(Q));
    for i in (0..d.significant_bits() - 1).rev() {
        U = modn(&U * &V);
        V = modn(&V * &V - Mpz::from(2) * &Qk);
        Qk = modn(&Qk * &Qk);
        if d.get_bit(i) {
            let U1 = half(modn(Mpz::from(P) * &U + &V));
            let V1 = half(modn(Mpz::from(D) * &U + Mpz::from(P) * &V));
            U = U1;
            V = V1;
            Qk = modn(&Qk * Mpz::from(Q));
        }
    }
    // n is a strong Lucas probable prime if U_d = 0 or V_{d 2^r} = 0 for
    // some 0 <= r < s.
    if U == 0 || V == 0 {
        return true;
    }
    for _ in 1..s {
        V = modn(&V * &V - Mpz::from(2) * &Qk);
        if V == 0 {
            return true;
        }
        Qk = modn(&Qk * &Qk);
    }
    false
}
