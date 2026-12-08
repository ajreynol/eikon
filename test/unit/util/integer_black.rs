//! Port of test/unit/util/integer_black.cpp.
//!
//! The death tests expect `Assert` to fire, so they run only with the
//! `assertions` feature (cvc5 builds its unit tests only with assertions on).
//! Not ported: the tests of `mkRandom`, which eikon does not port.

use eikon::Integer;
use eikon::base::stdexcept::invalid_argument;

#[cfg(feature = "assertions")]
use crate::ASSERT_DEATH;
use crate::{ASSERT_NO_THROW, ASSERT_THROW};

fn internalLength(i: i32) -> u32 {
    if i == 0 {
        1
    } else {
        let absi = if i < 0 { -i } else { i };
        let mut n = 0;
        let mut powN: i32 = 1;
        loop {
            powN <<= 1;
            n += 1;
            if absi < powN {
                break;
            }
        }
        n
    }
}

const s_large_val: &str = "4547897890548754897897897897890789078907890";
const s_lots_of_leading_zeros: &str = concat!(
    "00000000000000000000000000000000000000000000000000000000000000000000000000",
    "000000000000000000000000000000000000000000000000000000000000000000000001"
);

fn I(s: &str, base: u32) -> Integer {
    Integer::new_str(s, Some(base))
}

#[test]
fn constructors() {
    let z0 = Integer::new(1);
    assert_eq!(z0.getLong(), 1);

    let z1 = Integer::new(0);
    assert_eq!(z1.getLong(), 0);

    let z2 = Integer::new(-1);
    assert_eq!(z2.getLong(), -1);

    let z3 = Integer::new(0x890u64);
    assert_eq!(z3.getUnsignedLong(), 0x890);

    let z4 = Integer::default();
    assert_eq!(z4.getLong(), 0);

    let z5 = Integer::new_str("7896890", None);
    assert_eq!(z5.getUnsignedLong(), 7896890);

    let z6 = z5.clone();
    assert_eq!(z5.getUnsignedLong(), 7896890);
    assert_eq!(z6.getUnsignedLong(), 7896890);

    let bigValue = String::from("1536729");
    let z7 = Integer::new_str(&bigValue, None);
    assert_eq!(z7.getUnsignedLong(), 1536729);
}

#[test]
fn compare_against_zero() {
    let z = Integer::new(0);
    ASSERT_NO_THROW!({
        let _ = z == 0;
    });
    assert_eq!(z, 0);
}

#[test]
fn operator_assign() {
    let mut x = Integer::new(0);
    let mut y = Integer::new(79);
    let z = Integer::new(45789);

    assert_eq!(x.getUnsignedLong(), 0);
    assert_eq!(y.getUnsignedLong(), 79);
    assert_eq!(z.getUnsignedLong(), 45789);

    y = z.clone();
    x = y.clone();

    assert_eq!(x.getUnsignedLong(), 45789);
    assert_eq!(y.getUnsignedLong(), 45789);
    assert_eq!(z.getUnsignedLong(), 45789);

    let a = Integer::new(2);

    y = a.clone();

    assert_eq!(a.getUnsignedLong(), 2);
    assert_eq!(y.getUnsignedLong(), 2);
    assert_eq!(x.getUnsignedLong(), 45789);
    assert_eq!(z.getUnsignedLong(), 45789);
}

#[test]
fn operator_equals() {
    let a = Integer::new(0);
    let b = Integer::new(79);
    let c = Integer::new_str("79", None);
    let d = Integer::default();

    assert!(a == a);
    assert!(!(a == b));
    assert!(!(a == c));
    assert!(a == d);

    assert!(!(b == a));
    assert!(b == b);
    assert!(b == c);
    assert!(!(b == d));

    assert!(!(c == a));
    assert!(c == b);
    assert!(c == c);
    assert!(!(c == d));

    assert!(d == a);
    assert!(!(d == b));
    assert!(!(d == c));
    assert!(d == d);
}

#[test]
fn operator_not_equals() {
    let a = Integer::new(0);
    let b = Integer::new(79);
    let c = Integer::new_str("79", None);
    let d = Integer::default();

    assert!(!(a != a));
    assert!(a != b);
    assert!(a != c);
    assert!(!(a != d));

    assert!(b != a);
    assert!(!(b != b));
    assert!(!(b != c));
    assert!(b != d);

    assert!(c != a);
    assert!(!(c != b));
    assert!(!(c != c));
    assert!(c != d);

    assert!(!(d != a));
    assert!(d != b);
    assert!(d != c);
    assert!(!(d != d));
}

/// The nine results of `op` on each pair of 0, 79 and -34, against the
/// expected values in the order of the cvc5 test.
fn check_table(op: impl Fn(&Integer, &Integer) -> Integer, expected: [i64; 9]) {
    let vals = [Integer::new(0), Integer::new(79), Integer::new(-34)];
    let mut k = 0;
    for a in &vals {
        for b in &vals {
            assert_eq!(op(a, b), Integer::new(expected[k]), "entry {k}");
            k += 1;
        }
    }
}

#[test]
fn operator_subtract() {
    check_table(|a, b| a - b, [0, -79, 34, 79, 0, 113, -34, -113, 0]);
}

#[test]
fn operator_add() {
    check_table(|a, b| a + b, [0, 79, -34, 79, 158, 45, -34, 45, -68]);
}

#[test]
fn operator_mult() {
    check_table(|a, b| a * b, [0, 0, 0, 0, 6241, -2686, 0, -2686, 1156]);
}

#[test]
fn to_string() {
    let large = Integer::new_str(s_large_val, None);
    let res = format!("{large}");

    assert_eq!(res, large.toString(None));
}

#[test]
fn base_inference() {
    assert_eq!(I("0xa", 0), 10);
    assert_eq!(I("0xff", 0), 255);
    assert_eq!(I("011", 0), 9);
    assert_eq!(I("0b1010", 0), 10);
    assert_eq!(I("-1", 0), -1);
    assert_eq!(I("42", 0), 42);
    assert_eq!(I("0", 0), 0);
    assert_eq!(I("-0", 0), 0);
    // A leading '-' precedes the base prefix and must not defeat the inference.
    assert_eq!(I("-0xa", 0), -10);
    assert_eq!(I("-0xff", 0), -255);
    assert_eq!(I("-0XFF", 0), -255);
    assert_eq!(I("-011", 0), -9);
    assert_eq!(I("-0010", 0), -8);
    assert_eq!(I("-0b1010", 0), -10);
    assert_eq!(I("-0B1010", 0), -10);
    assert_eq!(I("-00", 0), 0);
    assert_eq!(I("-42", 0), -42);
}

#[test]
fn fits_signed_int() {
    let imin = Integer::new(i32::MIN);
    let imax = Integer::new(i32::MAX);
    let too_small = Integer::new(i64::MIN);
    assert!(imin.fitsSignedInt());
    assert!(imax.fitsSignedInt());
    assert!(!too_small.fitsSignedInt());
    assert_eq!(imin.getSignedInt(), i32::MIN);
    assert_eq!(imax.getSignedInt(), i32::MAX);
}

#[test]
fn parse_errors() {
    ASSERT_THROW!(Integer::new_str("abracadabra", None), invalid_argument);
    ASSERT_THROW!(Integer::new_str("+-1", None), invalid_argument);
    ASSERT_THROW!(Integer::new_str("-+1", None), invalid_argument);
    ASSERT_THROW!(Integer::new_str("5i", None), invalid_argument);
    ASSERT_THROW!(Integer::new_str("10xyz", None), invalid_argument);
    ASSERT_THROW!(I("0xff", 10), invalid_argument);
    ASSERT_THROW!(I("#x5", 0), invalid_argument);
    ASSERT_THROW!(I("0b123", 0), invalid_argument);
    ASSERT_THROW!(I("08", 0), invalid_argument);
    ASSERT_THROW!(I("-08", 0), invalid_argument);
    ASSERT_THROW!(I("-0b123", 0), invalid_argument);
    ASSERT_THROW!(I("-0xg", 0), invalid_argument);
}

/// The strings below were accepted by exactly one of the two arithmetic
/// backends, and in every case the accepting backend returned a value rather
/// than reporting an error. That means the same input silently meant different
/// things depending on how cvc5 was configured: a value in one build, an
/// exception in the other. They are now rejected by both.
#[test]
fn parse_rejects_backend_specific_strings() {
    // GMP ignores whitespace anywhere in the string, so a literal containing a
    // stray space was read as though the space were not there: Integer("1 2")
    // returned 12. A typo in a literal became a different number instead of an
    // error, at every base.
    ASSERT_THROW!(Integer::new_str("1 2", None), invalid_argument);
    ASSERT_THROW!(Integer::new_str(" 12", None), invalid_argument);
    ASSERT_THROW!(Integer::new_str("12 ", None), invalid_argument);
    ASSERT_THROW!(Integer::new_str("1\t2", None), invalid_argument);
    ASSERT_THROW!(Integer::new_str("1\n2", None), invalid_argument);
    ASSERT_THROW!(I("1 2", 0), invalid_argument);
    ASSERT_THROW!(I("1 2", 16), invalid_argument);
    ASSERT_THROW!(I("0x1 2", 0), invalid_argument);

    // GMP read a base prefix with no digits after it as zero, so a truncated
    // literal became 0 rather than an error.
    ASSERT_THROW!(I("0x", 0), invalid_argument);
    ASSERT_THROW!(I("0b", 0), invalid_argument);
    ASSERT_THROW!(I("-0x", 0), invalid_argument);
    ASSERT_THROW!(I("-0b", 0), invalid_argument);

    // CLN read an empty or sign-only string as zero, so a missing value became 0
    // rather than an error.
    ASSERT_THROW!(Integer::new_str("", None), invalid_argument);
    ASSERT_THROW!(Integer::new_str("-", None), invalid_argument);
    ASSERT_THROW!(I("", 0), invalid_argument);
    ASSERT_THROW!(I("-", 0), invalid_argument);
    ASSERT_THROW!(I("", 16), invalid_argument);
    ASSERT_THROW!(I("-", 2), invalid_argument);

    // CLN accepted a leading '+' and GMP did not, so the same string parsed in
    // one build and threw in the other.
    ASSERT_THROW!(Integer::new_str("+1", None), invalid_argument);
    ASSERT_THROW!(I("+0", 0), invalid_argument);
    ASSERT_THROW!(I("+010", 0), invalid_argument);
    ASSERT_THROW!(I("+ff", 16), invalid_argument);

    // GMP reads bases 37 to 62, where CLN reports an error, so a literal in one
    // of those bases parsed in a GMP build and threw in a CLN build. Base 1 is
    // not a base at all and is rejected with them.
    ASSERT_THROW!(I("z", 37), invalid_argument);
    ASSERT_THROW!(I("Z", 37), invalid_argument);
    ASSERT_THROW!(I("9", 37), invalid_argument);
    ASSERT_THROW!(I("9", 62), invalid_argument);
    ASSERT_THROW!(I("9", 63), invalid_argument);
    ASSERT_THROW!(I("0", 1), invalid_argument);
    ASSERT_THROW!(I("1", 1), invalid_argument);
}

/// Restricting the accepted syntax must not narrow it below what both backends
/// already accepted, so pin the shape of what stays valid.
#[test]
fn parse_accepts() {
    assert_eq!(Integer::new_str("0", None), 0);
    assert_eq!(Integer::new_str("-0", None), 0);
    // Leading zeroes are permitted, unlike the SMT-LIB numeral syntax enforced
    // at the API level.
    assert_eq!(Integer::new_str("007", None), 7);
    assert_eq!(Integer::new_str("-007", None), -7);
    assert_eq!(Integer::new_str(s_lots_of_leading_zeros, None), 1);
    // Digits above 9 are accepted in either case.
    assert_eq!(I("ff", 16), 255);
    assert_eq!(I("FF", 16), 255);
    assert_eq!(I("-ff", 16), -255);
    assert_eq!(I("0FF", 16), 255);
    // The supported bases run to 36 inclusive.
    assert_eq!(I("z", 36), 35);
    assert_eq!(I("Z", 36), 35);
    assert_eq!(I("zz", 36), 1295);
    assert_eq!(I("1", 2), 1);
    assert_eq!(I("1010", 2), 10);
    assert_eq!(I("-1010", 2), -10);
    assert_eq!(I("777", 8), 511);
    // A base prefix is only recognised when the base is inferred.
    ASSERT_THROW!(I("0x10", 16), invalid_argument);
    // Digits must be in range for the given base.
    ASSERT_THROW!(I("2", 2), invalid_argument);
    ASSERT_THROW!(I("8", 8), invalid_argument);
    ASSERT_THROW!(I("g", 16), invalid_argument);
}

#[test]
fn pow() {
    assert_eq!(Integer::new(1), Integer::new(1).pow(0));
    assert_eq!(Integer::new(1), Integer::new(5).pow(0));
    assert_eq!(Integer::new(1), Integer::new(-1).pow(0));
    assert_eq!(Integer::new(0), Integer::new(0).pow(1));
    assert_eq!(Integer::new(5), Integer::new(5).pow(1));
    assert_eq!(Integer::new(-5), Integer::new(-5).pow(1));
    assert_eq!(Integer::new(16), Integer::new(2).pow(4));
    assert_eq!(Integer::new(16), Integer::new(-2).pow(4));
    assert_eq!(Integer::new(1000), Integer::new(10).pow(3));
    assert_eq!(Integer::new(-1000), Integer::new(-10).pow(3));
}

#[test]
fn overly_long_signed() {
    let sl = i64::MAX;
    let i = Integer::new(sl);
    assert_eq!(i.getLong(), sl);
    ASSERT_NO_THROW!(i.getSigned64());
    assert_eq!(i.getSigned64(), sl);
    #[cfg(feature = "assertions")]
    {
        let i = i + Integer::new(1);
        ASSERT_DEATH!(1, i.getSigned64(), "Overflow detected");
    }
}

#[test]
fn overly_long_unsigned() {
    let ul = u64::MAX;
    let i = Integer::new(ul);
    assert_eq!(i.getUnsignedLong(), ul);
    #[cfg(feature = "assertions")]
    ASSERT_DEATH!(1, i.getLong(), "Overflow detected");
    ASSERT_NO_THROW!(i.getUnsigned64());
    assert_eq!(i.getUnsigned64(), ul);
    let ulplus1 = ul.wrapping_add(1);
    assert_eq!(ulplus1, 0);
    #[cfg(feature = "assertions")]
    {
        let i = i + Integer::new(1);
        ASSERT_DEATH!(2, i.getUnsignedLong(), "Overflow detected");
    }
}

#[test]
fn getSigned64() {
    {
        let i = i64::MAX;
        let a = Integer::new(i);
        assert_eq!(a.getSigned64(), i);
        #[cfg(feature = "assertions")]
        ASSERT_DEATH!(1, (&a + Integer::new(1)).getSigned64(), "Overflow detected");
    }
    {
        let i = i64::MIN;
        let a = Integer::new(i);
        assert_eq!(a.getSigned64(), i);
        #[cfg(feature = "assertions")]
        ASSERT_DEATH!(2, (&a - Integer::new(1)).getSigned64(), "Overflow detected");
    }
}

#[test]
fn getUnsigned64() {
    {
        let i = u64::MAX;
        let a = Integer::new(i);
        assert_eq!(a.getUnsigned64(), i);
        #[cfg(feature = "assertions")]
        ASSERT_DEATH!(
            1,
            (&a + Integer::new(1)).getUnsigned64(),
            "Overflow detected"
        );
    }
    {
        let i = u64::MIN;
        let a = Integer::new(i);
        assert_eq!(a.getUnsigned64(), i);
        #[cfg(feature = "assertions")]
        ASSERT_DEATH!(
            2,
            (&a - Integer::new(1)).getUnsigned64(),
            "Overflow detected"
        );
    }
}

#[test]
fn testBit() {
    let bits =
        |v: i32| -> Vec<bool> { (0..=6).rev().map(|b| Integer::new(v).testBit(b)).collect() };
    assert_eq!(bits(0), [false, false, false, false, false, false, false]);
    assert_eq!(bits(-1), [true, true, true, true, true, true, true]);
    assert_eq!(bits(10), [false, false, false, true, false, true, false]);
    assert_eq!(bits(14), [false, false, false, true, true, true, false]);
    assert_eq!(bits(64), [true, false, false, false, false, false, false]);
}

#[test]
fn length() {
    for i in -17..=17 {
        assert_eq!(Integer::new(i).length(), internalLength(i) as usize);
    }
}

#[test]
fn euclidianQR() {
    let (mut q, mut r) = (Integer::default(), Integer::default());
    let cases = [
        (1, 4, 0, 1),
        (1, -4, 0, 1),
        (-1, 4, -1, 3),
        (-1, -4, 1, 3),
        (5, 4, 1, 1),
        (5, -4, -1, 1),
        (-5, 4, -2, 3),
        (-5, -4, 2, 3),
    ];
    for (x, y, eq, er) in cases {
        Integer::euclidianQR(&mut q, &mut r, &Integer::new(x), &Integer::new(y));
        assert_eq!(q, Integer::new(eq));
        assert_eq!(r, Integer::new(er));
    }
}

#[test]
fn floorQR() {
    let (mut q, mut r) = (Integer::default(), Integer::default());
    let cases = [
        (1, 4, 0, 1),
        (1, -4, -1, -3),
        (-1, 4, -1, 3),
        (-1, -4, 0, -1),
        (5, 4, 1, 1),
        (5, -4, -2, -3),
        (-5, 4, -2, 3),
        (-5, -4, 1, -1),
    ];
    for (x, y, eq, er) in cases {
        Integer::floorQR(&mut q, &mut r, &Integer::new(x), &Integer::new(y));
        assert_eq!(q, Integer::new(eq));
        assert_eq!(r, Integer::new(er));
    }
}

#[test]
fn leadingZeros() {
    let leadingZeros = String::from(s_lots_of_leading_zeros);
    let one = Integer::new(1u32);
    let one_from_string = I(&leadingZeros, 2);
    assert_eq!(one, one_from_string);
}

#[test]
fn modAdd() {
    for i in 0..=10u32 {
        for j in 0..=10u32 {
            let x = Integer::new(i);
            let y = &x + Integer::new(j);
            for m in [3, 7, 11] {
                let yp = x.modAdd(&Integer::new(j), &Integer::new(m));
                let mut yy = y.clone();
                while yy >= m {
                    yy -= Integer::new(m);
                }
                assert_eq!(yp, yy);
            }
        }
    }
}

#[test]
fn modMultiply() {
    for i in 0..=10u32 {
        for j in 0..=10u32 {
            let x = Integer::new(i);
            let y = &x * Integer::new(j);
            for m in [3, 7, 11] {
                let yp = x.modMultiply(&Integer::new(j), &Integer::new(m));
                let mut yy = y.clone();
                while yy >= m {
                    yy -= Integer::new(m);
                }
                assert_eq!(yp, yy);
            }
        }
    }
}

#[test]
fn modInverse() {
    for i in 0..=10u32 {
        let x = Integer::new(i);
        let inv = x.modInverse(&Integer::new(3));
        if i == 0 || i == 3 || i == 6 || i == 9 {
            assert_eq!(inv, -1); /* no inverse */
        } else {
            assert_eq!(x.modMultiply(&inv, &Integer::new(3)), 1);
        }
        let inv = x.modInverse(&Integer::new(7));
        if i == 0 || i == 7 {
            assert_eq!(inv, -1); /* no inverse */
        } else {
            assert_eq!(x.modMultiply(&inv, &Integer::new(7)), 1);
        }
        let inv = x.modInverse(&Integer::new(11));
        if i == 0 {
            assert_eq!(inv, -1); /* no inverse */
        } else {
            assert_eq!(x.modMultiply(&inv, &Integer::new(11)), 1);
        }
    }
}
