//! Port of test/unit/util/cardinality_black.cpp.
//!
//! The death tests expect `Assert` to fire, so they run only with the
//! `assertions` feature (cvc5 builds its unit tests only with assertions on).
//! The text they look for is that of the condition as eikon writes it
//! ("!self.isLargeFinite()" for cvc5's "!isLargeFinite()"), or eikon's name
//! of the function that failed ("Cardinality::getFiniteCardinality" for
//! cvc5's "getFiniteCardinality()"). A comparison with a number, which C++
//! converts with `Cardinality(long)`, constructs the cardinality explicitly.

use eikon::{Cardinality, Integer};

#[cfg(feature = "assertions")]
use crate::ASSERT_DEATH;

#[test]
// The assignments to `invalid` test assignment, as in cvc5, and are not all
// read.
#[allow(unused_assignments)]
fn cardinalities() {
    let zero = Cardinality::new(0);
    let one = Cardinality::new(1);
    let mut two = Cardinality::new(2);

    let mut invalid = Cardinality::new(0);
    #[cfg(feature = "assertions")]
    {
        ASSERT_DEATH!(1, invalid = Cardinality::new(-1), "card >= 0");
        ASSERT_DEATH!(2, invalid = Cardinality::new(-2), "card >= 0");
        ASSERT_DEATH!(
            3,
            invalid = Cardinality::new(Integer::new_str("-3983982192391747295721957", None)),
            "card >= 0"
        );
    }
    invalid = one.clone(); // test assignment
    invalid = Cardinality::new(5); // test assignment to temporary

    let copy = one.clone(); // test copy
    let big = Cardinality::new(Integer::new_str("3983982192391747295721957", None));
    let r = Cardinality::new(Cardinality::REALS);
    let i = Cardinality::new(Cardinality::INTEGERS);

    assert_eq!(zero.compare(&one), Cardinality::LESS);
    assert_eq!(one.compare(&two), Cardinality::LESS);
    assert_eq!(two.compare(&invalid), Cardinality::LESS);
    assert_eq!(invalid.compare(&big), Cardinality::LESS);
    assert_eq!(big.compare(&i), Cardinality::LESS);
    assert_eq!(i.compare(&r), Cardinality::LESS);

    assert_ne!(zero.compare(&one), Cardinality::GREATER);
    assert_ne!(zero.compare(&zero), Cardinality::GREATER);
    assert_ne!(one.compare(&two), Cardinality::GREATER);
    assert_ne!(one.compare(&one), Cardinality::GREATER);
    assert_ne!(two.compare(&invalid), Cardinality::GREATER);
    assert_ne!(two.compare(&two), Cardinality::GREATER);
    assert_ne!(invalid.compare(&big), Cardinality::GREATER);
    assert_ne!(invalid.compare(&invalid), Cardinality::GREATER);
    assert_ne!(big.compare(&i), Cardinality::GREATER);
    assert_ne!(big.compare(&big), Cardinality::GREATER);
    assert_ne!(i.compare(&r), Cardinality::GREATER);
    assert_ne!(i.compare(&i), Cardinality::GREATER);
    assert_ne!(r.compare(&r), Cardinality::GREATER);

    assert_eq!(zero.compare(&zero), Cardinality::EQUAL);
    assert_eq!(one.compare(&one), Cardinality::EQUAL);
    assert_eq!(two.compare(&two), Cardinality::EQUAL);
    assert_eq!(invalid.compare(&invalid), Cardinality::EQUAL);
    assert_eq!(copy.compare(&copy), Cardinality::EQUAL);
    assert_eq!(copy.compare(&one), Cardinality::EQUAL);
    assert_eq!(one.compare(&copy), Cardinality::EQUAL);
    assert_eq!(big.compare(&big), Cardinality::UNKNOWN);
    assert_eq!(i.compare(&i), Cardinality::EQUAL);
    assert_eq!(r.compare(&r), Cardinality::EQUAL);

    assert_ne!(zero.compare(&one), Cardinality::EQUAL);
    assert_ne!(one.compare(&two), Cardinality::EQUAL);
    assert_ne!(two.compare(&invalid), Cardinality::EQUAL);
    assert_ne!(copy.compare(&r), Cardinality::EQUAL);
    assert_ne!(copy.compare(&i), Cardinality::EQUAL);
    assert_ne!(big.compare(&i), Cardinality::EQUAL);
    assert_ne!(i.compare(&big), Cardinality::EQUAL);
    assert_ne!(big.compare(&zero), Cardinality::EQUAL);
    assert_ne!(r.compare(&i), Cardinality::EQUAL);
    assert_ne!(i.compare(&r), Cardinality::EQUAL);

    assert_eq!(r.compare(&zero), Cardinality::GREATER);
    assert_eq!(r.compare(&one), Cardinality::GREATER);
    assert_eq!(r.compare(&two), Cardinality::GREATER);
    assert_eq!(r.compare(&copy), Cardinality::GREATER);
    assert_eq!(r.compare(&invalid), Cardinality::GREATER);
    assert_eq!(r.compare(&big), Cardinality::GREATER);
    assert_eq!(r.compare(&i), Cardinality::GREATER);
    assert_ne!(r.compare(&r), Cardinality::GREATER);
    assert_ne!(r.compare(&r), Cardinality::LESS);

    assert!(zero.isFinite());
    assert!(one.isFinite());
    assert!(two.isFinite());
    assert!(copy.isFinite());
    assert!(invalid.isFinite());
    assert!(big.isFinite());
    assert!(!i.isFinite());
    assert!(!r.isFinite());

    assert!(!zero.isLargeFinite());
    assert!(!one.isLargeFinite());
    assert!(!two.isLargeFinite());
    assert!(!copy.isLargeFinite());
    assert!(!invalid.isLargeFinite());
    assert!(big.isLargeFinite());
    assert!(!i.isLargeFinite());
    assert!(!r.isLargeFinite());

    assert_eq!(zero.getFiniteCardinality(), 0);
    assert_eq!(one.getFiniteCardinality(), 1);
    assert_eq!(two.getFiniteCardinality(), 2);
    assert_eq!(copy.getFiniteCardinality(), 1);
    assert_eq!(invalid.getFiniteCardinality(), 5);
    #[cfg(feature = "assertions")]
    {
        ASSERT_DEATH!(4, big.getFiniteCardinality(), "!self.isLargeFinite()");
        ASSERT_DEATH!(
            5,
            i.getFiniteCardinality(),
            "Cardinality::getFiniteCardinality"
        );
        ASSERT_DEATH!(6, r.getFiniteCardinality(), "isFinite()");

        let beth = "!self.isFinite() && !self.isUnknown()";
        ASSERT_DEATH!(7, zero.getBethNumber(), beth);
        ASSERT_DEATH!(8, one.getBethNumber(), beth);
        ASSERT_DEATH!(9, two.getBethNumber(), beth);
        ASSERT_DEATH!(10, copy.getBethNumber(), beth);
        ASSERT_DEATH!(11, invalid.getBethNumber(), beth);
        ASSERT_DEATH!(12, big.getBethNumber(), beth);
    }
    assert!(i.getBethNumber() == 0);
    assert!(r.getBethNumber() == 1);

    assert_ne!(zero.compare(&Cardinality::INTEGERS), Cardinality::EQUAL);
    assert_ne!(one.compare(&Cardinality::INTEGERS), Cardinality::EQUAL);
    assert_ne!(two.compare(&Cardinality::INTEGERS), Cardinality::EQUAL);
    assert_ne!(copy.compare(&Cardinality::INTEGERS), Cardinality::EQUAL);
    assert_ne!(invalid.compare(&Cardinality::INTEGERS), Cardinality::EQUAL);
    assert_ne!(big.compare(&Cardinality::INTEGERS), Cardinality::EQUAL);
    assert_ne!(r.compare(&Cardinality::INTEGERS), Cardinality::EQUAL);
    assert_eq!(i.compare(&Cardinality::INTEGERS), Cardinality::EQUAL);

    assert_ne!(zero.compare(&Cardinality::REALS), Cardinality::EQUAL);
    assert_ne!(one.compare(&Cardinality::REALS), Cardinality::EQUAL);
    assert_ne!(two.compare(&Cardinality::REALS), Cardinality::EQUAL);
    assert_ne!(copy.compare(&Cardinality::REALS), Cardinality::EQUAL);
    assert_ne!(invalid.compare(&Cardinality::REALS), Cardinality::EQUAL);
    assert_ne!(big.compare(&Cardinality::REALS), Cardinality::EQUAL);
    assert_ne!(i.compare(&Cardinality::REALS), Cardinality::EQUAL);
    assert_eq!(r.compare(&Cardinality::REALS), Cardinality::EQUAL);

    // should work the other way too

    assert_ne!(Cardinality::INTEGERS.compare(&zero), Cardinality::EQUAL);
    assert_ne!(Cardinality::INTEGERS.compare(&one), Cardinality::EQUAL);
    assert_ne!(Cardinality::INTEGERS.compare(&two), Cardinality::EQUAL);
    assert_ne!(Cardinality::INTEGERS.compare(&copy), Cardinality::EQUAL);
    assert_ne!(Cardinality::INTEGERS.compare(&invalid), Cardinality::EQUAL);
    assert_ne!(Cardinality::INTEGERS.compare(&big), Cardinality::EQUAL);
    assert_ne!(Cardinality::INTEGERS.compare(&r), Cardinality::EQUAL);
    assert_eq!(Cardinality::INTEGERS.compare(&i), Cardinality::EQUAL);

    assert_ne!(Cardinality::REALS.compare(&zero), Cardinality::EQUAL);
    assert_ne!(Cardinality::REALS.compare(&one), Cardinality::EQUAL);
    assert_ne!(Cardinality::REALS.compare(&two), Cardinality::EQUAL);
    assert_ne!(Cardinality::REALS.compare(&copy), Cardinality::EQUAL);
    assert_ne!(Cardinality::REALS.compare(&invalid), Cardinality::EQUAL);
    assert_ne!(Cardinality::REALS.compare(&big), Cardinality::EQUAL);
    assert_ne!(Cardinality::REALS.compare(&i), Cardinality::EQUAL);
    assert_eq!(Cardinality::REALS.compare(&r), Cardinality::EQUAL);

    // finite cardinal arithmetic

    assert_eq!((&zero + &zero).compare(&zero), Cardinality::EQUAL);
    assert_eq!((&zero * &zero).compare(&zero), Cardinality::EQUAL);
    assert_eq!((&zero ^ &zero).compare(&one), Cardinality::EQUAL);
    assert_eq!((&zero + &one).compare(&one), Cardinality::EQUAL);
    assert_eq!((&zero * &one).compare(&zero), Cardinality::EQUAL);
    assert_eq!((&zero ^ &one).compare(&zero), Cardinality::EQUAL);
    assert_eq!((&one + &zero).compare(&one), Cardinality::EQUAL);
    assert_eq!((&one * &zero).compare(&zero), Cardinality::EQUAL);
    assert_eq!((&one ^ &zero).compare(&one), Cardinality::EQUAL);
    assert_eq!(
        (&two + &two).compare(&Cardinality::new(4)),
        Cardinality::EQUAL
    );
    assert_eq!(
        (&two ^ &two).compare(&Cardinality::new(4)),
        Cardinality::EQUAL
    );
    assert_eq!(
        (&two * &two).compare(&Cardinality::new(4)),
        Cardinality::EQUAL
    );
    // (two += two)
    two += two.clone();
    assert_eq!(two.compare(&Cardinality::new(4)), Cardinality::EQUAL);
    assert_eq!(two.compare(&Cardinality::new(4)), Cardinality::EQUAL);
    // (two = 2)
    two = Cardinality::new(2);
    assert_eq!(two.compare(&Cardinality::new(2)), Cardinality::EQUAL);
    assert_eq!(two.compare(&Cardinality::new(2)), Cardinality::EQUAL);
    // (two *= 2)
    two *= Cardinality::new(2);
    assert_eq!(two.compare(&Cardinality::new(4)), Cardinality::EQUAL);
    assert_eq!(two.compare(&Cardinality::new(4)), Cardinality::EQUAL);
    // ((two = 2) ^= 2)
    two = Cardinality::new(2);
    two ^= Cardinality::new(2);
    assert_eq!(two.compare(&Cardinality::new(4)), Cardinality::EQUAL);
    assert_eq!(two.compare(&Cardinality::new(4)), Cardinality::EQUAL);
    // (two = 2)
    two = Cardinality::new(2);
    assert_eq!(two.compare(&Cardinality::new(2)), Cardinality::EQUAL);

    // infinite cardinal arithmetic

    let x = i.clone();
    let y = &Cardinality::new(2) ^ &x;
    let z = &Cardinality::new(2) ^ &y;

    assert!(x.compare(&i) == Cardinality::EQUAL && y.compare(&r) == Cardinality::EQUAL);
    assert!(x.compare(&r) != Cardinality::EQUAL && y.compare(&i) != Cardinality::EQUAL);
    assert!(x.compare(&z) != Cardinality::EQUAL && y.compare(&z) != Cardinality::EQUAL);
    assert!(x.isCountable() && !x.isFinite());
    assert!(!(y.isCountable() && !y.isFinite()));
    assert!(!(z.isCountable() && !z.isFinite()));

    assert_eq!(big.compare(&x), Cardinality::LESS);
    assert_eq!(x.compare(&y), Cardinality::LESS);
    assert_eq!(y.compare(&z), Cardinality::LESS);

    #[cfg(feature = "assertions")]
    ASSERT_DEATH!(
        13,
        big.getBethNumber(),
        "!self.isFinite() && !self.isUnknown()"
    );
    assert_eq!(x.getBethNumber(), 0);
    assert_eq!(y.getBethNumber(), 1);
    assert_eq!(z.getBethNumber(), 2);

    assert_eq!((&zero ^ &x).compare(&zero), Cardinality::EQUAL);
    assert_eq!((&one ^ &x).compare(&one), Cardinality::EQUAL);
    assert!(
        (&two ^ &x).compare(&y) == Cardinality::EQUAL
            && (&two ^ &x).compare(&x) != Cardinality::EQUAL
    );
    assert!(
        (&big ^ &x).compare(&y) == Cardinality::EQUAL
            && (&big ^ &x).compare(&x) != Cardinality::EQUAL
    );
    assert_eq!((&two ^ &x).compare(&(&big ^ &x)), Cardinality::EQUAL);

    assert_eq!((&x ^ &zero).compare(&one), Cardinality::EQUAL);
    assert_eq!((&x ^ &one).compare(&x), Cardinality::EQUAL);
    assert_eq!((&x ^ &two).compare(&x), Cardinality::EQUAL);
    assert_eq!((&x ^ &big).compare(&x), Cardinality::EQUAL);
    assert_eq!((&x ^ &big).compare(&(&x ^ &two)), Cardinality::EQUAL);

    assert_eq!((&zero ^ &y).compare(&zero), Cardinality::EQUAL);
    assert_eq!((&one ^ &y).compare(&one), Cardinality::EQUAL);
    assert!(
        (&two ^ &y).compare(&x) != Cardinality::EQUAL
            && (&two ^ &y).compare(&y) != Cardinality::EQUAL
    );
    assert!(
        (&big ^ &y).compare(&y) != Cardinality::EQUAL
            && (&big ^ &y).compare(&y) != Cardinality::EQUAL
    );
    assert_eq!((&big ^ &y).getBethNumber(), 2);
    assert_eq!((&two ^ &y).compare(&(&big ^ &y)), Cardinality::EQUAL);

    assert_eq!((&y ^ &zero).compare(&one), Cardinality::EQUAL);
    assert_eq!((&y ^ &one).compare(&y), Cardinality::EQUAL);
    assert_eq!((&y ^ &two).compare(&y), Cardinality::EQUAL);
    assert_eq!((&y ^ &big).compare(&y), Cardinality::EQUAL);
    assert_eq!((&y ^ &big).compare(&(&y ^ &two)), Cardinality::EQUAL);

    assert_eq!((&x ^ &x).compare(&y), Cardinality::EQUAL);
    assert_eq!((&y ^ &x).compare(&y), Cardinality::EQUAL);
    assert_eq!((&x ^ &y).compare(&z), Cardinality::EQUAL);
    assert_eq!((&y ^ &y).compare(&z), Cardinality::EQUAL);
    assert_eq!((&z ^ &x).compare(&z), Cardinality::EQUAL);
    assert_eq!((&z ^ &y).compare(&z), Cardinality::EQUAL);
    assert_eq!(
        (&zero ^ &z).compare(&Cardinality::new(0)),
        Cardinality::EQUAL
    );
    assert_eq!(
        (&z ^ &zero).compare(&Cardinality::new(1)),
        Cardinality::EQUAL
    );
    assert_eq!(
        (&z ^ &Cardinality::new(0)).compare(&Cardinality::new(1)),
        Cardinality::EQUAL
    );
    assert_eq!((&two ^ &z).compare(&z), Cardinality::GREATER);
    assert_eq!((&big ^ &z).compare(&(&two ^ &z)), Cardinality::EQUAL);
    assert_eq!((&x ^ &z).compare(&(&two ^ &z)), Cardinality::EQUAL);
    assert_eq!((&y ^ &z).compare(&(&x ^ &z)), Cardinality::EQUAL);
    assert_eq!((&z ^ &z).compare(&(&x ^ &z)), Cardinality::EQUAL);
    assert_eq!((&z ^ &z).getBethNumber(), 3);
}

/// eikon only: a large finite cardinality prints as at least 2^64, where cvc5
/// prints 2^64 (docs/cvc5-changes.md, "Printing a large finite cardinality").
#[test]
fn print_large_finite() {
    let c = Cardinality::new(Integer::new_str("18446744073709551616", None));
    let large = &c ^ &c;
    assert!(large.isLargeFinite());
    assert_eq!(large.to_string(), ">= 2^64");
    assert_eq!(large.toString(), ">= 2^64");
    assert_eq!(Cardinality::new(5).to_string(), "5");
}
