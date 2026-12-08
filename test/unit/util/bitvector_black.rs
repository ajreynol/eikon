//! Port of test/unit/util/bitvector_black.cpp.
//!
//! The death tests expect `Assert` to fire, so they run only with the
//! `assertions` feature (cvc5 builds its unit tests only with assertions on).
//! The text they look for is that of the condition as eikon writes it, which
//! reaches the members through `self.`: "high < self.d_size" for cvc5's
//! "high < d_size".

use eikon::{BitVector, Integer};

#[cfg(feature = "assertions")]
use crate::ASSERT_DEATH;

/// `class TestUtilBlackBitVector`, the fixture.
struct TestUtilBlackBitVector {
    d_zero: BitVector,
    d_one: BitVector,
    d_two: BitVector,
    d_neg_one: BitVector,
    d_ones: BitVector,
}

impl TestUtilBlackBitVector {
    fn SetUp() -> Self {
        TestUtilBlackBitVector {
            d_zero: BitVector::new_size(4),
            d_one: BitVector::mkOne(4),
            d_two: BitVector::new_str("0010", Some(2)),
            d_neg_one: BitVector::new(4, Integer::new(-1)),
            d_ones: BitVector::mkOnes(4),
        }
    }
}

#[test]
fn string_constructor() {
    let b1 = BitVector::new_str("0101", Some(2));
    assert_eq!(4u32, b1.getSize());
    assert_eq!("0101", b1.toString(None));
    assert_eq!("5", b1.toString(Some(10)));
    assert_eq!("5", b1.toString(Some(16)));

    let b2 = BitVector::new_str("000001", Some(2));
    assert_eq!(6u32, b2.getSize());
    assert_eq!("000001", b2.toString(None));
    assert_eq!("1", b2.toString(Some(10)));
    assert_eq!("1", b2.toString(Some(16)));

    let b3 = BitVector::new_str("7f", Some(16));
    assert_eq!(8u32, b3.getSize());
    assert_eq!("01111111", b3.toString(None));
    assert_eq!("127", b3.toString(Some(10)));
    assert_eq!("7f", b3.toString(Some(16)));

    let b4 = BitVector::new_str("01a", Some(16));
    assert_eq!(12u32, b4.getSize());
    assert_eq!("000000011010", b4.toString(None));
    assert_eq!("26", b4.toString(Some(10)));
    assert_eq!("1a", b4.toString(Some(16)));

    #[cfg(feature = "assertions")]
    {
        ASSERT_DEATH!(
            1,
            BitVector::new_str("-4", Some(10)),
            "num.bytes().next() != Some(b'-')"
        );
        ASSERT_DEATH!(
            2,
            BitVector::new_str("-0010", Some(2)),
            "num.bytes().next() != Some(b'-')"
        );
        ASSERT_DEATH!(3, BitVector::new_str("-3210", Some(4)), "base == 2");
    }
    assert_eq!(3, BitVector::new_str("4", Some(10)).getSize());
}

#[test]
fn other_constructors() {
    let b1 = BitVector::new(8, 255u32);
    let b2 = BitVector::new_bv(4, &b1);
    let b3 = BitVector::new(4, 255u32);
    assert_eq!(b2, b3);
}

#[test]
fn conversions() {
    let t = TestUtilBlackBitVector::SetUp();
    assert_eq!(t.d_two.toSignedInteger(), Integer::new(2));
    assert_eq!(t.d_neg_one.toString(None), "1111");
    assert_eq!(*t.d_neg_one.getValue(), Integer::new(15));
    assert_eq!(t.d_neg_one.getSize(), 4);
    assert_eq!(t.d_neg_one.toInteger(), Integer::new(15));
    assert_eq!(t.d_neg_one.toSignedInteger(), Integer::new(-1));

    assert_eq!(t.d_zero.hash(), (&t.d_one - &t.d_one).hash());
    assert_ne!(t.d_neg_one.hash(), t.d_zero.hash());
}

#[test]
fn setBit_getBit() {
    let t = TestUtilBlackBitVector::SetUp();
    let mut ones = t.d_one.clone();
    assert_eq!(
        *ones.setBit(1, true).setBit(2, true).setBit(3, true),
        t.d_ones
    );

    let mut zero = t.d_ones.clone();
    assert_eq!(
        *zero
            .setBit(0, false)
            .setBit(1, false)
            .setBit(2, false)
            .setBit(3, false),
        t.d_zero
    );

    ones = t.d_ones.clone();
    assert_eq!(*ones.setBit(0, false).setBit(0, true), t.d_ones);

    let mut not_one = t.d_ones.clone();
    assert_eq!(
        *not_one.setBit(0, false),
        !BitVector::mkOne(t.d_one.getSize())
    );

    assert!(t.d_ones.isBitSet(3));
    assert!(!t.d_two.isBitSet(3));

    assert_eq!(*t.d_one.getValue(), Integer::new(1));
    assert_eq!(t.d_zero.isPow2(), 0);
    assert_eq!(t.d_one.isPow2(), 1);
    assert_eq!(t.d_two.isPow2(), 2);
    assert_eq!(t.d_ones.isPow2(), 0);
}

#[test]
fn concat_extract() {
    let t = TestUtilBlackBitVector::SetUp();
    let b = t.d_one.concat(&t.d_zero);
    assert_eq!(b.toString(None), "00010000");
    assert_eq!(b.extract(7, 4), t.d_one);
    #[cfg(feature = "assertions")]
    {
        ASSERT_DEATH!(1, b.extract(4, 7), "low <= high");
        ASSERT_DEATH!(2, b.extract(8, 3), "high < self.d_size");
    }
    assert_eq!(b.concat(&BitVector::default()), b);
}

#[test]
fn comparisons() {
    let t = TestUtilBlackBitVector::SetUp();
    assert_ne!(t.d_zero, t.d_one);
    assert!(t.d_neg_one > t.d_zero);
    assert!(t.d_neg_one >= t.d_zero);
    assert!(t.d_neg_one >= t.d_neg_one);
    assert!(t.d_neg_one == t.d_neg_one);
    assert!(t.d_zero.unsignedLessThan(&t.d_neg_one));
    assert!(t.d_zero.unsignedLessThanEq(&t.d_neg_one));
    assert!(t.d_zero.unsignedLessThanEq(&t.d_zero));
    assert!(t.d_zero < t.d_neg_one);
    assert!(t.d_zero <= t.d_neg_one);
    assert!(t.d_zero <= t.d_zero);
    assert!(t.d_neg_one.signedLessThan(&t.d_zero));
    assert!(t.d_neg_one.signedLessThanEq(&t.d_zero));
    assert!(t.d_neg_one.signedLessThanEq(&t.d_neg_one));

    #[cfg(feature = "assertions")]
    {
        let b = t.d_neg_one.concat(&t.d_neg_one);
        ASSERT_DEATH!(1, b.unsignedLessThan(&t.d_neg_one), "d_size == y.d_size");
        ASSERT_DEATH!(2, t.d_neg_one.unsignedLessThanEq(&b), "d_size == y.d_size");
        ASSERT_DEATH!(3, b.signedLessThan(&t.d_neg_one), "d_size == y.d_size");
        ASSERT_DEATH!(4, t.d_neg_one.signedLessThanEq(&b), "d_size == y.d_size");
    }
}

#[test]
fn bitwise_operators() {
    let t = TestUtilBlackBitVector::SetUp();
    assert_eq!((&t.d_one ^ &t.d_neg_one).toString(None), "1110");
    assert_eq!((&t.d_two | &t.d_one).toString(None), "0011");
    assert_eq!((&t.d_neg_one & &t.d_two).toString(None), "0010");
    assert_eq!((!&t.d_two).toString(None), "1101");
}

#[test]
fn arithmetic() {
    let t = TestUtilBlackBitVector::SetUp();
    assert_eq!(&t.d_neg_one + &t.d_one, t.d_zero);
    assert_eq!(*(&t.d_neg_one - &t.d_one).getValue(), Integer::new(14));
    assert_eq!(*(-&t.d_neg_one).getValue(), Integer::new(1));

    assert_eq!(
        *(&t.d_two * (&t.d_two + &t.d_one)).getValue(),
        Integer::new(6)
    );

    assert_eq!(t.d_two.unsignedDivTotal(&t.d_zero), t.d_neg_one);
    assert_eq!(
        *t.d_neg_one.unsignedDivTotal(&t.d_two).getValue(),
        Integer::new(7)
    );

    assert_eq!(t.d_two.unsignedRemTotal(&t.d_zero), t.d_two);
    assert_eq!(t.d_neg_one.unsignedRemTotal(&t.d_two), t.d_one);

    #[cfg(feature = "assertions")]
    {
        let b = t.d_neg_one.concat(&t.d_neg_one);
        ASSERT_DEATH!(
            1,
            {
                let _ = &b + &t.d_neg_one;
            },
            "a.getSize() == b.getSize()"
        );
        ASSERT_DEATH!(
            2,
            {
                let _ = &t.d_neg_one * &b;
            },
            "a.getSize() == b.getSize()"
        );
        ASSERT_DEATH!(3, b.unsignedDivTotal(&t.d_neg_one), "d_size == y.d_size");
        ASSERT_DEATH!(4, t.d_neg_one.unsignedRemTotal(&b), "d_size == y.d_size");
    }
}

#[test]
fn extend_operators() {
    let t = TestUtilBlackBitVector::SetUp();
    assert_eq!(t.d_one.zeroExtend(4), t.d_zero.concat(&t.d_one));
    assert_eq!(t.d_one.zeroExtend(0), t.d_one);
    assert_eq!(t.d_neg_one.signExtend(4), t.d_neg_one.concat(&t.d_neg_one));
    assert_eq!(t.d_one.signExtend(4), t.d_zero.concat(&t.d_one));
    assert_eq!(t.d_one.signExtend(0), t.d_one);
}

#[test]
fn shift_operators() {
    let t = TestUtilBlackBitVector::SetUp();
    assert_eq!(t.d_one.leftShift(&t.d_one), t.d_two);
    assert_eq!(t.d_one.leftShift(&t.d_neg_one), t.d_zero);
    assert_eq!(t.d_one.leftShift(&t.d_zero), t.d_one);

    assert_eq!(t.d_two.logicalRightShift(&t.d_one), t.d_one);
    assert_eq!(t.d_two.logicalRightShift(&t.d_neg_one), t.d_zero);

    assert_eq!(t.d_two.arithRightShift(&t.d_one), t.d_one);
    assert_eq!(t.d_neg_one.arithRightShift(&t.d_one), t.d_neg_one);
    assert_eq!(t.d_neg_one.arithRightShift(&t.d_neg_one), t.d_neg_one);
    assert_eq!(t.d_two.arithRightShift(&t.d_neg_one), t.d_zero);
}

#[test]
fn static_helpers() {
    let t = TestUtilBlackBitVector::SetUp();
    assert_eq!(BitVector::mkZero(4), t.d_zero);
    assert_eq!(BitVector::mkOne(4), t.d_one);
    assert_eq!(BitVector::mkOnes(4), t.d_neg_one);
    assert_eq!(
        BitVector::mkMinSigned(4).toSignedInteger(),
        Integer::new(-8)
    );
    assert_eq!(BitVector::mkMaxSigned(4).toSignedInteger(), Integer::new(7));
}
