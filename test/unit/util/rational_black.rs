//! Port of test/unit/util/rational_black.cpp.

use eikon::Rational;
use eikon::base::stdexcept::invalid_argument;

use crate::ASSERT_THROW;

#[test]
fn fromDecimal() {
    assert_eq!(Rational::new_frac(0, 1), Rational::fromDecimal("0"));
    assert_eq!(Rational::new_frac(1, 1), Rational::fromDecimal("1"));
    assert_eq!(Rational::new_frac(-1, 1), Rational::fromDecimal("-1"));
    assert_eq!(Rational::new_frac(3, 2), Rational::fromDecimal("1.5"));
    assert_eq!(Rational::new_frac(-3, 2), Rational::fromDecimal("-1.5"));
    assert_eq!(Rational::new_frac(7, 10), Rational::fromDecimal(".7"));
    assert_eq!(Rational::new_frac(-7, 10), Rational::fromDecimal("-.7"));
    assert_eq!(Rational::new_frac(5, 1), Rational::fromDecimal("5."));
    assert_eq!(Rational::new_frac(-5, 1), Rational::fromDecimal("-5."));
    assert_eq!(
        Rational::new_frac(12345, 100),
        Rational::fromDecimal("123.45")
    );

    ASSERT_THROW!(Rational::fromDecimal("1.2.3"), invalid_argument);
    ASSERT_THROW!(Rational::fromDecimal("1.2/3"), invalid_argument);
    ASSERT_THROW!(Rational::fromDecimal("Hello, world!"), invalid_argument);
}
