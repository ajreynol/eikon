//! Port of test/unit/util/assert_white.cpp.

use eikon::base::check::AssertArgumentException;
use eikon::base::exception::IllegalArgumentException;
use eikon::{
    AlwaysAssert, AlwaysAssertArgument, Assert, AssertArgument, IllegalArgument, Unhandled,
    Unimplemented, Unreachable,
};

use crate::{ASSERT_DEATH, ASSERT_NO_THROW, ASSERT_THROW};

#[test]
fn Assert() {
    #[cfg(feature = "assertions")]
    ASSERT_DEATH!(1, Assert!(false), "false");
    #[cfg(not(feature = "assertions"))]
    ASSERT_NO_THROW!(Assert!(false));
    ASSERT_DEATH!(2, AlwaysAssert!(false), "false");
    Assert!(true);
    AlwaysAssert!(true);
}

#[test]
fn AssertArgument() {
    #[cfg(feature = "assertions")]
    ASSERT_THROW!(AssertArgument!(false, "x"), AssertArgumentException);
    #[cfg(not(feature = "assertions"))]
    ASSERT_NO_THROW!(AssertArgument!(false, "x"));
    ASSERT_THROW!(AlwaysAssertArgument!(false, "x"), AssertArgumentException);
    ASSERT_NO_THROW!(AssertArgument!(true, "x"));
    ASSERT_NO_THROW!(AssertArgument!(true, "x"));
}

#[test]
fn Unreachable() {
    ASSERT_DEATH!(1, Unreachable!(), "Unreachable code reached ");
    ASSERT_DEATH!(2, Unreachable!("hello"), "Unreachable code reached hello");
    ASSERT_DEATH!(
        3,
        Unreachable!("{}{}", "hello ", "world"),
        "Unreachable code reached hello world"
    );
}

#[test]
fn Unhandled() {
    ASSERT_DEATH!(1, Unhandled!(), "Unhandled case encountered ");
    ASSERT_DEATH!(2, Unhandled!("{}", 5), "Unhandled case encountered 5");
    ASSERT_DEATH!(3, Unhandled!("foo"), "Unhandled case encountered foo");
    ASSERT_DEATH!(
        4,
        Unhandled!("{}{}{}", "foo ", "bar", " baz"),
        "Unhandled case encountered foo bar baz"
    );
}

#[test]
fn Unimplemented() {
    ASSERT_DEATH!(1, Unimplemented!(), "Unimplemented code encountered ");
}

#[test]
fn IllegalArgument() {
    ASSERT_THROW!(IllegalArgument!("x"), IllegalArgumentException);
}

#[test]
fn CheckArgument() {
    ASSERT_THROW!(
        eikon::base::exception::CheckArgument(false, "x", None),
        IllegalArgumentException
    );
}
