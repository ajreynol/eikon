//! Port of test/unit/util/check_white.cpp.

use eikon::{AlwaysAssert, Assert, CVC5_FATAL};

use crate::ASSERT_DEATH;

const K_ONE: u32 = 1;

// This test just checks that this statement compiles.
#[allow(dead_code)]
fn terminalCvc5Fatal() -> String {
    CVC5_FATAL!(
        "This is a test that confirms that CVC5_FATAL can be a terminal statement in a \
         function that has a non-void return type."
    )
}

#[test]
fn check() {
    AlwaysAssert!(K_ONE >= 1, "{} must be positive", K_ONE);
}

#[test]
fn dcheck() {
    Assert!(K_ONE == 1, "always passes");
    #[cfg(not(feature = "assertions"))]
    Assert!(false, "Will not be compiled in when CVC5_ASSERTIONS off.");
}

#[test]
fn pointer_type_can_be_condition() {
    // eikon: a C++ pointer converts to bool; a Rust reference does not, so
    // the condition says what the conversion would.
    let one_pointer: Option<&u32> = Some(&K_ONE);
    Assert!(one_pointer.is_some());
    AlwaysAssert!(one_pointer.is_some());
}

#[test]
fn expect_abort() {
    // eikon: googletest builds this test with CVC5_ASSERTIONS, where
    // Assert(false) aborts too; the safe build does not.
    #[cfg(feature = "assertions")]
    ASSERT_DEATH!(1, Assert!(false), "false");
    ASSERT_DEATH!(2, AlwaysAssert!(false), "false");
}
