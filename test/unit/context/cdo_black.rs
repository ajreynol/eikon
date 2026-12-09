//! Port of test/unit/context/cdo_black.cpp.

use eikon::context::cdo::CDO;

use crate::test_context::TestContext;

#[test]
fn cdo() {
    let t = TestContext::SetUp();
    let d_context = t.context();
    // Test that push/pop maintains the original value
    let a1: CDO<i32> = CDO::new(d_context, None);
    a1.set(&5);
    assert_eq!(d_context.getLevel(), 0);
    d_context.push();
    a1.set(&10);
    assert_eq!(d_context.getLevel(), 1);
    assert_eq!(*a1.get(), 10);
    d_context.pop();
    assert_eq!(d_context.getLevel(), 0);
    assert_eq!(*a1.get(), 5);
}
