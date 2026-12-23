//! Port of test/unit/expr/subs_erase_white.cpp.

use eikon::Subs;

use crate::test_node::TestNode;

fn SetUp() -> (TestNode, eikon::Node) {
    let t = TestNode::SetUp();
    let d_x = t
        .d_skolemManager()
        .mkDummySkolem("x", &t.d_nodeManager.booleanType(), None);
    (t, d_x)
}

#[test]
fn erase() {
    let (_t, d_x) = SetUp();
    let sigma = Subs::default();
    sigma.add(&d_x, None);
    assert!(sigma.contains(&d_x));
    sigma.erase(&d_x);
    assert!(!sigma.contains(&d_x));
}
