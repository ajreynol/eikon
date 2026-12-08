//! Port of test/unit/node/attribute_black.cpp.
//!
//! The fixture's attribute types are declared at the top level of this file,
//! as `attribute!` declares them, rather than in the fixture class.

use eikon::attribute;
use eikon::{Node, TNode};

use crate::test_node::TestNode;

/// `struct PrimitiveIntAttributeId`
#[allow(dead_code)]
struct PrimitiveIntAttributeId;
attribute!(PrimitiveIntAttribute = Attribute<PrimitiveIntAttributeId, u64>);
/// `struct TNodeAttributeId`
#[allow(dead_code)]
struct TNodeAttributeId;
attribute!(TNodeAttribute = Attribute<TNodeAttributeId, TNode>);
/// `struct StringAttributeId`
#[allow(dead_code)]
struct StringAttributeId;
attribute!(StringAttribute = Attribute<StringAttributeId, String>);
/// `struct BoolAttributeId`
#[allow(dead_code)]
struct BoolAttributeId;
attribute!(BoolAttribute = Attribute<BoolAttributeId, bool>);

#[test]
fn ints() {
    let t = TestNode::SetUp();
    let booleanType = t.d_nodeManager.booleanType();
    let node: Box<Node> = Box::new(t.d_skolemManager().mkDummySkolem("b", &booleanType, None));
    let val: u64 = 63489;
    let mut data0: u64 = 0;
    let mut data1: u64 = 0;

    let attr = PrimitiveIntAttribute;
    assert!(!node.getAttribute_ret(attr, &mut data0));
    node.setAttribute(attr, val);
    assert!(node.getAttribute_ret(attr, &mut data1));
    assert_eq!(data1, val);

    drop(node);
}

#[test]
fn tnodes() {
    let t = TestNode::SetUp();
    let booleanType = t.d_nodeManager.booleanType();
    let node: Box<Node> = Box::new(t.d_skolemManager().mkDummySkolem("b", &booleanType, None));

    let val = t.d_skolemManager().mkDummySkolem("b", &booleanType, None);
    let mut data0 = TNode::default();
    let mut data1 = TNode::default();

    let attr = TNodeAttribute;
    assert!(!node.getAttribute_ret(attr, &mut data0));
    node.setAttribute(attr, TNode::from(&val));
    assert!(node.getAttribute_ret(attr, &mut data1));
    assert_eq!(data1, val);

    drop(node);
}

#[test]
fn strings() {
    let t = TestNode::SetUp();
    let booleanType = t.d_nodeManager.booleanType();
    let node: Box<Node> = Box::new(t.d_skolemManager().mkDummySkolem("b", &booleanType, None));

    let val = String::from("63489");
    let mut data0 = String::new();
    let mut data1 = String::new();

    let attr = StringAttribute;
    assert!(!node.getAttribute_ret(attr, &mut data0));
    node.setAttribute(attr, val.clone());
    assert!(node.getAttribute_ret(attr, &mut data1));
    assert_eq!(data1, val);

    drop(node);
}

#[test]
fn bools() {
    let t = TestNode::SetUp();
    let booleanType = t.d_nodeManager.booleanType();
    let node: Box<Node> = Box::new(t.d_skolemManager().mkDummySkolem("b", &booleanType, None));

    let val = true;
    let mut data0 = false;
    let mut data1 = false;

    let attr = BoolAttribute;
    assert!(node.getAttribute_ret(attr, &mut data0));
    assert!(!data0);
    node.setAttribute(attr, val);
    assert!(node.getAttribute_ret(attr, &mut data1));
    assert_eq!(data1, val);

    drop(node);
}
