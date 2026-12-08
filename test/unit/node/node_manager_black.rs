//! Port of test/unit/node/node_manager_black.cpp.
//!
//! The death tests expect `Assert` to fire, so they run only with the
//! `assertions` feature. cvc5 prints the kind in its message as the SMT-LIB
//! name (`and`), through the printer, which is not ported; eikon prints its
//! name (`AND`), so the tests look for the rest of the message. cvc5 fails
//! on too many children when the builder grows (`realloc`), which eikon
//! does not port; eikon fails when it makes the node.

use eikon::expr::VarNameAttr;
use eikon::{Kind, Node, NodeManager, Rational, SkolemFlags, TNode, TypeNode};

#[cfg(feature = "assertions")]
use crate::ASSERT_DEATH;
use crate::test_node::TestNode;

#[test]
fn mkNode_not() {
    let t = TestNode::SetUp();
    let x = t
        .d_skolemManager()
        .mkDummySkolem("x", &t.d_nodeManager.booleanType(), None);
    let n = t.d_nodeManager.mkNode(Kind::NOT, &x);
    assert_eq!(n.getNumChildren(), 1);
    assert_eq!(n.getKind(), Kind::NOT);
    assert_eq!(n[0], x);
}

#[test]
fn mkNode_binary() {
    let t = TestNode::SetUp();
    let x = t
        .d_skolemManager()
        .mkDummySkolem("x", &t.d_nodeManager.booleanType(), None);
    let y = t
        .d_skolemManager()
        .mkDummySkolem("y", &t.d_nodeManager.booleanType(), None);
    let n = t.d_nodeManager.mkNode(Kind::IMPLIES, (&x, &y));
    assert_eq!(n.getNumChildren(), 2);
    assert_eq!(n.getKind(), Kind::IMPLIES);
    assert_eq!(n[0], x);
    assert_eq!(n[1], y);
}

#[test]
fn mkNode_three_children() {
    let t = TestNode::SetUp();
    let x = t
        .d_skolemManager()
        .mkDummySkolem("x", &t.d_nodeManager.booleanType(), None);
    let y = t
        .d_skolemManager()
        .mkDummySkolem("y", &t.d_nodeManager.booleanType(), None);
    let z = t
        .d_skolemManager()
        .mkDummySkolem("z", &t.d_nodeManager.booleanType(), None);
    let n = t.d_nodeManager.mkNode(Kind::AND, (&x, &y, &z));
    assert_eq!(n.getNumChildren(), 3);
    assert_eq!(n.getKind(), Kind::AND);
    assert_eq!(n[0], x);
    assert_eq!(n[1], y);
    assert_eq!(n[2], z);
}

#[test]
fn mkNode_init_list() {
    let t = TestNode::SetUp();
    let x1 = t
        .d_skolemManager()
        .mkDummySkolem("x1", &t.d_nodeManager.booleanType(), None);
    let x2 = t
        .d_skolemManager()
        .mkDummySkolem("x2", &t.d_nodeManager.booleanType(), None);
    let x3 = t
        .d_skolemManager()
        .mkDummySkolem("x3", &t.d_nodeManager.booleanType(), None);
    let x4 = t
        .d_skolemManager()
        .mkDummySkolem("x4", &t.d_nodeManager.booleanType(), None);
    // Negate second argument to test the use of temporary nodes
    let n = t
        .d_nodeManager
        .mkNode(Kind::AND, (&x1, &x2.negate(), &x3, &x4));
    assert_eq!(n.getNumChildren(), 4);
    assert_eq!(n.getKind(), Kind::AND);
    assert_eq!(n[0], x1);
    assert_eq!(n[1], x2.negate());
    assert_eq!(n[2], x3);
    assert_eq!(n[3], x4);
}

#[test]
fn mkNode_vector_of_node() {
    let t = TestNode::SetUp();
    let x1 = t
        .d_skolemManager()
        .mkDummySkolem("x1", &t.d_nodeManager.booleanType(), None);
    let x2 = t
        .d_skolemManager()
        .mkDummySkolem("x2", &t.d_nodeManager.booleanType(), None);
    let x3 = t
        .d_skolemManager()
        .mkDummySkolem("x3", &t.d_nodeManager.booleanType(), None);
    let args: Vec<Node> = vec![x1, x2, x3];
    let n = t.d_nodeManager.mkNode(Kind::AND, &args);
    assert_eq!(n.getNumChildren(), args.len());
    assert_eq!(n.getKind(), Kind::AND);
    for i in 0..args.len() {
        assert_eq!(n[i], args[i]);
    }
}

#[test]
fn mkNode_vector_of_tnode() {
    let t = TestNode::SetUp();
    let x1 = t
        .d_skolemManager()
        .mkDummySkolem("x1", &t.d_nodeManager.booleanType(), None);
    let x2 = t
        .d_skolemManager()
        .mkDummySkolem("x2", &t.d_nodeManager.booleanType(), None);
    let x3 = t
        .d_skolemManager()
        .mkDummySkolem("x3", &t.d_nodeManager.booleanType(), None);
    let args: Vec<TNode> = vec![TNode::from(&x1), TNode::from(&x2), TNode::from(&x3)];
    let n = t.d_nodeManager.mkNode(Kind::AND, &args);
    assert_eq!(n.getNumChildren(), args.len());
    assert_eq!(n.getKind(), Kind::AND);
    for i in 0..args.len() {
        assert_eq!(n[i], args[i]);
    }
}

#[test]
fn mkSkolem_with_name() {
    let t = TestNode::SetUp();
    let x = t.d_skolemManager().mkDummySkolem(
        "x",
        &t.d_boolTypeNode,
        Some(SkolemFlags::SKOLEM_EXACT_NAME),
    );
    assert_eq!(x.getKind(), Kind::DUMMY_SKOLEM);
    assert_eq!(x.getNumChildren(), 0);
    assert_eq!(x.getAttribute(VarNameAttr), "x");
    // ASSERT_EQ(x.getType(), *d_boolTypeNode): getType waits for the type
    // checker.
}

#[test]
fn mkConst_bool() {
    let t = TestNode::SetUp();
    let tt = t.d_nodeManager.mkConst(&true);
    assert!(*tt.getConst::<bool>());
    let ff = t.d_nodeManager.mkConst(&false);
    assert!(!*ff.getConst::<bool>());
}

#[test]
fn mkConst_rational() {
    let t = TestNode::SetUp();
    let r = Rational::new_str("3/2", None);
    let n = t.d_nodeManager.mkConstReal(&r);
    assert_eq!(*n.getConst::<Rational>(), r);
}

#[test]
fn hasOperator() {
    assert!(NodeManager::hasOperator(Kind::AND));
    assert!(NodeManager::hasOperator(Kind::OR));
    assert!(NodeManager::hasOperator(Kind::NOT));
    assert!(NodeManager::hasOperator(Kind::APPLY_UF));
    assert!(!NodeManager::hasOperator(Kind::VARIABLE));
}

#[test]
fn booleanType() {
    let t = TestNode::SetUp();
    let tn = t.d_nodeManager.booleanType();
    let t2 = t.d_nodeManager.booleanType();
    let t3 = t.d_nodeManager.mkSort_name("T", None);
    assert!(tn.isBoolean());
    assert!(!tn.isFunction());
    assert!(!tn.isNull());
    assert!(!tn.isPredicate());
    assert!(!tn.isUninterpretedSort());
    assert_eq!(tn, t2);
    assert_ne!(tn, t3);

    let bt = tn.clone();
    assert_eq!(bt, tn);
}

#[test]
fn mkFunctionType_bool_to_bool() {
    let t = TestNode::SetUp();
    let booleanType = t.d_nodeManager.booleanType();
    let tn = t.d_nodeManager.mkFunctionType(&booleanType, &booleanType);
    let t2 = t.d_nodeManager.mkFunctionType(&booleanType, &booleanType);

    assert!(!tn.isBoolean());
    assert!(tn.isFunction());
    assert!(!tn.isNull());
    assert!(tn.isPredicate());
    assert!(!tn.isUninterpretedSort());

    assert_eq!(tn, t2);

    let ft = tn.clone();
    assert_eq!(ft, tn);
    assert_eq!(ft.getArgTypes().len(), 1);
    assert_eq!(ft.getArgTypes()[0], booleanType);
    assert_eq!(ft.getRangeType(), booleanType);
}

#[test]
fn mkFunctionType_vector_args_with_return_type() {
    let t = TestNode::SetUp();
    let a = t.d_nodeManager.mkSort();
    let b = t.d_nodeManager.mkSort();
    let c = t.d_nodeManager.mkSort();

    let argTypes: Vec<TypeNode> = vec![a.clone(), b.clone()];

    let tn = t.d_nodeManager.mkFunctionType_args(&argTypes, &c);
    let t2 = t.d_nodeManager.mkFunctionType_args(&argTypes, &c);

    assert!(!tn.isBoolean());
    assert!(tn.isFunction());
    assert!(!tn.isNull());
    assert!(!tn.isPredicate());
    assert!(!tn.isUninterpretedSort());

    assert_eq!(tn, t2);

    let ft = tn.clone();
    assert_eq!(ft, tn);
    assert_eq!(ft.getArgTypes().len(), argTypes.len());
    assert_eq!(ft.getArgTypes()[0], a);
    assert_eq!(ft.getArgTypes()[1], b);
    assert_eq!(ft.getRangeType(), c);
}

#[test]
fn mkFunctionType_vector_of_arguments() {
    let t = TestNode::SetUp();
    let a = t.d_nodeManager.mkSort();
    let b = t.d_nodeManager.mkSort();
    let c = t.d_nodeManager.mkSort();

    let types: Vec<TypeNode> = vec![a.clone(), b.clone(), c.clone()];

    let tn = t.d_nodeManager.mkFunctionType_sorts(&types);
    let t2 = t.d_nodeManager.mkFunctionType_sorts(&types);

    assert!(!tn.isBoolean());
    assert!(tn.isFunction());
    assert!(!tn.isNull());
    assert!(!tn.isPredicate());
    assert!(!tn.isUninterpretedSort());

    assert_eq!(tn, t2);

    let ft = tn.clone();
    assert_eq!(ft, tn);
    assert_eq!(ft.getArgTypes().len(), types.len() - 1);
    assert_eq!(ft.getArgTypes()[0], a);
    assert_eq!(ft.getArgTypes()[1], b);
    assert_eq!(ft.getRangeType(), c);
}

#[test]
fn mkPredicateType() {
    let t = TestNode::SetUp();
    let a = t.d_nodeManager.mkSort_name("a", None);
    let b = t.d_nodeManager.mkSort_name("b", None);
    let c = t.d_nodeManager.mkSort_name("c", None);
    let booleanType = t.d_nodeManager.booleanType();

    let argTypes: Vec<TypeNode> = vec![a.clone(), b.clone(), c.clone()];

    let tn = t.d_nodeManager.mkPredicateType(&argTypes);
    let t2 = t.d_nodeManager.mkPredicateType(&argTypes);

    assert!(!tn.isBoolean());
    assert!(tn.isFunction());
    assert!(!tn.isNull());
    assert!(tn.isPredicate());
    assert!(!tn.isUninterpretedSort());

    assert_eq!(tn, t2);

    let ft = tn.clone();
    assert_eq!(ft, tn);
    assert_eq!(ft.getArgTypes().len(), argTypes.len());
    assert_eq!(ft.getArgTypes()[0], a);
    assert_eq!(ft.getArgTypes()[1], b);
    assert_eq!(ft.getArgTypes()[2], c);
    assert_eq!(ft.getRangeType(), booleanType);
}

/* This test is only valid if assertions are enabled. */
#[test]
fn mkNode_too_few_children() {
    #[cfg(feature = "assertions")]
    {
        let t = TestNode::SetUp();
        let x = t
            .d_skolemManager()
            .mkDummySkolem("x", &t.d_nodeManager.booleanType(), None);
        ASSERT_DEATH!(
            1,
            t.d_nodeManager.mkNode(Kind::AND, &x),
            "must have at least 2 children"
        );
    }
}

/* This test is only valid if assertions are enabled. */
#[test]
fn mkNode_too_many_children() {
    #[cfg(feature = "assertions")]
    {
        let t = TestNode::SetUp();
        let mut vars: Vec<Node> = Vec::new();
        let max = eikon::kind::metakind::getMaxArityForKind(Kind::AND) as usize;
        let boolType = t.d_nodeManager.booleanType();
        let skolem_i = t.d_skolemManager().mkDummySkolem("i", &boolType, None);
        let skolem_j = t.d_skolemManager().mkDummySkolem("j", &boolType, None);
        let andNode = skolem_i.andNode(&skolem_j);
        let orNode = skolem_i.orNode(&skolem_j);
        ASSERT_DEATH!(
            1,
            {
                while vars.len() <= max {
                    vars.push(andNode.clone());
                    vars.push(skolem_j.clone());
                    vars.push(orNode.clone());
                }
                t.d_nodeManager.mkNode(Kind::AND, &vars)
            },
            "must have at most"
        );
    }
}
