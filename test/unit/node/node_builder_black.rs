//! Port of test/unit/node/node_builder_black.cpp.
//!
//! - The death tests expect `Assert` to fire, so they run only with the
//!   `assertions` feature. The text they look for is that of the condition
//!   as eikon writes it, which reaches the members through `self.`
//!   ("!self.isUsed()" for cvc5's "!isUsed()"). cvc5 prints the kind in its
//!   arity messages as the SMT-LIB name (`+`), through the printer, which is
//!   not ported, so those tests look for the rest of the message.
//! - cvc5's `Node n = nb;` (`operator Node()`) leaves the builder used but
//!   alive; eikon's `Node::from(nb)` consumes it. Where the test uses the
//!   builder afterwards, it calls `nb.constructNode()`, which is what
//!   `operator Node()` does.
//! - `arr[-1]` is `arr.getChild(-1)`, which cvc5's `operator[]` calls; eikon
//!   indexes with `usize`, as for Node.
//! - The fixture's members are the constant `d_specKind` and the function
//!   `push_back`, which takes the fixture.
//! - `getType` is not yet ported, so `leftist_building` does not check the
//!   types of the node it builds.

use eikon::{Kind, Node, NodeBuilder, Rational};

#[cfg(feature = "assertions")]
use crate::ASSERT_DEATH;
use crate::test_node::TestNode;

const K: u32 = 30;

/// `Kind d_specKind = Kind::AND;`
#[allow(non_upper_case_globals)]
const d_specKind: Kind = Kind::AND;

fn push_back(t: &TestNode, nb: &mut NodeBuilder, n: u32) {
    for _ in 0..n {
        *nb <<= &t.d_nodeManager.mkConst(&true);
    }
}

/** Tests just constructors. No modification is done to the node. */
#[test]
fn ctors() {
    let t = TestNode::SetUp();
    /* Default size tests. */
    let def = NodeBuilder::new(&t.d_nodeManager, None);
    assert_eq!(def.getKind(), Kind::UNDEFINED_KIND);
    #[cfg(feature = "assertions")]
    ASSERT_DEATH!(1, def.getNumChildren(), "getKind() != Kind::UNDEFINED_KIND");

    let spec = NodeBuilder::new(&t.d_nodeManager, Some(d_specKind));
    assert_eq!(spec.getKind(), d_specKind);
    assert_eq!(spec.getNumChildren(), 0);

    let from_nm = NodeBuilder::new(&t.d_nodeManager, None);
    assert_eq!(from_nm.getKind(), Kind::UNDEFINED_KIND);
    #[cfg(feature = "assertions")]
    ASSERT_DEATH!(
        2,
        from_nm.getNumChildren(),
        "getKind() != Kind::UNDEFINED_KIND"
    );

    let from_nm_kind = NodeBuilder::new(&t.d_nodeManager, Some(d_specKind));
    assert_eq!(from_nm_kind.getKind(), d_specKind);
    assert_eq!(from_nm_kind.getNumChildren(), 0);

    /* Copy constructors */
    let copy = def.clone();
    assert_eq!(copy.getKind(), Kind::UNDEFINED_KIND);
    #[cfg(feature = "assertions")]
    ASSERT_DEATH!(
        3,
        copy.getNumChildren(),
        "getKind() != Kind::UNDEFINED_KIND"
    );
}

#[test]
fn dtor() {
    let t = TestNode::SetUp();
    let _nb = Box::new(NodeBuilder::new(&t.d_nodeManager, None));
}

#[test]
fn getKind() {
    let t = TestNode::SetUp();
    let mut noKind = NodeBuilder::new(&t.d_nodeManager, None);
    assert_eq!(noKind.getKind(), Kind::UNDEFINED_KIND);

    let x = t
        .d_skolemManager()
        .mkDummySkolem("x", &t.d_intTypeNode, None);
    let _ = &mut noKind << &x << &x;
    assert_eq!(noKind.getKind(), Kind::UNDEFINED_KIND);

    noKind <<= Kind::ADD;
    assert_eq!(noKind.getKind(), Kind::ADD);

    let _n = noKind.constructNode();
    #[cfg(feature = "assertions")]
    ASSERT_DEATH!(1, noKind.getKind(), "!self.isUsed()");

    let mut spec = NodeBuilder::new(&t.d_nodeManager, Some(Kind::ADD));
    assert_eq!(spec.getKind(), Kind::ADD);
    let _ = &mut spec << &x << &x;
    assert_eq!(spec.getKind(), Kind::ADD);
}

#[test]
fn getNumChildren() {
    let t = TestNode::SetUp();
    let x = t
        .d_skolemManager()
        .mkDummySkolem("x", &t.d_intTypeNode, None);

    let mut nb = NodeBuilder::new(&t.d_nodeManager, None);
    #[cfg(feature = "assertions")]
    ASSERT_DEATH!(1, nb.getNumChildren(), "getKind() != Kind::UNDEFINED_KIND");

    let _ = &mut nb << Kind::ADD << &x << &x;
    assert_eq!(nb.getNumChildren(), 2);

    let _ = &mut nb << &x << &x;
    assert_eq!(nb.getNumChildren(), 4);

    nb.clear(None);
    #[cfg(feature = "assertions")]
    ASSERT_DEATH!(2, nb.getNumChildren(), "getKind() != Kind::UNDEFINED_KIND");

    nb.clear(Some(Kind::ADD));
    assert_eq!(nb.getNumChildren(), 0);

    let _ = &mut nb << &x << &x << &x;
    assert_eq!(nb.getNumChildren(), 3);

    let _ = &mut nb << &x << &x << &x;
    assert_eq!(nb.getNumChildren(), 6);

    #[cfg(feature = "assertions")]
    {
        ASSERT_DEATH!(3, nb <<= Kind::ADD, "getKind() == Kind::UNDEFINED_KIND");
        let _n = nb.constructNode();
        ASSERT_DEATH!(4, nb.getNumChildren(), "!self.isUsed()");
    }
}

#[test]
fn operator_square() {
    let t = TestNode::SetUp();
    let mut arr = NodeBuilder::new(&t.d_nodeManager, Some(d_specKind));

    let i_0 = t.d_nodeManager.mkConst(&false);
    let i_2 = t.d_nodeManager.mkConst(&true);
    let i_K = t.d_nodeManager.mkNode(Kind::NOT, &i_0);

    #[cfg(feature = "assertions")]
    {
        ASSERT_DEATH!(1, arr.getChild(-1), "index out of range");
        ASSERT_DEATH!(
            2,
            {
                let _ = &arr[0];
            },
            "index out of range"
        );
    }

    arr <<= &i_0;
    assert_eq!(arr[0], i_0);

    push_back(&t, &mut arr, 1);
    arr <<= &i_2;
    assert_eq!(arr[0], i_0);
    assert_eq!(arr[2], i_2);

    push_back(&t, &mut arr, K - 3);
    assert_eq!(arr[0], i_0);
    assert_eq!(arr[2], i_2);
    for i in 3..K as usize {
        assert_eq!(arr[i], t.d_nodeManager.mkConst(&true));
    }

    arr <<= &i_K;
    assert_eq!(arr[0], i_0);
    assert_eq!(arr[2], i_2);
    for i in 3..K as usize {
        assert_eq!(arr[i], t.d_nodeManager.mkConst(&true));
    }
    assert_eq!(arr[K as usize], i_K);

    #[cfg(feature = "assertions")]
    {
        let _n = arr.constructNode();
        ASSERT_DEATH!(
            3,
            {
                let _ = &arr[0];
            },
            "!self.isUsed()"
        );
    }
}

#[test]
fn clear() {
    let t = TestNode::SetUp();
    let mut nb = NodeBuilder::new(&t.d_nodeManager, None);
    assert_eq!(nb.getKind(), Kind::UNDEFINED_KIND);
    #[cfg(feature = "assertions")]
    ASSERT_DEATH!(1, nb.getNumChildren(), "getKind() != Kind::UNDEFINED_KIND");

    nb <<= d_specKind;
    push_back(&t, &mut nb, K);
    assert_eq!(nb.getKind(), d_specKind);
    assert_eq!(nb.getNumChildren(), K);

    nb.clear(None);
    assert_eq!(nb.getKind(), Kind::UNDEFINED_KIND);
    #[cfg(feature = "assertions")]
    ASSERT_DEATH!(2, nb.getNumChildren(), "getKind() != Kind::UNDEFINED_KIND");

    nb <<= d_specKind;
    push_back(&t, &mut nb, K);
    assert_eq!(nb.getKind(), d_specKind);
    assert_eq!(nb.getNumChildren(), K);

    nb.clear(Some(d_specKind));
    assert_eq!(nb.getKind(), d_specKind);
    assert_eq!(nb.getNumChildren(), 0);

    push_back(&t, &mut nb, K);
    nb.clear(None);
    assert_eq!(nb.getKind(), Kind::UNDEFINED_KIND);
    #[cfg(feature = "assertions")]
    ASSERT_DEATH!(3, nb.getNumChildren(), "getKind() != Kind::UNDEFINED_KIND");
}

#[test]
fn operator_stream_insertion_kind() {
    let t = TestNode::SetUp();
    #[cfg(feature = "assertions")]
    {
        let mut spec = NodeBuilder::new(&t.d_nodeManager, Some(d_specKind));
        ASSERT_DEATH!(
            1,
            spec <<= Kind::ADD,
            "can't redefine the Kind of a NodeBuilder"
        );
    }

    let mut noSpec = NodeBuilder::new(&t.d_nodeManager, None);
    noSpec <<= d_specKind;
    assert_eq!(noSpec.getKind(), d_specKind);

    let mut modified = NodeBuilder::new(&t.d_nodeManager, None);
    push_back(&t, &mut modified, K);
    modified <<= d_specKind;
    assert_eq!(modified.getKind(), d_specKind);

    let mut nb = NodeBuilder::new(&t.d_nodeManager, Some(d_specKind));
    let _ = &mut nb << &t.d_nodeManager.mkConst(&true) << &t.d_nodeManager.mkConst(&false);
    nb.clear(Some(Kind::ADD));

    #[cfg(feature = "assertions")]
    {
        ASSERT_DEATH!(2, nb.constructNode(), "must have at least 2 children");
        nb.clear(Some(Kind::ADD));
    }

    #[cfg(feature = "assertions")]
    ASSERT_DEATH!(
        3,
        nb <<= Kind::ADD,
        "can't redefine the Kind of a NodeBuilder"
    );

    let mut testRef = NodeBuilder::new(&t.d_nodeManager, None);
    assert_eq!((&mut testRef << d_specKind).getKind(), d_specKind);

    #[cfg(feature = "assertions")]
    {
        let mut testTwo = NodeBuilder::new(&t.d_nodeManager, None);
        ASSERT_DEATH!(
            4,
            {
                let _ = &mut testTwo << d_specKind << Kind::ADD;
            },
            "can't redefine the Kind of a NodeBuilder"
        );
    }

    let mut testMixOrder1 = NodeBuilder::new(&t.d_nodeManager, None);
    assert_eq!(
        (&mut testMixOrder1 << d_specKind << &t.d_nodeManager.mkConst(&true)).getKind(),
        d_specKind
    );
    let mut testMixOrder2 = NodeBuilder::new(&t.d_nodeManager, None);
    assert_eq!(
        (&mut testMixOrder2 << &t.d_nodeManager.mkConst(&true) << d_specKind).getKind(),
        d_specKind
    );
}

#[test]
fn operator_stream_insertion_node() {
    let t = TestNode::SetUp();
    let mut nb = NodeBuilder::new(&t.d_nodeManager, Some(d_specKind));
    assert_eq!(nb.getKind(), d_specKind);
    assert_eq!(nb.getNumChildren(), 0);
    push_back(&t, &mut nb, K);
    assert_eq!(nb.getKind(), d_specKind);
    assert_eq!(nb.getNumChildren(), K);

    #[cfg(feature = "assertions")]
    {
        let n = nb.constructNode();
        ASSERT_DEATH!(1, nb <<= &n, "!self.isUsed()");
    }

    let mut overflow = NodeBuilder::new(&t.d_nodeManager, Some(d_specKind));
    assert_eq!(overflow.getKind(), d_specKind);
    assert_eq!(overflow.getNumChildren(), 0);

    push_back(&t, &mut overflow, 5 * K + 1);
    assert_eq!(overflow.getKind(), d_specKind);
    assert_eq!(overflow.getNumChildren(), 5 * K + 1);
}

#[test]
fn append() {
    let fixture = TestNode::SetUp();
    let d_nodeManager = &fixture.d_nodeManager;
    let d_skolemManager = fixture.d_skolemManager();
    let x = d_skolemManager.mkDummySkolem("x", &fixture.d_boolTypeNode, None);
    let y = d_skolemManager.mkDummySkolem("y", &fixture.d_boolTypeNode, None);
    let z = d_skolemManager.mkDummySkolem("z", &fixture.d_boolTypeNode, None);
    let m = d_nodeManager.mkNode(Kind::AND, (&y, &z, &x));
    let n = d_nodeManager.mkNode(Kind::OR, (&d_nodeManager.mkNode(Kind::NOT, &x), &y, &z));
    let o = d_nodeManager.mkNode(Kind::XOR, (&y, &x));

    let r = d_skolemManager.mkDummySkolem("r", &fixture.d_realTypeNode, None);
    let s = d_skolemManager.mkDummySkolem("s", &fixture.d_realTypeNode, None);
    let t = d_skolemManager.mkDummySkolem("t", &fixture.d_realTypeNode, None);

    let p = d_nodeManager.mkNode(
        Kind::EQUAL,
        (
            &d_nodeManager.mkConst_kind(Kind::CONST_RATIONAL, &Rational::from(0)),
            &d_nodeManager.mkNode(Kind::ADD, (&r, &d_nodeManager.mkNode(Kind::NEG, &s), &t)),
        ),
    );
    let q = d_nodeManager.mkNode(Kind::AND, (&x, &z, &d_nodeManager.mkNode(Kind::NOT, &y)));

    #[cfg(feature = "assertions")]
    ASSERT_DEATH!(
        1,
        d_nodeManager.mkNode(Kind::XOR, (&y, &x, &x)),
        "must have at most 2 children"
    );

    let mut b = NodeBuilder::new(d_nodeManager, Some(d_specKind));

    /* test append(TNode) */
    b.append(&n).append(&o).append(&q);

    assert_eq!(b.getNumChildren(), 3);
    assert_eq!(b[0], n);
    assert_eq!(b[1], o);
    assert_eq!(b[2], q);

    let v: Vec<Node> = vec![m.clone(), p.clone(), q.clone()];

    /* test append(vector<Node>) */
    b.append(&v);

    assert_eq!(b.getNumChildren(), 6);
    assert_eq!(b[0], n);
    assert_eq!(b[1], o);
    assert_eq!(b[2], q);
    assert_eq!(b[3], m);
    assert_eq!(b[4], p);
    assert_eq!(b[5], q);

    /* test append(iterator, iterator) */
    b.append_iter(v.iter().rev());

    assert_eq!(b.getNumChildren(), 9);
    assert_eq!(b[0], n);
    assert_eq!(b[1], o);
    assert_eq!(b[2], q);
    assert_eq!(b[3], m);
    assert_eq!(b[4], p);
    assert_eq!(b[5], q);
    assert_eq!(b[6], q);
    assert_eq!(b[7], p);
    assert_eq!(b[8], m);
}

#[test]
fn operator_node_cast() {
    let t = TestNode::SetUp();
    let mut implicit = NodeBuilder::new(&t.d_nodeManager, Some(d_specKind));
    let mut explic = NodeBuilder::new(&t.d_nodeManager, Some(d_specKind));

    push_back(&t, &mut implicit, K);
    push_back(&t, &mut explic, K);

    let nimpl: Node = implicit.constructNode();
    let nexplicit = Node::from(explic);

    assert_eq!(nimpl.getKind(), d_specKind);
    assert_eq!(nimpl.getNumChildren(), K as usize);

    assert_eq!(nexplicit.getKind(), d_specKind);
    assert_eq!(nexplicit.getNumChildren(), K as usize);

    #[cfg(feature = "assertions")]
    ASSERT_DEATH!(1, implicit.constructNode(), "!self.isUsed()");
}

#[test]
fn leftist_building() {
    let t = TestNode::SetUp();
    let mut nb = NodeBuilder::new(&t.d_nodeManager, None);

    let a = t
        .d_skolemManager()
        .mkDummySkolem("a", &t.d_boolTypeNode, None);

    let b = t
        .d_skolemManager()
        .mkDummySkolem("b", &t.d_boolTypeNode, None);
    let c = t
        .d_skolemManager()
        .mkDummySkolem("c", &t.d_boolTypeNode, None);

    let d = t
        .d_skolemManager()
        .mkDummySkolem("d", &t.d_realTypeNode, None);
    let e = t
        .d_skolemManager()
        .mkDummySkolem("e", &t.d_realTypeNode, None);

    let _ = &mut nb
        << &a
        << Kind::NOT
        << &b
        << &c
        << Kind::OR
        << &c
        << &a
        << Kind::AND
        << &d
        << &e
        << Kind::ITE;

    let n = Node::from(nb);
    assert_eq!(n.getNumChildren(), 3);
    // eikon: getType is not yet ported.
    // assert_eq!(n.getType(), t.d_realTypeNode);
    // assert_eq!(n[0].getType(), t.d_boolTypeNode);
    // assert_eq!(n[1].getType(), t.d_realTypeNode);
    // assert_eq!(n[2].getType(), t.d_realTypeNode);

    let nota = t.d_nodeManager.mkNode(Kind::NOT, &a);
    let nota_or_b_or_c = t.d_nodeManager.mkNode(Kind::OR, (&nota, &b, &c));
    let n0 = t.d_nodeManager.mkNode(Kind::AND, (&nota_or_b_or_c, &c, &a));
    let nexpected = t.d_nodeManager.mkNode(Kind::ITE, (&n0, &d, &e));

    assert_eq!(nexpected, n);
}
