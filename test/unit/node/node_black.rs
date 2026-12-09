//! Port of test/unit/node/node_black.cpp.
//!
//! - The fixture's SolverEngine, which cvc5 makes only to set the output
//!   language, is not ported (smt/solver_engine). The tests that print
//!   call the options' setter, as its `setOption("output-language", "ast")`
//!   does, on options of their own (`OutputLanguageAst`), and restore the
//!   default output language that it sets when they end, since the default
//!   is the thread's. The fixture's helpers are functions that take it.
//! - The death tests expect `Assert` to fire, so they run only with the
//!   `assertions` feature (cvc5 builds its unit tests only with assertions
//!   on). The text they look for is that of the condition as eikon writes
//!   it: "(i as usize) < self.d_children.len()" for cvc5's "unsigned(i) <
//!   d_nchildren", and the message "with rc == 0" where cvc5 looks for the
//!   condition "d_nv->d_rc > 0".
//! - eikon indexes nodes with `usize`, so cvc5's `n[-1]` is `n[usize::MAX]`,
//!   which NodeValue's `getChild(int)` receives as -1.
//! - eikon's iterators are Rust's: `*i++` is `i.next().unwrap()`, and
//!   `i == n.end()` is `i.next().is_none()`. `begin(k)` is `begin_kind(k)`.
//! - `getNumChildren` draws its sizes from a fixed linear congruential
//!   generator rather than C's `rand()` after `srand(0)`; any size from 2 to
//!   1001 tests the same thing.
//! - Not yet ported: the assertions of `isConst` on `STORE`
//!   nodes, which wait for `ArrayStoreTypeRule::computeIsConst` (it needs
//!   the cardinalities of types, expr/type_properties).

use std::rc::Rc;

use eikon::base::ostream::stringstream;
use eikon::expr::dtype::DType;
use eikon::expr::dtype_cons::DTypeConstructor;
use eikon::options::{self, io_utils};
use eikon::{
    ArrayStoreAll, BitVector, Kind, Language, Node, NodeBuilder, NodeManager, Options, Rational,
    SkolemFlags, TNode, TypeNode, stream,
};

#[cfg(feature = "assertions")]
use crate::ASSERT_DEATH;
use crate::test_node::TestNode;

/** Returns N skolem nodes from 'nodeManager' with the same `type`. */
fn makeNSkolemNodes(nodeManager: &NodeManager, n: u32, r#type: TypeNode) -> Vec<Node> {
    let mut skolems = Vec::new();
    let sm = nodeManager.getSkolemManager();
    for _ in 0..n {
        skolems.push(sm.mkDummySkolem("skolem_", &r#type, None));
    }
    skolems
}

fn iff(a: bool, b: bool) -> bool {
    (a && b) || ((!a) && (!b))
}

fn testNaryExpForSize(t: &TestNode, k: Kind, n: u32) {
    let mut nbz = NodeBuilder::new(&t.d_nodeManager, Some(k));
    let trueNode = t.d_nodeManager.mkConst(&true);
    for _ in 0..n {
        nbz <<= &trueNode;
    }
    let result = Node::from(nbz);
    assert_eq!(n as usize, result.getNumChildren());
}

#[test]
fn null() {
    let _t = TestNode::SetUp();
    Node::null();
}

#[test]
fn is_null() {
    let _t = TestNode::SetUp();
    let a = Node::null();
    assert!(a.isNull());

    let b = Node::default();
    assert!(b.isNull());

    let c = b.clone();
    assert!(c.isNull());
}

#[test]
fn copy_ctor() {
    let _t = TestNode::SetUp();
    let _e = Node::null().clone();
}

#[test]
fn dtor() {
    let _t = TestNode::SetUp();
    /* No access to internals? Only test that this is crash free. */
    let n = Box::new(Node::default());
    drop(n);
}

/* operator== */
#[test]
fn operator_equals() {
    let t = TestNode::SetUp();
    let (a, b, c);

    b = t
        .d_skolemManager()
        .mkDummySkolem("b", &t.d_nodeManager.booleanType(), None);

    a = b.clone();
    c = a.clone();

    let d = t
        .d_skolemManager()
        .mkDummySkolem("d", &t.d_nodeManager.booleanType(), None);

    assert!(a == a);
    assert!(a == b);
    assert!(a == c);

    assert!(b == a);
    assert!(b == b);
    assert!(b == c);

    assert!(c == a);
    assert!(c == b);
    assert!(c == c);

    assert!(d == d);

    assert!(d != a);
    assert!(d != b);
    assert!(d != c);

    assert!(a != d);
    assert!(b != d);
    assert!(c != d);
}

/* operator!= */
#[test]
#[allow(clippy::nonminimal_bool)]
fn operator_not_equals() {
    let t = TestNode::SetUp();
    let (a, b, c);

    b = t
        .d_skolemManager()
        .mkDummySkolem("b", &t.d_nodeManager.booleanType(), None);

    a = b.clone();
    c = a.clone();

    let d = t
        .d_skolemManager()
        .mkDummySkolem("d", &t.d_nodeManager.booleanType(), None);

    /*structed assuming operator == works */
    assert!(iff(a != a, !(a == a)));
    assert!(iff(a != b, !(a == b)));
    assert!(iff(a != c, !(a == c)));

    assert!(iff(b != a, !(b == a)));
    assert!(iff(b != b, !(b == b)));
    assert!(iff(b != c, !(b == c)));

    assert!(iff(c != a, !(c == a)));
    assert!(iff(c != b, !(c == b)));
    assert!(iff(c != c, !(c == c)));

    assert!(!(d != d));

    assert!(d != a);
    assert!(d != b);
    assert!(d != c);
}

/* operator[] */
#[test]
fn operator_square() {
    let t = TestNode::SetUp();
    #[cfg(feature = "assertions")]
    {
        // Basic bounds check on a node w/out children
        ASSERT_DEATH!(
            1,
            {
                let _ = &Node::null()[usize::MAX];
            },
            "i >= 0 && (i as usize) < self.d_children.len()"
        );
        ASSERT_DEATH!(
            2,
            {
                let _ = &Node::null()[0];
            },
            "i >= 0 && (i as usize) < self.d_children.len()"
        );
    }

    // Basic access check
    let tb = t.d_nodeManager.mkConst(&true);
    let eb = t.d_nodeManager.mkConst(&false);
    let cnd = t.d_nodeManager.mkNode(Kind::XOR, (&tb, &eb));
    let ite = cnd.iteNode(&tb, &eb);

    assert_eq!(tb, cnd[0]);
    assert_eq!(eb, cnd[1]);

    assert_eq!(cnd, ite[0]);
    assert_eq!(tb, ite[1]);
    assert_eq!(eb, ite[2]);

    #[cfg(feature = "assertions")]
    {
        // Bounds check on a node with children
        ASSERT_DEATH!(
            3,
            {
                let _ = ite == ite[usize::MAX];
            },
            "i >= 0 && (i as usize) < self.d_children.len()"
        );
        ASSERT_DEATH!(
            4,
            {
                let _ = ite == ite[4];
            },
            "i >= 0 && (i as usize) < self.d_children.len()"
        );
    }
}

/* operator= */
#[test]
fn operator_assign() {
    let t = TestNode::SetUp();
    let a;
    let mut b;
    let c = t.d_nodeManager.mkNode(
        Kind::NOT,
        t.d_skolemManager()
            .mkDummySkolem("c", &t.d_nodeManager.booleanType(), None),
    );

    b = c.clone();
    assert_eq!(b, c);

    b = c.clone();
    a = b.clone();

    assert_eq!(a, b);
    assert_eq!(a, c);
}

/* operator< */
#[test]
fn operator_less_than() {
    let t = TestNode::SetUp();
    // We don't have access to the ids so we can't test the implementation
    // in the black box tests.

    let a = t
        .d_skolemManager()
        .mkDummySkolem("a", &t.d_nodeManager.booleanType(), None);
    let b = t
        .d_skolemManager()
        .mkDummySkolem("b", &t.d_nodeManager.booleanType(), None);

    assert!(a < b || b < a);
    assert!(!(a < b && b < a));

    let c = t.d_nodeManager.mkNode(Kind::AND, (&a, &b));
    let d = t.d_nodeManager.mkNode(Kind::AND, (&a, &b));

    assert!(!(c < d));
    assert!(!(d < c));

    // simple test of descending descendant property
    let child = t.d_nodeManager.mkConst(&true);
    let parent = t.d_nodeManager.mkNode(Kind::NOT, &child);

    assert!(child < parent);

    // slightly less simple test of DD property
    let mut chain: Vec<Node> = Vec::new();
    const N: usize = 500;
    let mut curr = t.d_nodeManager.mkNode(Kind::OR, (&a, &b));
    chain.push(curr.clone());
    for _ in 0..N {
        curr = t.d_nodeManager.mkNode(Kind::AND, (&curr, &curr));
        chain.push(curr.clone());
    }

    for i in 0..N {
        for j in i + 1..N {
            let chain_i = &chain[i];
            let chain_j = &chain[j];
            assert!(chain_i < chain_j);
        }
    }
}

#[test]
fn eqNode() {
    let t = TestNode::SetUp();
    let ty = t.d_nodeManager.mkSort();
    let left = t.d_skolemManager().mkDummySkolem("left", &ty, None);
    let right = t.d_skolemManager().mkDummySkolem("right", &ty, None);
    let eq = left.eqNode(&right);

    assert_eq!(Kind::EQUAL, eq.getKind());
    assert_eq!(2, eq.getNumChildren());

    assert_eq!(eq[0], left);
    assert_eq!(eq[1], right);
}

#[test]
fn notNode() {
    let t = TestNode::SetUp();
    let child = t.d_nodeManager.mkConst(&true);
    let parent = child.notNode();

    assert_eq!(Kind::NOT, parent.getKind());
    assert_eq!(1, parent.getNumChildren());

    assert_eq!(parent[0], child);
}

#[test]
fn andNode() {
    let t = TestNode::SetUp();
    let left = t.d_nodeManager.mkConst(&true);
    let right = t
        .d_nodeManager
        .mkNode(Kind::NOT, t.d_nodeManager.mkConst(&false));
    let eq = left.andNode(&right);

    assert_eq!(Kind::AND, eq.getKind());
    assert_eq!(2, eq.getNumChildren());

    assert_eq!(*eq.begin().next().unwrap(), left);
    assert_eq!(*eq.begin().nth(1).unwrap(), right);
}

#[test]
fn orNode() {
    let t = TestNode::SetUp();
    let left = t.d_nodeManager.mkConst(&true);
    let right = t
        .d_nodeManager
        .mkNode(Kind::NOT, t.d_nodeManager.mkConst(&false));
    let eq = left.orNode(&right);

    assert_eq!(Kind::OR, eq.getKind());
    assert_eq!(2, eq.getNumChildren());

    assert_eq!(*eq.begin().next().unwrap(), left);
    assert_eq!(*eq.begin().nth(1).unwrap(), right);
}

#[test]
fn iteNode() {
    let t = TestNode::SetUp();
    let a = t
        .d_skolemManager()
        .mkDummySkolem("a", &t.d_nodeManager.booleanType(), None);
    let b = t
        .d_skolemManager()
        .mkDummySkolem("b", &t.d_nodeManager.booleanType(), None);

    let cnd = t.d_nodeManager.mkNode(Kind::OR, (&a, &b));
    let thenBranch = t.d_nodeManager.mkConst(&true);
    let elseBranch = t
        .d_nodeManager
        .mkNode(Kind::NOT, t.d_nodeManager.mkConst(&false));
    let ite = cnd.iteNode(&thenBranch, &elseBranch);

    assert_eq!(Kind::ITE, ite.getKind());
    assert_eq!(3, ite.getNumChildren());

    assert_eq!(*ite.begin().next().unwrap(), cnd);
    assert_eq!(*ite.begin().nth(1).unwrap(), thenBranch);
    assert_eq!(*ite.begin().nth(2).unwrap(), elseBranch);
}

#[test]
fn iffNode() {
    let t = TestNode::SetUp();
    let left = t.d_nodeManager.mkConst(&true);
    let right = t
        .d_nodeManager
        .mkNode(Kind::NOT, t.d_nodeManager.mkConst(&false));
    let eq = left.eqNode(&right);

    assert_eq!(Kind::EQUAL, eq.getKind());
    assert_eq!(2, eq.getNumChildren());

    assert_eq!(*eq.begin().next().unwrap(), left);
    assert_eq!(*eq.begin().nth(1).unwrap(), right);
}

#[test]
fn impNode() {
    let t = TestNode::SetUp();
    let left = t.d_nodeManager.mkConst(&true);
    let right = t
        .d_nodeManager
        .mkNode(Kind::NOT, t.d_nodeManager.mkConst(&false));
    let eq = left.impNode(&right);

    assert_eq!(Kind::IMPLIES, eq.getKind());
    assert_eq!(2, eq.getNumChildren());

    assert_eq!(*eq.begin().next().unwrap(), left);
    assert_eq!(*eq.begin().nth(1).unwrap(), right);
}

#[test]
fn xorNode() {
    let t = TestNode::SetUp();
    let left = t.d_nodeManager.mkConst(&true);
    let right = t
        .d_nodeManager
        .mkNode(Kind::NOT, t.d_nodeManager.mkConst(&false));
    let eq = left.xorNode(&right);

    assert_eq!(Kind::XOR, eq.getKind());
    assert_eq!(2, eq.getNumChildren());

    assert_eq!(*eq.begin().next().unwrap(), left);
    assert_eq!(*eq.begin().nth(1).unwrap(), right);
}

#[test]
fn getKind() {
    let t = TestNode::SetUp();
    let a = t
        .d_skolemManager()
        .mkDummySkolem("a", &t.d_nodeManager.booleanType(), None);
    let b = t
        .d_skolemManager()
        .mkDummySkolem("b", &t.d_nodeManager.booleanType(), None);

    let mut n = t.d_nodeManager.mkNode(Kind::NOT, &a);
    assert_eq!(Kind::NOT, n.getKind());

    n = t.d_nodeManager.mkNode(Kind::EQUAL, (&a, &b));
    assert_eq!(Kind::EQUAL, n.getKind());

    let x = t
        .d_skolemManager()
        .mkDummySkolem("x", &t.d_nodeManager.realType(), None);
    let y = t
        .d_skolemManager()
        .mkDummySkolem("y", &t.d_nodeManager.realType(), None);

    n = t.d_nodeManager.mkNode(Kind::ADD, (&x, &y));
    assert_eq!(Kind::ADD, n.getKind());

    n = t.d_nodeManager.mkNode(Kind::NEG, &x);
    assert_eq!(Kind::NEG, n.getKind());
}

#[test]
fn getOperator() {
    let t = TestNode::SetUp();
    let sort = t.d_nodeManager.mkSort_name("T", None);
    let booleanType = t.d_nodeManager.booleanType();
    let predType = t.d_nodeManager.mkFunctionType(&sort, &booleanType);

    let f = t.d_skolemManager().mkDummySkolem("f", &predType, None);
    let a = t.d_skolemManager().mkDummySkolem("a", &sort, None);
    let fa = t.d_nodeManager.mkNode(Kind::APPLY_UF, (&f, &a));

    assert!(fa.hasOperator());
    assert!(!f.hasOperator());
    assert!(!a.hasOperator());

    assert_eq!(fa.getNumChildren(), 1);
    assert_eq!(f.getNumChildren(), 0);
    assert_eq!(a.getNumChildren(), 0);

    assert_eq!(f, fa.getOperator());
    #[cfg(feature = "assertions")]
    {
        ASSERT_DEATH!(1, f.getOperator(), "mk == metakind::PARAMETERIZED");
        ASSERT_DEATH!(2, a.getOperator(), "mk == metakind::PARAMETERIZED");
    }
}

#[test]
fn getNumChildren() {
    let t = TestNode::SetUp();
    let trueNode = t.d_nodeManager.mkConst(&true);

    assert_eq!(0, (Node::null()).getNumChildren());
    assert_eq!(1, trueNode.notNode().getNumChildren());
    assert_eq!(2, trueNode.andNode(&trueNode).getNumChildren());

    // eikon: a fixed linear congruential generator for srand(0) and rand().
    let mut seed: u32 = 0;
    let mut rand = || {
        seed = seed.wrapping_mul(1103515245).wrapping_add(12345);
        (seed >> 16) & 0x7fff
    };
    for _ in 0..500 {
        let n = rand() % 1000 + 2;
        testNaryExpForSize(&t, Kind::AND, n);
    }

    #[cfg(feature = "assertions")]
    {
        ASSERT_DEATH!(
            1,
            testNaryExpForSize(&t, Kind::AND, 0),
            "getNumChildren() >= metakind::getMinArityForKind(self.getKind())"
        );
        ASSERT_DEATH!(
            2,
            testNaryExpForSize(&t, Kind::AND, 1),
            "getNumChildren() >= metakind::getMinArityForKind(self.getKind())"
        );
        ASSERT_DEATH!(
            3,
            testNaryExpForSize(&t, Kind::NOT, 0),
            "getNumChildren() >= metakind::getMinArityForKind(self.getKind())"
        );
        ASSERT_DEATH!(
            4,
            testNaryExpForSize(&t, Kind::NOT, 2),
            "getNumChildren() <= metakind::getMaxArityForKind(self.getKind())"
        );
    }
}

#[test]
fn iterator() {
    let t = TestNode::SetUp();
    let mut b = NodeBuilder::new(&t.d_nodeManager, None);
    let x = t
        .d_skolemManager()
        .mkDummySkolem("x", &t.d_nodeManager.booleanType(), None);
    let y = t
        .d_skolemManager()
        .mkDummySkolem("y", &t.d_nodeManager.booleanType(), None);
    let z = t
        .d_skolemManager()
        .mkDummySkolem("z", &t.d_nodeManager.booleanType(), None);
    let n = (&mut b << &x << &y << &z << Kind::AND).constructNode();

    {
        // iterator
        let mut i = n.begin();
        assert_eq!(*i.next().unwrap(), x);
        assert_eq!(*i.next().unwrap(), y);
        assert_eq!(*i.next().unwrap(), z);
        assert!(i.next().is_none());
    }

    {
        // same for const iterator
        let c: &Node = &n;
        let mut i = c.begin();
        assert_eq!(*i.next().unwrap(), x);
        assert_eq!(*i.next().unwrap(), y);
        assert_eq!(*i.next().unwrap(), z);
        assert!(i.next().is_none());
    }
}

#[test]
fn const_reverse_iterator() {
    let t = TestNode::SetUp();
    let mut b = NodeBuilder::new(&t.d_nodeManager, None);
    let x = t
        .d_skolemManager()
        .mkDummySkolem("x", &t.d_nodeManager.booleanType(), None);
    let y = t
        .d_skolemManager()
        .mkDummySkolem("y", &t.d_nodeManager.booleanType(), None);
    let z = t
        .d_skolemManager()
        .mkDummySkolem("z", &t.d_nodeManager.booleanType(), None);
    let n = (&mut b << &x << &y << &z << Kind::AND).constructNode();

    {
        // same for const iterator
        let c: &Node = &n;
        let mut i = c.rbegin();
        assert_eq!(*i.next().unwrap(), z);
        assert_eq!(*i.next().unwrap(), y);
        assert_eq!(*i.next().unwrap(), x);
        assert!(i.next().is_none());
    }
}

#[test]
fn kinded_iterator() {
    let t = TestNode::SetUp();
    let integerType = t.d_nodeManager.integerType();

    let x = t.d_skolemManager().mkDummySkolem("x", &integerType, None);
    let y = t.d_skolemManager().mkDummySkolem("y", &integerType, None);
    let z = t.d_skolemManager().mkDummySkolem("z", &integerType, None);
    let plus_x_y_z = t.d_nodeManager.mkNode(Kind::ADD, (&x, &y, &z));
    let _x_minus_y = t.d_nodeManager.mkNode(Kind::SUB, (&x, &y));

    {
        // iterator
        let mut i = plus_x_y_z.begin_kind(Kind::ADD);
        assert_eq!(*i.next().unwrap(), x);
        assert_eq!(*i.next().unwrap(), y);
        assert_eq!(*i.next().unwrap(), z);
        assert!(i.next().is_none());

        i = x.begin_kind(Kind::ADD);
        assert_eq!(*i.next().unwrap(), x);
        assert!(i.next().is_none());
    }
}

/// eikon: the default output language of the fixture's SolverEngine, the
/// AST, set while the value lives (above).
struct OutputLanguageAst(Language);

impl OutputLanguageAst {
    fn new() -> OutputLanguageAst {
        let previous = io_utils::getOutputLanguage(&mut stringstream::new());
        options::set(&mut Options::default(), "output-language", "ast");
        OutputLanguageAst(previous)
    }
}

impl Drop for OutputLanguageAst {
    fn drop(&mut self) {
        io_utils::setDefaultOutputLanguage(self.0);
    }
}

#[test]
fn toString() {
    let t = TestNode::SetUp();
    let _ast = OutputLanguageAst::new();
    let booleanType = t.d_nodeManager.booleanType();

    let exact = Some(SkolemFlags::SKOLEM_EXACT_NAME);
    let w = t.d_skolemManager().mkDummySkolem("w", &booleanType, exact);
    let x = t.d_skolemManager().mkDummySkolem("x", &booleanType, exact);
    let y = t.d_skolemManager().mkDummySkolem("y", &booleanType, exact);
    let z = t.d_skolemManager().mkDummySkolem("z", &booleanType, exact);
    let mut b = NodeBuilder::new(&t.d_nodeManager, None);
    let m = (&mut b << &w << &x << Kind::OR).constructNode();
    let mut b = NodeBuilder::new(&t.d_nodeManager, None);
    let n = (&mut b << &m << &y << &z << Kind::AND).constructNode();

    assert_eq!(n.toString(), "(AND (OR w x) y z)");
}

#[test]
fn toStream() {
    let t = TestNode::SetUp();
    let _ast = OutputLanguageAst::new();
    let booleanType = t.d_nodeManager.booleanType();

    let exact = Some(SkolemFlags::SKOLEM_EXACT_NAME);
    let w = t.d_skolemManager().mkDummySkolem("w", &booleanType, exact);
    let x = t.d_skolemManager().mkDummySkolem("x", &booleanType, exact);
    let y = t.d_skolemManager().mkDummySkolem("y", &booleanType, exact);
    let z = t.d_skolemManager().mkDummySkolem("z", &booleanType, exact);
    let mut b = NodeBuilder::new(&t.d_nodeManager, None);
    let m = (&mut b << &x << &y << Kind::OR).constructNode();
    let mut b = NodeBuilder::new(&t.d_nodeManager, None);
    let n = (&mut b << &w << &m << &z << Kind::AND).constructNode();
    let mut b = NodeBuilder::new(&t.d_nodeManager, None);
    let o = (&mut b << &n << &n << Kind::XOR).constructNode();

    let mut sstr = stringstream::new();
    io_utils::applyDagThresh(&mut sstr, 0);
    n.toStream(&mut sstr);
    assert_eq!(sstr.str(), "(AND w (OR x y) z)");

    sstr.str_string("");
    o.toStream(&mut sstr);
    assert_eq!(sstr.str(), "(XOR (AND w (OR x y) z) (AND w (OR x y) z))");

    sstr.str_string("");
    stream!(&mut sstr, n);
    assert_eq!(sstr.str(), "(AND w (OR x y) z)");

    sstr.str_string("");
    stream!(&mut sstr, o);
    assert_eq!(sstr.str(), "(XOR (AND w (OR x y) z) (AND w (OR x y) z))");

    sstr.str_string("");
    io_utils::applyNodeDepth(&mut sstr, -1);
    stream!(&mut sstr, n);
    assert_eq!(sstr.str(), "(AND w (OR x y) z)");

    sstr.str_string("");
    stream!(&mut sstr, o);
    assert_eq!(sstr.str(), "(XOR (AND w (OR x y) z) (AND w (OR x y) z))");

    sstr.str_string("");
    io_utils::applyNodeDepth(&mut sstr, 1);
    stream!(&mut sstr, n);
    assert_eq!(sstr.str(), "(AND w (OR (...) (...)) z)");

    sstr.str_string("");
    stream!(&mut sstr, o);
    assert_eq!(
        sstr.str(),
        "(XOR (AND (...) (...) (...)) (AND (...) (...) (...)))"
    );

    sstr.str_string("");
    io_utils::applyNodeDepth(&mut sstr, 2);
    stream!(&mut sstr, n);
    assert_eq!(sstr.str(), "(AND w (OR x y) z)");

    sstr.str_string("");
    stream!(&mut sstr, o);
    assert_eq!(
        sstr.str(),
        "(XOR (AND w (OR (...) (...)) z) (AND w (OR (...) (...)) z))"
    );

    sstr.str_string("");
    io_utils::applyNodeDepth(&mut sstr, 3);
    stream!(&mut sstr, n);
    assert_eq!(sstr.str(), "(AND w (OR x y) z)");

    sstr.str_string("");
    stream!(&mut sstr, o);
    assert_eq!(sstr.str(), "(XOR (AND w (OR x y) z) (AND w (OR x y) z))");
}

/// eikon: no counterpart in cvc5, whose `printAst` only traces use. A
/// variable prints its id, a constant its value, and an application its
/// children, one to a line, each indented one more; a kind prints with the
/// stream's printer (SMT-LIB's `+` for `ADD`).
#[test]
fn printAst() {
    let t = TestNode::SetUp();
    let nm = &t.d_nodeManager;
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let one = nm.mkConstInt(&Rational::from(1));
    let n = nm.mkNode(Kind::LT, (&nm.mkNode(Kind::ADD, (&x, &one)), &one));
    let mut sstr = stringstream::new();
    n.printAst(&mut sstr, Some(1));
    let id = x.getId();
    assert_eq!(
        sstr.str(),
        format!(
            " (<\n  (+\n   (BOUND_VARIABLE {id})\n   (CONST_INTEGER 1)\n  )\n  \
             (CONST_INTEGER 1)\n )"
        )
    );

    sstr.str_string("");
    nm.integerType().printAst(&mut sstr, None);
    assert_eq!(sstr.str(), "(TYPE_CONSTANT integer type)");
}

#[test]
fn dagifier() {
    let t = TestNode::SetUp();
    let _ast = OutputLanguageAst::new();
    let nm = &t.d_nodeManager;
    let intType = nm.integerType();
    let fnType = nm.mkFunctionType(&intType, &intType);

    let exact = Some(SkolemFlags::SKOLEM_EXACT_NAME);
    let x = t.d_skolemManager().mkDummySkolem("x", &intType, exact);
    let y = t.d_skolemManager().mkDummySkolem("y", &intType, exact);
    let f = t.d_skolemManager().mkDummySkolem("f", &fnType, exact);
    let g = t.d_skolemManager().mkDummySkolem("g", &fnType, exact);
    let fx = nm.mkNode(Kind::APPLY_UF, (&f, &x));
    let _fy = nm.mkNode(Kind::APPLY_UF, (&f, &y));
    let gx = nm.mkNode(Kind::APPLY_UF, (&g, &x));
    let gy = nm.mkNode(Kind::APPLY_UF, (&g, &y));
    let fgx = nm.mkNode(Kind::APPLY_UF, (&f, &gx));
    let ffx = nm.mkNode(Kind::APPLY_UF, (&f, &fx));
    let fffx = nm.mkNode(Kind::APPLY_UF, (&f, &ffx));
    let fffx_eq_x = nm.mkNode(Kind::EQUAL, (&fffx, &x));
    let fffx_eq_y = nm.mkNode(Kind::EQUAL, (&fffx, &y));
    let fx_eq_gx = nm.mkNode(Kind::EQUAL, (&fx, &gx));
    let x_eq_y = nm.mkNode(Kind::EQUAL, (&x, &y));
    let fgx_eq_gy = nm.mkNode(Kind::EQUAL, (&fgx, &gy));

    let n = nm.mkNode(
        Kind::OR,
        &[fffx_eq_x, fffx_eq_y, fx_eq_gx, x_eq_y, fgx_eq_gy][..],
    );

    let mut sstr = stringstream::new();
    io_utils::applyDagThresh(&mut sstr, 0);
    io_utils::applyOutputLanguage(&mut sstr, Language::LANG_SMTLIB_V2_6);
    stream!(&mut sstr, n); // never dagify
    assert_eq!(
        sstr.str(),
        "(or (= (f (f (f x))) x) (= (f (f (f x))) y) (= (f x) (g x)) (= x \
         y) (= (f (g x)) (g y)))"
    );
}

#[test]
fn for_each_over_nodes_as_node() {
    let t = TestNode::SetUp();
    let skolems = makeNSkolemNodes(&t.d_nodeManager, 3, t.d_nodeManager.integerType());
    let add = t.d_nodeManager.mkNode(Kind::ADD, &skolems);
    let mut children: Vec<Node> = Vec::new();
    for child in &add {
        children.push(Node::from(child));
    }
    assert!(children.len() == skolems.len() && children.iter().eq(skolems.iter()));
}

#[test]
fn for_each_over_nodes_as_tnode() {
    let t = TestNode::SetUp();
    let skolems = makeNSkolemNodes(&t.d_nodeManager, 3, t.d_nodeManager.integerType());
    let add = t.d_nodeManager.mkNode(Kind::ADD, &skolems);
    let mut children: Vec<TNode> = Vec::new();
    for child in &add {
        children.push(child.clone());
    }
    assert!(
        children.len() == skolems.len() && children.iter().zip(skolems.iter()).all(|(c, s)| c == s)
    );
}

#[test]
fn for_each_over_tnodes_as_node() {
    let t = TestNode::SetUp();
    let skolems = makeNSkolemNodes(&t.d_nodeManager, 3, t.d_nodeManager.integerType());
    let add_node = t.d_nodeManager.mkNode(Kind::ADD, &skolems);
    let add_tnode = TNode::from(&add_node);
    let mut children: Vec<Node> = Vec::new();
    for child in &add_tnode {
        children.push(Node::from(child));
    }
    assert!(children.len() == skolems.len() && children.iter().eq(skolems.iter()));
}

#[test]
fn for_each_over_tnodes_as_tnode() {
    let t = TestNode::SetUp();
    let skolems = makeNSkolemNodes(&t.d_nodeManager, 3, t.d_nodeManager.integerType());
    let add_node = t.d_nodeManager.mkNode(Kind::ADD, &skolems);
    let add_tnode = TNode::from(&add_node);
    let mut children: Vec<TNode> = Vec::new();
    for child in &add_tnode {
        children.push(child.clone());
    }
    assert!(
        children.len() == skolems.len() && children.iter().zip(skolems.iter()).all(|(c, s)| c == s)
    );
}

#[test]
fn isConst() {
    let t = TestNode::SetUp();
    let nm = &t.d_nodeManager;
    // more complicated "constants" exist in datatypes and arrays theories
    let list = DType::new("list");
    let consC = Rc::new(DTypeConstructor::new("cons", None));
    consC.addArg("car", &nm.integerType());
    consC.addArgSelf("cdr");
    list.addConstructor(consC);
    list.addConstructor(Rc::new(DTypeConstructor::new("nil", None)));
    let listType = nm.mkDatatypeType(&list);
    let dt = listType.getDType();
    let lcons = dt.getConstructors();
    let cons = lcons[0].getConstructor();
    let nil = lcons[1].getConstructor();
    let x = t
        .d_skolemManager()
        .mkDummySkolem("x", &nm.integerType(), None);
    let cons_x_nil = nm.mkNode(
        Kind::APPLY_CONSTRUCTOR,
        (&cons, &x, &nm.mkNode(Kind::APPLY_CONSTRUCTOR, &nil)),
    );
    let cons_1_nil = nm.mkNode(
        Kind::APPLY_CONSTRUCTOR,
        (
            &cons,
            &nm.mkConstInt(&Rational::from(1)),
            &nm.mkNode(Kind::APPLY_CONSTRUCTOR, &nil),
        ),
    );
    let cons_1_cons_2_nil = nm.mkNode(
        Kind::APPLY_CONSTRUCTOR,
        (
            &cons,
            &nm.mkConstInt(&Rational::from(1)),
            &nm.mkNode(
                Kind::APPLY_CONSTRUCTOR,
                (
                    &cons,
                    &nm.mkConstInt(&Rational::from(2)),
                    &nm.mkNode(Kind::APPLY_CONSTRUCTOR, &nil),
                ),
            ),
        ),
    );
    assert!(nm.mkNode(Kind::APPLY_CONSTRUCTOR, &nil).isConst());
    assert!(!cons_x_nil.isConst());
    assert!(cons_1_nil.isConst());
    assert!(cons_1_cons_2_nil.isConst());

    let arrType = NodeManager::mkArrayType(&nm.integerType(), &nm.integerType());
    let zero = nm.mkConstInt(&Rational::from(0));
    let storeAll = nm.mkConst(&ArrayStoreAll::new(&arrType, &zero));
    assert!(storeAll.isConst());

    // eikon: waits for ArrayStoreTypeRule::computeIsConst.
    // let one = nm.mkConstInt(&Rational::from(1));
    // let arr = nm.mkNode(Kind::STORE, (&storeAll, &zero, &zero));
    // assert!(!arr.isConst());
    // let arr = nm.mkNode(Kind::STORE, (&storeAll, &zero, &one));
    // assert!(arr.isConst());
    // let arr2 = nm.mkNode(Kind::STORE, (&arr, &one, &zero));
    // assert!(!arr2.isConst());
    // let arr2 = nm.mkNode(Kind::STORE, (&arr, &zero, &one));
    // assert!(!arr2.isConst());

    let arrType = NodeManager::mkArrayType(&nm.mkBitVectorType(1), &nm.mkBitVectorType(1));
    let zero = nm.mkConst(&BitVector::new(1, 0u32));
    let storeAll = nm.mkConst(&ArrayStoreAll::new(&arrType, &zero));
    assert!(storeAll.isConst());

    // eikon: waits for ArrayStoreTypeRule::computeIsConst.
    // let one = nm.mkConst(&BitVector::new(1, 1u32));
    // let arr = nm.mkNode(Kind::STORE, (&storeAll, &zero, &zero));
    // assert!(!arr.isConst());
    // let arr = nm.mkNode(Kind::STORE, (&storeAll, &zero, &one));
    // assert!(arr.isConst());
    // let arr2 = nm.mkNode(Kind::STORE, (&arr, &one, &zero));
    // assert!(!arr2.isConst());
    // let arr2 = nm.mkNode(Kind::STORE, (&arr, &one, &one));
    // assert!(!arr2.isConst());
    // let arr2 = nm.mkNode(Kind::STORE, (&arr, &zero, &one));
    // assert!(!arr2.isConst());
}

fn level0(nm: &NodeManager) -> Node {
    let sm = nm.getSkolemManager();
    let mut nb = NodeBuilder::new(nm, Some(Kind::AND));
    let x = sm.mkDummySkolem("x", &nm.booleanType(), None);
    nb <<= &x;
    nb <<= &x;
    nb.constructNode()
}

#[allow(dead_code)]
fn level1(nm: &NodeManager) -> TNode {
    TNode::from(&level0(nm))
}

/**
 * This is for demonstrating what a certain type of user error looks like.
 */
#[test]
fn node_tnode_usage() {
    let t = TestNode::SetUp();
    let n: Node = level0(&t.d_nodeManager);
    let _ = &n;
    // eikon: cvc5 assigns the node to n.
    #[cfg(feature = "assertions")]
    ASSERT_DEATH!(
        1,
        {
            let _n = Node::from(level1(&t.d_nodeManager));
        },
        "with rc == 0"
    );
}
