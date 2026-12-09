//! eikon: no counterpart in cvc5. The places where eikon's printers print
//! other than cvc5's on purpose, as docs/cvc5-changes.md suggests and
//! docs/porting.md ("What must match") lists; scripts/compare-nodes prints
//! none of them, since there the two differ.

use eikon::base::ostream::stringstream;
use eikon::options::io_utils;
use eikon::{Kind, Language, NodeManager, Rational, SkolemFlags, TNode, stream};

use crate::test_smt::TestSmt;

fn toSmt2(n: &TNode, depth: i64) -> std::string::String {
    let mut ss = stringstream::new();
    io_utils::applyNodeDepth(&mut ss, depth);
    io_utils::applyDagThresh(&mut ss, 0);
    io_utils::applyOutputLanguage(&mut ss, Language::LANG_SMTLIB_V2_6);
    stream!(&mut ss, n);
    ss.str()
}

/// "A binder at the depth limit is printed in full": eikon elides its
/// children, as those of any other term at the limit.
#[test]
fn binder_at_depth_limit() {
    let t = TestSmt::SetUp();
    let nm = &t.d_nodeManager;
    let intType = nm.integerType();
    let x = t
        .d_skolemManager()
        .mkDummySkolem("x", &intType, Some(SkolemFlags::SKOLEM_EXACT_NAME));
    let y = NodeManager::mkBoundVar("y", &intType);
    let one = nm.mkConstInt(&Rational::from(1));
    let body = nm.mkNode(Kind::LT, (&nm.mkNode(Kind::ADD, (&y, &one)), &x));
    let q = nm.mkNode(Kind::FORALL, (&nm.mkNode(Kind::BOUND_VAR_LIST, &y), &body));
    let n = nm.mkNode(Kind::NOT, &q);

    assert_eq!(toSmt2(&n, -1), "(not (forall ((y Int)) (< (+ y 1) x)))");
    assert_eq!(toSmt2(&n, 0), "(not (...))");
    // cvc5 prints (not (forall ((y Int)) (< (+ y 1) x)))
    assert_eq!(toSmt2(&n, 1), "(not (forall (...)))");
    assert_eq!(toSmt2(&n, 2), "(not (forall ((y Int)) (< (...))))");
}

/// "A shared selector of a tuple prints as that of its first component":
/// eikon prints the index of the component it selects.
#[test]
fn shared_selector_of_tuple() {
    let t = TestSmt::SetUp();
    let nm = &t.d_nodeManager;
    let tupleType = nm.mkTupleType(&[nm.integerType(), nm.booleanType()]);
    let tup =
        t.d_skolemManager()
            .mkDummySkolem("t", &tupleType, Some(SkolemFlags::SKOLEM_EXACT_NAME));
    let ctor = tupleType.getDType().index(0);
    let shared = ctor.getSharedSelector(&tupleType, 1);
    let own = ctor.index(1).getSelector();

    // cvc5 prints ((_ tuple.select 0) t) for the first
    assert_eq!(
        toSmt2(&nm.mkNode(Kind::APPLY_SELECTOR, (&shared, &tup)), -1),
        "((_ tuple.select 1) t)"
    );
    assert_eq!(
        toSmt2(&nm.mkNode(Kind::APPLY_SELECTOR, (&own, &tup)), -1),
        "((_ tuple.select 1) t)"
    );
}
