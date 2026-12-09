//! Port of test/unit/theory/theory_sets_type_enumerator_white.cpp.
//!
//! White box testing of the set type enumerator.
//!
//! Not yet ported: in `set_of_booleans`, the rewrite of the fourth set with
//! the solver's rewriter (`rr->rewrite(*++setEnumerator)`), which waits for
//! the rewriter and `SolverEngine`; the test checks the set the enumerator
//! gives.

use std::rc::Rc;

use eikon::expr::dtype::DType;
use eikon::expr::dtype_cons::DTypeConstructor;
use eikon::theory::sets::SetEnumerator;
use eikon::theory::{NoMoreValuesException, TypeEnumeratorInterface};
use eikon::{EmptySet, Kind, Node, TypeNode};

use crate::ASSERT_THROW;
use crate::test_smt::TestSmt;

/// `class TestTheoryWhiteSetsTypeEnumerator : public TestSmt`
type TestTheoryWhiteSetsTypeEnumerator = TestSmt;

fn addAndCheckUnique(n: Node, elems: &mut Vec<Node>) {
    assert!(n.isConst());
    assert!(!elems.contains(&n));
    elems.push(n);
}

#[test]
fn set_of_booleans() {
    let t = TestTheoryWhiteSetsTypeEnumerator::SetUp();
    let d_nodeManager = &t.d_nodeManager;
    let boolType: TypeNode = d_nodeManager.booleanType();
    let mut setEnumerator = SetEnumerator::new(&d_nodeManager.mkSetType(&boolType), None);
    assert!(!setEnumerator.isFinished());

    let mut elems: Vec<Node> = Vec::new();

    let actual0: Node = setEnumerator.star();
    addAndCheckUnique(actual0, &mut elems);
    assert!(!setEnumerator.isFinished());

    let actual1: Node = setEnumerator.inc().star();
    addAndCheckUnique(actual1, &mut elems);
    assert!(!setEnumerator.isFinished());

    let actual2: Node = setEnumerator.inc().star();
    addAndCheckUnique(actual2, &mut elems);
    assert!(!setEnumerator.isFinished());

    let actual3: Node = setEnumerator.inc().star();
    addAndCheckUnique(actual3, &mut elems);
    assert!(!setEnumerator.isFinished());

    ASSERT_THROW!(setEnumerator.inc().star(), NoMoreValuesException);
    assert!(setEnumerator.isFinished());
    ASSERT_THROW!(setEnumerator.inc().star(), NoMoreValuesException);
    assert!(setEnumerator.isFinished());
    ASSERT_THROW!(setEnumerator.inc().star(), NoMoreValuesException);
    assert!(setEnumerator.isFinished());
}

#[test]
fn set_of_UF() {
    let t = TestTheoryWhiteSetsTypeEnumerator::SetUp();
    let d_nodeManager = &t.d_nodeManager;
    let sort: TypeNode = d_nodeManager.mkSort_name("Atom", None);
    let mut setEnumerator = SetEnumerator::new(&d_nodeManager.mkSetType(&sort), None);

    let actual0: Node = setEnumerator.star();
    let expected0: Node = d_nodeManager.mkConst(&EmptySet::new(&d_nodeManager.mkSetType(&sort)));
    assert_eq!(expected0, actual0);
    assert!(!setEnumerator.isFinished());

    let mut elems: Vec<Node> = Vec::new();
    for _ in 0..7u32 {
        let actual: Node = setEnumerator.star();
        addAndCheckUnique(actual, &mut elems);
        assert!(!setEnumerator.isFinished());
        setEnumerator.inc();
    }
}

#[test]
fn set_of_finite_dataype() {
    let t = TestTheoryWhiteSetsTypeEnumerator::SetUp();
    let d_nodeManager = &t.d_nodeManager;
    let dt = DType::new("Colors");
    dt.addConstructor(Rc::new(DTypeConstructor::new("red", None)));
    dt.addConstructor(Rc::new(DTypeConstructor::new("green", None)));
    dt.addConstructor(Rc::new(DTypeConstructor::new("blue", None)));
    let datatype: TypeNode = d_nodeManager.mkDatatypeType(&dt);
    let dtcons: Vec<Rc<DTypeConstructor>> = datatype.getDType().getConstructors().clone();
    let mut setEnumerator = SetEnumerator::new(&d_nodeManager.mkSetType(&datatype), None);

    let _red: Node = d_nodeManager.mkNode(Kind::APPLY_CONSTRUCTOR, dtcons[0].getConstructor());

    let _green: Node = d_nodeManager.mkNode(Kind::APPLY_CONSTRUCTOR, dtcons[1].getConstructor());

    let _blue: Node = d_nodeManager.mkNode(Kind::APPLY_CONSTRUCTOR, dtcons[2].getConstructor());

    let mut elems: Vec<Node> = Vec::new();
    for _ in 0..8u32 {
        let actual: Node = setEnumerator.star();
        addAndCheckUnique(actual, &mut elems);
        assert!(!setEnumerator.isFinished());
        setEnumerator.inc();
    }

    ASSERT_THROW!(setEnumerator.inc().star(), NoMoreValuesException);
    assert!(setEnumerator.isFinished());
    ASSERT_THROW!(setEnumerator.inc().star(), NoMoreValuesException);
    assert!(setEnumerator.isFinished());
    ASSERT_THROW!(setEnumerator.inc().star(), NoMoreValuesException);
    assert!(setEnumerator.isFinished());
}

#[test]
fn bv() {
    let t = TestTheoryWhiteSetsTypeEnumerator::SetUp();
    let d_nodeManager = &t.d_nodeManager;
    let bitVector2: TypeNode = d_nodeManager.mkBitVectorType(2);
    let mut setEnumerator = SetEnumerator::new(&d_nodeManager.mkSetType(&bitVector2), None);

    let mut elems: Vec<Node> = Vec::new();
    for _ in 0..16u32 {
        let actual: Node = setEnumerator.star();
        addAndCheckUnique(actual, &mut elems);
        assert!(!setEnumerator.isFinished());
        setEnumerator.inc();
    }

    ASSERT_THROW!(setEnumerator.inc().star(), NoMoreValuesException);
    assert!(setEnumerator.isFinished());
    ASSERT_THROW!(setEnumerator.inc().star(), NoMoreValuesException);
    assert!(setEnumerator.isFinished());
    ASSERT_THROW!(setEnumerator.inc().star(), NoMoreValuesException);
    assert!(setEnumerator.isFinished());
}

/// eikon only: a copy of a set enumerator that has drawn elements continues
/// where the original is, where cvc5's copy returns the empty set from then
/// on (docs/cvc5-changes.md, "Copying a set enumerator loses the elements it
/// has seen").
#[test]
fn copy_continues() {
    let t = TestTheoryWhiteSetsTypeEnumerator::SetUp();
    let nm = &t.d_nodeManager;
    let mut original = eikon::theory::TypeEnumerator::new(&nm.mkSetType(&nm.booleanType()), None);
    original.inc();
    original.inc();
    let mut copy = original.clone();
    let mut n = 0;
    while !original.isFinished() {
        assert!(!copy.isFinished());
        assert!(original.star() == copy.star());
        original.inc();
        copy.inc();
        n += 1;
    }
    assert!(copy.isFinished());
    assert_eq!(n, 2);
}
