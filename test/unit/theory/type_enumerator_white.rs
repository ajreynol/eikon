//! Port of test/unit/theory/type_enumerator_white.cpp.
//!
//! White box testing of cvc5::theory::TypeEnumerator.
//!
//! These tests depend on the ordering that the TypeEnumerators use, so it's a
//! white-box test.
//!
//! eikon: `te = TypeEnumerator(realType)` is cvc5's `operator=`, which
//! deletes the enumerator and clones the new one; here the new one is moved
//! in, which makes the same nodes. The constructors of the datatypes are
//! copied out of the `Rc<DType>`, where cvc5 keeps a reference to the
//! vector.

use std::rc::Rc;

use eikon::expr::dtype::DType;
use eikon::expr::dtype_cons::DTypeConstructor;
use eikon::theory::{NoMoreValuesException, TypeEnumerator};
use eikon::util::hash::HashSet;
use eikon::{
    ArrayStoreAll, BitVector, Integer, Kind, Node, NodeManager, Rational, TypeNode,
    UninterpretedSortValue,
};

use crate::ASSERT_THROW;
use crate::test_smt::TestSmt;

/// `class TestTheoryWhiteTypeEnumerator : public TestSmt`
type TestTheoryWhiteTypeEnumerator = TestSmt;

#[test]
fn booleans() {
    let t = TestTheoryWhiteTypeEnumerator::SetUp();
    let d_nodeManager = &t.d_nodeManager;
    let mut te = TypeEnumerator::new(&d_nodeManager.booleanType(), None);
    assert!(!te.isFinished());
    assert_eq!(te.star(), d_nodeManager.mkConst(&false));
    assert!(!te.isFinished());
    assert_eq!(te.inc().star(), d_nodeManager.mkConst(&true));
    assert!(!te.isFinished());
    ASSERT_THROW!(te.inc().star(), NoMoreValuesException);
    assert!(te.isFinished());
    ASSERT_THROW!(te.inc().star(), NoMoreValuesException);
    assert!(te.isFinished());
    ASSERT_THROW!(te.inc().star(), NoMoreValuesException);
    assert!(te.isFinished());
}

#[test]
fn uf() {
    let t = TestTheoryWhiteTypeEnumerator::SetUp();
    let d_nodeManager = &t.d_nodeManager;
    let sort: TypeNode = d_nodeManager.mkSort_name("T", None);
    let sort2: TypeNode = d_nodeManager.mkSort_name("U", None);
    let mut te = TypeEnumerator::new(&sort, None);
    assert_eq!(
        te.star(),
        d_nodeManager.mkConst(&UninterpretedSortValue::new(&sort, &Integer::from(0)))
    );
    for i in 1..100u64 {
        assert_ne!(
            te.star(),
            d_nodeManager.mkConst(&UninterpretedSortValue::new(&sort, &Integer::from(i)))
        );
        assert_ne!(
            te.star(),
            d_nodeManager.mkConst(&UninterpretedSortValue::new(&sort2, &Integer::from(i)))
        );
        assert_eq!(
            te.inc().star(),
            d_nodeManager.mkConst(&UninterpretedSortValue::new(&sort, &Integer::from(i)))
        );
        assert_ne!(
            te.star(),
            d_nodeManager.mkConst(&UninterpretedSortValue::new(&sort, &Integer::from(i + 2)))
        );
    }
}

#[test]
fn arith() {
    let t = TestTheoryWhiteTypeEnumerator::SetUp();
    let d_nodeManager = &t.d_nodeManager;
    let mut te = TypeEnumerator::new(&d_nodeManager.integerType(), None);
    assert!(!te.isFinished());
    assert_eq!(te.star(), d_nodeManager.mkConstInt(&Rational::from(0)));
    for i in 1..=100i32 {
        assert!(!te.isFinished());
        assert_eq!(
            te.inc().star(),
            d_nodeManager.mkConstInt(&Rational::from(i))
        );
        assert!(!te.isFinished());
        assert_eq!(
            te.inc().star(),
            d_nodeManager.mkConstInt(&Rational::from(-i))
        );
    }
    assert!(!te.isFinished());

    te = TypeEnumerator::new(&d_nodeManager.realType(), None);
    let q = |n: i32, d: i32| d_nodeManager.mkConstReal(&Rational::new_frac(n, d));
    assert!(!te.isFinished());
    assert_eq!(te.star(), q(0, 1));
    assert_eq!(te.inc().star(), q(1, 1));
    assert_eq!(te.inc().star(), q(-1, 1));
    assert_eq!(te.inc().star(), q(2, 1));
    assert_eq!(te.inc().star(), q(-2, 1));
    assert_eq!(te.inc().star(), q(1, 2));
    assert_eq!(te.inc().star(), q(-1, 2));
    assert_eq!(te.inc().star(), q(3, 1));
    assert_eq!(te.inc().star(), q(-3, 1));
    assert_eq!(te.inc().star(), q(1, 3));
    assert!(!te.isFinished());
    assert_eq!(te.inc().star(), q(-1, 3));
    assert_eq!(te.inc().star(), q(4, 1));
    assert_eq!(te.inc().star(), q(-4, 1));
    assert_eq!(te.inc().star(), q(3, 2));
    assert_eq!(te.inc().star(), q(-3, 2));
    assert_eq!(te.inc().star(), q(2, 3));
    assert_eq!(te.inc().star(), q(-2, 3));
    assert_eq!(te.inc().star(), q(1, 4));
    assert_eq!(te.inc().star(), q(-1, 4));
    assert_eq!(te.inc().star(), q(5, 1));
    assert_eq!(te.inc().star(), q(-5, 1));
    assert!(!te.isFinished());
    assert_eq!(te.inc().star(), q(1, 5));
    assert_eq!(te.inc().star(), q(-1, 5));
    assert_eq!(te.inc().star(), q(6, 1));
    assert_eq!(te.inc().star(), q(-6, 1));
    assert_eq!(te.inc().star(), q(5, 2));
    assert_eq!(te.inc().star(), q(-5, 2));
    assert_eq!(te.inc().star(), q(4, 3));
    assert_eq!(te.inc().star(), q(-4, 3));
    assert_eq!(te.inc().star(), q(3, 4));
    assert_eq!(te.inc().star(), q(-3, 4));
    assert_eq!(te.inc().star(), q(2, 5));
    assert_eq!(te.inc().star(), q(-2, 5));
    assert_eq!(te.inc().star(), q(1, 6));
    assert!(!te.isFinished());
    assert_eq!(te.inc().star(), q(-1, 6));
    assert_eq!(te.inc().star(), q(7, 1));
    assert_eq!(te.inc().star(), q(-7, 1));
    assert_eq!(te.inc().star(), q(5, 3));
    assert_eq!(te.inc().star(), q(-5, 3));
    assert_eq!(te.inc().star(), q(3, 5));
    assert_eq!(te.inc().star(), q(-3, 5));
    assert_eq!(te.inc().star(), q(1, 7));
    assert_eq!(te.inc().star(), q(-1, 7));
    assert!(!te.isFinished());
}

#[test]
fn dtypes_finite() {
    let t = TestTheoryWhiteTypeEnumerator::SetUp();
    let d_nodeManager = &t.d_nodeManager;
    let dt = DType::new("Colors");
    dt.addConstructor(Rc::new(DTypeConstructor::new("red", None)));
    dt.addConstructor(Rc::new(DTypeConstructor::new("orange", None)));
    dt.addConstructor(Rc::new(DTypeConstructor::new("yellow", None)));
    dt.addConstructor(Rc::new(DTypeConstructor::new("green", None)));
    dt.addConstructor(Rc::new(DTypeConstructor::new("blue", None)));
    dt.addConstructor(Rc::new(DTypeConstructor::new("violet", None)));
    let datatype: TypeNode = d_nodeManager.mkDatatypeType(&dt);
    let dtcons: Vec<Rc<DTypeConstructor>> = datatype.getDType().getConstructors().clone();
    let mut te = TypeEnumerator::new(&datatype, None);
    assert_eq!(
        te.star(),
        d_nodeManager.mkNode(Kind::APPLY_CONSTRUCTOR, dtcons[0].getConstructor())
    );
    for c in &dtcons[1..6] {
        assert_eq!(
            te.inc().star(),
            d_nodeManager.mkNode(Kind::APPLY_CONSTRUCTOR, c.getConstructor())
        );
    }
    ASSERT_THROW!(te.inc().star(), NoMoreValuesException);
    ASSERT_THROW!(te.inc().star(), NoMoreValuesException);
    ASSERT_THROW!(te.inc().star(), NoMoreValuesException);
}

#[test]
fn dtypes_infinite() {
    let t = TestTheoryWhiteTypeEnumerator::SetUp();
    let d_nodeManager = &t.d_nodeManager;
    let colors = DType::new("Colors");
    colors.addConstructor(Rc::new(DTypeConstructor::new("red", None)));
    colors.addConstructor(Rc::new(DTypeConstructor::new("orange", None)));
    colors.addConstructor(Rc::new(DTypeConstructor::new("yellow", None)));
    colors.addConstructor(Rc::new(DTypeConstructor::new("green", None)));
    colors.addConstructor(Rc::new(DTypeConstructor::new("blue", None)));
    colors.addConstructor(Rc::new(DTypeConstructor::new("violet", None)));
    let colorsType: TypeNode = d_nodeManager.mkDatatypeType(&colors);
    let ctCons: Vec<Rc<DTypeConstructor>> = colorsType.getDType().getConstructors().clone();
    let listColors = DType::new("ListColors");
    let consC: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("cons", None));
    consC.addArg("car", &colorsType);
    consC.addArgSelf("cdr");
    listColors.addConstructor(consC);
    listColors.addConstructor(Rc::new(DTypeConstructor::new("nil", None)));
    let listColorsType: TypeNode = d_nodeManager.mkDatatypeType(&listColors);
    let lctCons: Vec<Rc<DTypeConstructor>> = listColorsType.getDType().getConstructors().clone();

    let mut te = TypeEnumerator::new(&listColorsType, None);
    assert!(!te.isFinished());
    let cons: Node = lctCons[0].getConstructor();
    let nil: Node = d_nodeManager.mkNode(Kind::APPLY_CONSTRUCTOR, lctCons[1].getConstructor());
    let red: Node = d_nodeManager.mkNode(Kind::APPLY_CONSTRUCTOR, ctCons[0].getConstructor());
    let orange: Node = d_nodeManager.mkNode(Kind::APPLY_CONSTRUCTOR, ctCons[1].getConstructor());
    let yellow: Node = d_nodeManager.mkNode(Kind::APPLY_CONSTRUCTOR, ctCons[2].getConstructor());
    let list = |c: &Node, l: &Node| d_nodeManager.mkNode(Kind::APPLY_CONSTRUCTOR, (&cons, c, l));
    assert_eq!(te.star(), nil);
    assert_eq!(te.inc().star(), list(&red, &nil));
    assert!(!te.isFinished());
    assert_eq!(te.inc().star(), list(&red, &list(&red, &nil)));
    assert!(!te.isFinished());
    assert_eq!(te.inc().star(), list(&orange, &nil));
    assert!(!te.isFinished());
    assert_eq!(te.inc().star(), list(&red, &list(&red, &list(&red, &nil))));
    assert!(!te.isFinished());
    assert_eq!(te.inc().star(), list(&orange, &list(&red, &nil)));
    assert!(!te.isFinished());
    assert_eq!(te.inc().star(), list(&yellow, &nil));
    assert!(!te.isFinished());
    assert_eq!(te.inc().star(), list(&red, &list(&orange, &nil)));
    assert!(!te.isFinished());
}

#[test]
fn arrays_infinite() {
    let t = TestTheoryWhiteTypeEnumerator::SetUp();
    let d_nodeManager = &t.d_nodeManager;
    let mut te = TypeEnumerator::new(
        &NodeManager::mkArrayType(&d_nodeManager.integerType(), &d_nodeManager.integerType()),
        None,
    );
    let mut elts: HashSet<Node> = HashSet::default();
    for _ in 0..1000u32 {
        assert!(!te.isFinished());
        let elt: Node = te.inc_post().star();
        // ensure no duplicates
        assert!(!elts.contains(&elt));
        elts.insert(elt);
    }
    assert!(!te.isFinished());

    // ensure that certain items were found
    let arrayType: TypeNode =
        NodeManager::mkArrayType(&d_nodeManager.integerType(), &d_nodeManager.integerType());
    let int = |i: i32| d_nodeManager.mkConstInt(&Rational::from(i));
    let all = |i: i32| d_nodeManager.mkConst(&ArrayStoreAll::new(&arrayType, &int(i)));
    let zeroes = all(0);
    let ones = all(1);
    let twos = all(2);
    let threes = all(3);
    let fours = all(4);
    let tens = all(10);
    let _ = zeroes;

    let zero = int(0);
    let one = int(1);
    let two = int(2);
    let three = int(3);
    let four = int(4);
    let five = int(5);
    let eleven = int(11);
    let store = |a: &Node, i: &Node, v: &Node| d_nodeManager.mkNode(Kind::STORE, (a, i, v));

    assert!(!elts.contains(&store(&ones, &zero, &zero)));

    // the arrays enumerator is currently not a fair enumerator -- when it is,
    // these should be flipped
    assert!(!elts.contains(&store(&tens, &four, &five)));
    assert!(!elts.contains(&store(
        &store(&store(&fours, &eleven, &two), &two, &one),
        &zero,
        &two
    )));
    assert!(!elts.contains(&threes));
    assert!(!elts.contains(&store(
        &store(
            &store(&store(&twos, &three, &zero), &two, &zero),
            &one,
            &zero
        ),
        &zero,
        &zero
    )));
}

#[test]
fn bv() {
    let t = TestTheoryWhiteTypeEnumerator::SetUp();
    let d_nodeManager = &t.d_nodeManager;
    let mut te = TypeEnumerator::new(&d_nodeManager.mkBitVectorType(3), None);
    assert_eq!(te.star(), d_nodeManager.mkConst(&BitVector::new(3, 0u32)));
    for i in 1..8u32 {
        assert_eq!(
            te.inc().star(),
            d_nodeManager.mkConst(&BitVector::new(3, i))
        );
    }
    ASSERT_THROW!(te.inc().star(), NoMoreValuesException);
    ASSERT_THROW!(te.inc().star(), NoMoreValuesException);
    ASSERT_THROW!(te.inc().star(), NoMoreValuesException);
}
