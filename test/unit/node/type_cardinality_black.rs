//! Port of test/unit/node/type_cardinality_black.cpp.
//!
//! `lessThan` leaves out cvc5's cases on floating-point, rounding-mode and
//! finite-field types, which safe mode excludes. A comparison with a number,
//! which C++ converts with `Cardinality(long)`, constructs the cardinality
//! explicitly. `d_nodeManager` names the fixture's node manager.

use eikon::{Cardinality, NodeManager, TypeNode};

use crate::test_node::TestNode;

#[test]
fn basics() {
    let t = TestNode::SetUp();
    let d_nodeManager = &t.d_nodeManager;
    assert_eq!(
        d_nodeManager
            .booleanType()
            .getCardinality()
            .compare(&Cardinality::new(2)),
        Cardinality::EQUAL
    );
    assert_eq!(
        d_nodeManager
            .integerType()
            .getCardinality()
            .compare(&Cardinality::INTEGERS),
        Cardinality::EQUAL
    );
    assert_eq!(
        d_nodeManager
            .realType()
            .getCardinality()
            .compare(&Cardinality::REALS),
        Cardinality::EQUAL
    );
}

#[test]
fn arrays() {
    let t = TestNode::SetUp();
    let d_nodeManager = &t.d_nodeManager;
    let intToInt: TypeNode =
        NodeManager::mkArrayType(&d_nodeManager.integerType(), &d_nodeManager.integerType());
    let realToReal: TypeNode =
        NodeManager::mkArrayType(&d_nodeManager.realType(), &d_nodeManager.realType());
    let realToInt: TypeNode =
        NodeManager::mkArrayType(&d_nodeManager.realType(), &d_nodeManager.integerType());
    let intToReal: TypeNode =
        NodeManager::mkArrayType(&d_nodeManager.integerType(), &d_nodeManager.realType());
    let intToBool: TypeNode =
        NodeManager::mkArrayType(&d_nodeManager.integerType(), &d_nodeManager.booleanType());
    let realToBool: TypeNode =
        NodeManager::mkArrayType(&d_nodeManager.realType(), &d_nodeManager.booleanType());
    let boolToReal: TypeNode =
        NodeManager::mkArrayType(&d_nodeManager.booleanType(), &d_nodeManager.realType());
    let boolToInt: TypeNode =
        NodeManager::mkArrayType(&d_nodeManager.booleanType(), &d_nodeManager.integerType());
    let boolToBool: TypeNode =
        NodeManager::mkArrayType(&d_nodeManager.booleanType(), &d_nodeManager.booleanType());

    assert_eq!(
        intToInt.getCardinality().compare(&Cardinality::REALS),
        Cardinality::EQUAL
    );
    assert_eq!(
        realToReal.getCardinality().compare(&Cardinality::REALS),
        Cardinality::GREATER
    );
    assert_eq!(
        realToInt.getCardinality().compare(&Cardinality::REALS),
        Cardinality::GREATER
    );
    assert_eq!(
        intToReal.getCardinality().compare(&Cardinality::REALS),
        Cardinality::EQUAL
    );
    assert_eq!(
        intToBool.getCardinality().compare(&Cardinality::REALS),
        Cardinality::EQUAL
    );
    assert_eq!(
        realToBool.getCardinality().compare(&Cardinality::REALS),
        Cardinality::GREATER
    );
    assert_eq!(
        boolToReal.getCardinality().compare(&Cardinality::REALS),
        Cardinality::EQUAL
    );
    assert_eq!(
        boolToInt.getCardinality().compare(&Cardinality::INTEGERS),
        Cardinality::EQUAL
    );
    assert_eq!(
        boolToBool.getCardinality().compare(&Cardinality::new(4)),
        Cardinality::EQUAL
    );
}

#[test]
fn unary_functions() {
    let t = TestNode::SetUp();
    let d_nodeManager = &t.d_nodeManager;
    let intToInt: TypeNode =
        d_nodeManager.mkFunctionType(&d_nodeManager.integerType(), &d_nodeManager.integerType());
    let realToReal: TypeNode =
        d_nodeManager.mkFunctionType(&d_nodeManager.realType(), &d_nodeManager.realType());
    let realToInt: TypeNode =
        d_nodeManager.mkFunctionType(&d_nodeManager.realType(), &d_nodeManager.integerType());
    let intToReal: TypeNode =
        d_nodeManager.mkFunctionType(&d_nodeManager.integerType(), &d_nodeManager.realType());
    let intToBool: TypeNode =
        d_nodeManager.mkFunctionType(&d_nodeManager.integerType(), &d_nodeManager.booleanType());
    let realToBool: TypeNode =
        d_nodeManager.mkFunctionType(&d_nodeManager.realType(), &d_nodeManager.booleanType());
    let boolToReal: TypeNode =
        d_nodeManager.mkFunctionType(&d_nodeManager.booleanType(), &d_nodeManager.realType());
    let boolToInt: TypeNode =
        d_nodeManager.mkFunctionType(&d_nodeManager.booleanType(), &d_nodeManager.integerType());
    let boolToBool: TypeNode =
        d_nodeManager.mkFunctionType(&d_nodeManager.booleanType(), &d_nodeManager.booleanType());

    assert_eq!(
        intToInt.getCardinality().compare(&Cardinality::REALS),
        Cardinality::EQUAL
    );
    assert_eq!(
        realToReal.getCardinality().compare(&Cardinality::REALS),
        Cardinality::GREATER
    );
    assert_eq!(
        realToInt.getCardinality().compare(&Cardinality::REALS),
        Cardinality::GREATER
    );
    assert_eq!(
        intToReal.getCardinality().compare(&Cardinality::REALS),
        Cardinality::EQUAL
    );
    assert_eq!(
        intToBool.getCardinality().compare(&Cardinality::REALS),
        Cardinality::EQUAL
    );
    assert_eq!(
        realToBool.getCardinality().compare(&Cardinality::REALS),
        Cardinality::GREATER
    );
    assert_eq!(
        boolToReal.getCardinality().compare(&Cardinality::REALS),
        Cardinality::EQUAL
    );
    assert_eq!(
        boolToInt.getCardinality().compare(&Cardinality::INTEGERS),
        Cardinality::EQUAL
    );
    assert_eq!(
        boolToBool.getCardinality().compare(&Cardinality::new(4)),
        Cardinality::EQUAL
    );
}

#[test]
// The vectors are filled as cvc5 fills them.
#[allow(clippy::vec_init_then_push)]
fn binary_functions() {
    let t = TestNode::SetUp();
    let d_nodeManager = &t.d_nodeManager;
    let mut boolbool: Vec<TypeNode> = Vec::new();
    boolbool.push(d_nodeManager.booleanType());
    boolbool.push(d_nodeManager.booleanType());
    let mut boolint: Vec<TypeNode> = Vec::new();
    boolint.push(d_nodeManager.booleanType());
    boolint.push(d_nodeManager.integerType());
    let mut intbool: Vec<TypeNode> = Vec::new();
    intbool.push(d_nodeManager.integerType());
    intbool.push(d_nodeManager.booleanType());
    let mut intint: Vec<TypeNode> = Vec::new();
    intint.push(d_nodeManager.integerType());
    intint.push(d_nodeManager.integerType());
    let mut intreal: Vec<TypeNode> = Vec::new();
    intreal.push(d_nodeManager.integerType());
    intreal.push(d_nodeManager.realType());
    let mut realint: Vec<TypeNode> = Vec::new();
    realint.push(d_nodeManager.realType());
    realint.push(d_nodeManager.integerType());
    let mut realreal: Vec<TypeNode> = Vec::new();
    realreal.push(d_nodeManager.realType());
    realreal.push(d_nodeManager.realType());
    let mut realbool: Vec<TypeNode> = Vec::new();
    realbool.push(d_nodeManager.realType());
    realbool.push(d_nodeManager.booleanType());
    let mut boolreal: Vec<TypeNode> = Vec::new();
    boolreal.push(d_nodeManager.booleanType());
    boolreal.push(d_nodeManager.realType());

    let boolboolToBool: TypeNode =
        d_nodeManager.mkFunctionType_args(&boolbool, &d_nodeManager.booleanType());
    let boolboolToInt: TypeNode =
        d_nodeManager.mkFunctionType_args(&boolbool, &d_nodeManager.integerType());
    let boolboolToReal: TypeNode =
        d_nodeManager.mkFunctionType_args(&boolbool, &d_nodeManager.realType());

    let boolintToBool: TypeNode =
        d_nodeManager.mkFunctionType_args(&boolint, &d_nodeManager.booleanType());
    let boolintToInt: TypeNode =
        d_nodeManager.mkFunctionType_args(&boolint, &d_nodeManager.integerType());
    let boolintToReal: TypeNode =
        d_nodeManager.mkFunctionType_args(&boolint, &d_nodeManager.realType());

    let intboolToBool: TypeNode =
        d_nodeManager.mkFunctionType_args(&intbool, &d_nodeManager.booleanType());
    let intboolToInt: TypeNode =
        d_nodeManager.mkFunctionType_args(&intbool, &d_nodeManager.integerType());
    let intboolToReal: TypeNode =
        d_nodeManager.mkFunctionType_args(&intbool, &d_nodeManager.realType());

    let intintToBool: TypeNode =
        d_nodeManager.mkFunctionType_args(&intint, &d_nodeManager.booleanType());
    let intintToInt: TypeNode =
        d_nodeManager.mkFunctionType_args(&intint, &d_nodeManager.integerType());
    let intintToReal: TypeNode =
        d_nodeManager.mkFunctionType_args(&intint, &d_nodeManager.realType());

    let intrealToBool: TypeNode =
        d_nodeManager.mkFunctionType_args(&intreal, &d_nodeManager.booleanType());
    let intrealToInt: TypeNode =
        d_nodeManager.mkFunctionType_args(&intreal, &d_nodeManager.integerType());
    let intrealToReal: TypeNode =
        d_nodeManager.mkFunctionType_args(&intreal, &d_nodeManager.realType());

    let realintToBool: TypeNode =
        d_nodeManager.mkFunctionType_args(&realint, &d_nodeManager.booleanType());
    let realintToInt: TypeNode =
        d_nodeManager.mkFunctionType_args(&realint, &d_nodeManager.integerType());
    let realintToReal: TypeNode =
        d_nodeManager.mkFunctionType_args(&realint, &d_nodeManager.realType());

    let realrealToBool: TypeNode =
        d_nodeManager.mkFunctionType_args(&realreal, &d_nodeManager.booleanType());
    let realrealToInt: TypeNode =
        d_nodeManager.mkFunctionType_args(&realreal, &d_nodeManager.integerType());
    let realrealToReal: TypeNode =
        d_nodeManager.mkFunctionType_args(&realreal, &d_nodeManager.realType());

    let realboolToBool: TypeNode =
        d_nodeManager.mkFunctionType_args(&realbool, &d_nodeManager.booleanType());
    let realboolToInt: TypeNode =
        d_nodeManager.mkFunctionType_args(&realbool, &d_nodeManager.integerType());
    let realboolToReal: TypeNode =
        d_nodeManager.mkFunctionType_args(&realbool, &d_nodeManager.realType());

    let boolrealToBool: TypeNode =
        d_nodeManager.mkFunctionType_args(&boolreal, &d_nodeManager.booleanType());
    let boolrealToInt: TypeNode =
        d_nodeManager.mkFunctionType_args(&boolreal, &d_nodeManager.integerType());
    let boolrealToReal: TypeNode =
        d_nodeManager.mkFunctionType_args(&boolreal, &d_nodeManager.realType());

    assert_eq!(
        boolboolToBool
            .getCardinality()
            .compare(&Cardinality::new(16)),
        Cardinality::EQUAL
    );
    assert_eq!(
        boolboolToInt
            .getCardinality()
            .compare(&Cardinality::INTEGERS),
        Cardinality::EQUAL
    );
    assert_eq!(
        boolboolToReal.getCardinality().compare(&Cardinality::REALS),
        Cardinality::EQUAL
    );

    assert_eq!(
        boolintToBool.getCardinality().compare(&Cardinality::REALS),
        Cardinality::EQUAL
    );
    assert_eq!(
        boolintToInt.getCardinality().compare(&Cardinality::REALS),
        Cardinality::EQUAL
    );
    assert_eq!(
        boolintToReal.getCardinality().compare(&Cardinality::REALS),
        Cardinality::EQUAL
    );

    assert_eq!(
        intboolToBool.getCardinality().compare(&Cardinality::REALS),
        Cardinality::EQUAL
    );
    assert_eq!(
        intboolToInt.getCardinality().compare(&Cardinality::REALS),
        Cardinality::EQUAL
    );
    assert_eq!(
        intboolToReal.getCardinality().compare(&Cardinality::REALS),
        Cardinality::EQUAL
    );

    assert_eq!(
        intintToBool.getCardinality().compare(&Cardinality::REALS),
        Cardinality::EQUAL
    );
    assert_eq!(
        intintToInt.getCardinality().compare(&Cardinality::REALS),
        Cardinality::EQUAL
    );
    assert_eq!(
        intintToReal.getCardinality().compare(&Cardinality::REALS),
        Cardinality::EQUAL
    );

    assert_eq!(
        intrealToBool.getCardinality().compare(&Cardinality::REALS),
        Cardinality::GREATER
    );
    assert_eq!(
        intrealToInt.getCardinality().compare(&Cardinality::REALS),
        Cardinality::GREATER
    );
    assert_eq!(
        intrealToReal.getCardinality().compare(&Cardinality::REALS),
        Cardinality::GREATER
    );

    assert_eq!(
        realintToBool.getCardinality().compare(&Cardinality::REALS),
        Cardinality::GREATER
    );
    assert_eq!(
        realintToInt.getCardinality().compare(&Cardinality::REALS),
        Cardinality::GREATER
    );
    assert_eq!(
        realintToReal.getCardinality().compare(&Cardinality::REALS),
        Cardinality::GREATER
    );

    assert_eq!(
        realrealToBool.getCardinality().compare(&Cardinality::REALS),
        Cardinality::GREATER
    );
    assert_eq!(
        realrealToInt.getCardinality().compare(&Cardinality::REALS),
        Cardinality::GREATER
    );
    assert_eq!(
        realrealToReal.getCardinality().compare(&Cardinality::REALS),
        Cardinality::GREATER
    );

    assert_eq!(
        realboolToBool.getCardinality().compare(&Cardinality::REALS),
        Cardinality::GREATER
    );
    assert_eq!(
        realboolToInt.getCardinality().compare(&Cardinality::REALS),
        Cardinality::GREATER
    );
    assert_eq!(
        realboolToReal.getCardinality().compare(&Cardinality::REALS),
        Cardinality::GREATER
    );

    assert_eq!(
        boolrealToBool.getCardinality().compare(&Cardinality::REALS),
        Cardinality::GREATER
    );
    assert_eq!(
        boolrealToInt.getCardinality().compare(&Cardinality::REALS),
        Cardinality::GREATER
    );
    assert_eq!(
        boolrealToReal.getCardinality().compare(&Cardinality::REALS),
        Cardinality::GREATER
    );
}

#[test]
// The vectors are filled as cvc5 fills them.
#[allow(clippy::vec_init_then_push)]
fn ternary_functions() {
    let t = TestNode::SetUp();
    let d_nodeManager = &t.d_nodeManager;
    let mut boolbool: Vec<TypeNode> = Vec::new();
    boolbool.push(d_nodeManager.booleanType());
    boolbool.push(d_nodeManager.booleanType());
    let mut boolboolbool: Vec<TypeNode> = boolbool.clone();
    boolboolbool.push(d_nodeManager.booleanType());

    let boolboolTuple: TypeNode = d_nodeManager.mkTupleType(&boolbool);
    let boolboolboolTuple: TypeNode = d_nodeManager.mkTupleType(&boolboolbool);

    let boolboolboolToBool: TypeNode =
        d_nodeManager.mkFunctionType_args(&boolboolbool, &d_nodeManager.booleanType());
    let boolboolToBoolbool: TypeNode = d_nodeManager.mkFunctionType_args(&boolbool, &boolboolTuple);
    let boolToBoolboolbool: TypeNode =
        d_nodeManager.mkFunctionType(&d_nodeManager.booleanType(), &boolboolboolTuple);

    assert_eq!(
        boolboolboolToBool
            .getCardinality()
            .compare(&Cardinality::new(/* 2 ^ 8 */ 1 << 8)),
        Cardinality::EQUAL
    );
    assert_eq!(
        boolboolToBoolbool
            .getCardinality()
            .compare(&Cardinality::new(/* 4 ^ 4 */ 4 * 4 * 4 * 4)),
        Cardinality::EQUAL
    );
    assert_eq!(
        boolToBoolboolbool
            .getCardinality()
            .compare(&Cardinality::new(/* 8 ^ 2 */ 8 * 8)),
        Cardinality::EQUAL
    );
}

#[test]
fn undefined_sorts() {
    let t = TestNode::SetUp();
    let d_nodeManager = &t.d_nodeManager;
    let foo: TypeNode = d_nodeManager.mkSort_name("foo", None);
    // We've currently assigned them a specific Beth number, which
    // isn't really correct, but...
    assert!(!foo.getCardinality().isFinite());
}

#[test]
fn bitvectors() {
    let t = TestNode::SetUp();
    let d_nodeManager = &t.d_nodeManager;
    assert_eq!(
        d_nodeManager
            .mkBitVectorType(0)
            .getCardinality()
            .compare(&Cardinality::new(0)),
        Cardinality::EQUAL
    );
    let mut lastCard = Cardinality::new(0);
    for i in 1..=65u32 {
        let card = Cardinality::new(2) ^ Cardinality::new(i as i64);
        let typeCard = d_nodeManager.mkBitVectorType(i).getCardinality();
        assert!(
            typeCard.compare(&lastCard) == Cardinality::GREATER
                || (typeCard.isLargeFinite() && lastCard.isLargeFinite())
        );
        assert!(typeCard.compare(&card) == Cardinality::EQUAL || typeCard.isLargeFinite());
        lastCard = typeCard;
    }
}

#[test]
fn lessThan() {
    let t = TestNode::SetUp();
    let d_nodeManager = &t.d_nodeManager;
    assert!(!d_nodeManager.booleanType().isCardinalityLessThan(2));
    assert!(d_nodeManager.booleanType().isCardinalityLessThan(3));
    assert!(!d_nodeManager.mkBitVectorType(1).isCardinalityLessThan(2));
    assert!(d_nodeManager.mkBitVectorType(1).isCardinalityLessThan(3));
    assert!(!d_nodeManager.mkBitVectorType(8).isCardinalityLessThan(256));
    assert!(d_nodeManager.mkBitVectorType(8).isCardinalityLessThan(257));
}
