//! Port of test/unit/util/datatype_black.cpp.
//!
//! cvc5's fixture turns on the trace channels "datatypes" and "groundterms",
//! and the tests trace datatypes, types and terms. The safe build compiles
//! traces out (it does not define `CVC5_TRACING`), and eikon does not port
//! the trace channels or the printer yet, so the traces are left out; a
//! variable that only a trace reads is still made. `d_nodeManager` names the
//! fixture's node manager. A comparison with a number, which C++ converts
//! with `Cardinality(long)`, constructs the cardinality explicitly.
//!
//! `mutual_list_trees1` and `mutual_list_trees2` are ignored for now. Their
//! placeholders are uninterpreted sorts (`mkSort`), not unresolved datatypes,
//! so the ground term of `tree` is `leaf` applied to a ground term of the
//! sort `list`, which cvc5 makes with `SkolemManager::mkSkolemFunction`, not
//! yet ported.

use std::rc::Rc;

use eikon::expr::dtype::DType;
use eikon::expr::dtype_cons::DTypeConstructor;
use eikon::expr::node::TypeCheckingExceptionPrivate;
use eikon::{Cardinality, Kind, Node, NodeManager, Rational, TypeNode};

use crate::ASSERT_THROW;
use crate::test_smt::TestSmt;

/// `class TestUtilBlackDatatype : public TestSmt`, whose `SetUp` also turns
/// on the trace channels, which are left out (above).
type TestUtilBlackDatatype = TestSmt;

#[test]
// `apply` is read only by a trace.
#[allow(unused_variables)]
fn enumeration() {
    let t = TestUtilBlackDatatype::SetUp();
    let d_nodeManager = &t.d_nodeManager;
    let colors = DType::new("colors");

    let yellow: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("yellow", None));
    let blue: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("blue", None));
    let green: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("green", None));
    let red: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("red", None));

    colors.addConstructor(yellow);
    colors.addConstructor(blue);
    colors.addConstructor(green);
    colors.addConstructor(red);

    let colorsType: TypeNode = d_nodeManager.mkDatatypeType(&colors);

    let ctor: Node = colorsType.getDType().index(1).getConstructor();
    let apply: Node = d_nodeManager.mkNode(Kind::APPLY_CONSTRUCTOR, &ctor);

    assert!(!colorsType.getDType().isParametric());
    assert!(colorsType.getDType().isFinite_self(None));
    assert_eq!(
        colorsType
            .getDType()
            .getCardinality_self()
            .compare(&Cardinality::new(4)),
        Cardinality::EQUAL
    );
    assert_eq!(
        ctor.getType(None)
            .getCardinality()
            .compare(&Cardinality::new(1)),
        Cardinality::EQUAL
    );
    assert!(colorsType.getDType().isWellFounded());
    assert_eq!(
        NodeManager::mkGroundTerm(&colorsType).getType(None),
        colorsType
    );
}

#[test]
// `apply` is read only by a trace.
#[allow(unused_variables)]
fn nat() {
    let t = TestUtilBlackDatatype::SetUp();
    let d_nodeManager = &t.d_nodeManager;
    let nat = DType::new("nat");

    let succ: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("succ", None));
    succ.addArgSelf("pred");
    nat.addConstructor(succ);

    let zero: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("zero", None));
    nat.addConstructor(zero);

    let natType: TypeNode = d_nodeManager.mkDatatypeType(&nat);

    let ctor: Node = natType.getDType().index(1).getConstructor();
    let apply: Node = d_nodeManager.mkNode(Kind::APPLY_CONSTRUCTOR, &ctor);

    assert!(!natType.getDType().isParametric());
    assert!(!natType.getDType().isFinite_self(None));
    assert!(
        natType
            .getDType()
            .getCardinality_self()
            .compare(&Cardinality::INTEGERS)
            == Cardinality::EQUAL
    );
    assert!(natType.getDType().isWellFounded());
    assert!(NodeManager::mkGroundTerm(&natType).getType(None) == natType);
}

#[test]
fn tree() {
    let t = TestUtilBlackDatatype::SetUp();
    let d_nodeManager = &t.d_nodeManager;
    let tree = DType::new("tree");
    let integerType: TypeNode = d_nodeManager.integerType();

    let node: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("node", None));
    node.addArgSelf("left");
    node.addArgSelf("right");
    tree.addConstructor(node);

    let leaf: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("leaf", None));
    leaf.addArg("leaf", &integerType);
    tree.addConstructor(leaf);

    let treeType: TypeNode = d_nodeManager.mkDatatypeType(&tree);

    assert!(!treeType.getDType().isParametric());
    assert!(!treeType.getDType().isFinite_self(None));
    assert!(
        treeType
            .getDType()
            .getCardinality_self()
            .compare(&Cardinality::INTEGERS)
            == Cardinality::EQUAL
    );
    assert!(treeType.getDType().isWellFounded());
    assert!(NodeManager::mkGroundTerm(&treeType).getType(None) == treeType);
}

#[test]
fn list_int() {
    let t = TestUtilBlackDatatype::SetUp();
    let d_nodeManager = &t.d_nodeManager;
    let list = DType::new("list");
    let integerType: TypeNode = d_nodeManager.integerType();

    let cons: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("cons", None));
    cons.addArg("car", &integerType);
    cons.addArgSelf("cdr");
    list.addConstructor(cons);

    let nil: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("nil", None));
    list.addConstructor(nil);

    let listType: TypeNode = d_nodeManager.mkDatatypeType(&list);

    assert!(!listType.getDType().isParametric());
    assert!(!listType.getDType().isFinite_self(None));
    assert!(
        listType
            .getDType()
            .getCardinality_self()
            .compare(&Cardinality::INTEGERS)
            == Cardinality::EQUAL
    );
    assert!(listType.getDType().isWellFounded());
    assert!(NodeManager::mkGroundTerm(&listType).getType(None) == listType);
}

#[test]
fn list_real() {
    let t = TestUtilBlackDatatype::SetUp();
    let d_nodeManager = &t.d_nodeManager;
    let list = DType::new("list");
    let realType: TypeNode = d_nodeManager.realType();

    let cons: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("cons", None));
    cons.addArg("car", &realType);
    cons.addArgSelf("cdr");
    list.addConstructor(cons);

    let nil: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("nil", None));
    list.addConstructor(nil);

    let listType: TypeNode = d_nodeManager.mkDatatypeType(&list);

    assert!(!listType.getDType().isParametric());
    assert!(!listType.getDType().isFinite_self(None));
    assert!(
        listType
            .getDType()
            .getCardinality_self()
            .compare(&Cardinality::REALS)
            == Cardinality::EQUAL
    );
    assert!(listType.getDType().isWellFounded());
    assert!(NodeManager::mkGroundTerm(&listType).getType(None) == listType);
}

#[test]
fn list_boolean() {
    let t = TestUtilBlackDatatype::SetUp();
    let d_nodeManager = &t.d_nodeManager;
    let list = DType::new("list");
    let booleanType: TypeNode = d_nodeManager.booleanType();

    let cons: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("cons", None));
    cons.addArg("car", &booleanType);
    cons.addArgSelf("cdr");
    list.addConstructor(cons);

    let nil: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("nil", None));
    list.addConstructor(nil);

    let listType: TypeNode = d_nodeManager.mkDatatypeType(&list);

    assert!(!listType.getDType().isFinite_self(None));
    assert!(
        listType
            .getDType()
            .getCardinality_self()
            .compare(&Cardinality::INTEGERS)
            == Cardinality::EQUAL
    );
    assert!(listType.getDType().isWellFounded());
    assert!(NodeManager::mkGroundTerm(&listType).getType(None) == listType);
}

#[test]
// `uterm` is made and not read, as in cvc5.
#[allow(unused_variables)]
fn listIntUpdate() {
    let t = TestUtilBlackDatatype::SetUp();
    let d_nodeManager = &t.d_nodeManager;
    let list = DType::new("list");
    let integerType: TypeNode = d_nodeManager.integerType();

    let cons: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("cons", None));
    cons.addArg("car", &integerType);
    cons.addArgSelf("cdr");
    list.addConstructor(cons);

    let nil: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("nil", None));
    list.addConstructor(nil);

    let listType: TypeNode = d_nodeManager.mkDatatypeType(&list);
    let ldt = listType.getDType();
    let updater: Node = ldt.index(0).index(0).getUpdater();
    let gt: Node = NodeManager::mkGroundTerm(&listType);
    let zero: Node = d_nodeManager.mkConstInt(&Rational::from(0));
    let truen: Node = d_nodeManager.mkConst(&true);
    // construct an update term
    let uterm: Node = d_nodeManager.mkNode(Kind::APPLY_UPDATER, (&updater, &gt, &zero));
    // construct a non well-formed update term
    ASSERT_THROW!(
        d_nodeManager
            .mkNode(Kind::APPLY_UPDATER, (&updater, &gt, &truen))
            .getType(Some(true)),
        TypeCheckingExceptionPrivate
    );
}

#[test]
#[ignore = "waits for SkolemManager::mkSkolemFunction"]
// The vectors are filled as cvc5 fills them.
#[allow(clippy::vec_init_then_push)]
fn mutual_list_trees1() {
    let t = TestUtilBlackDatatype::SetUp();
    let d_nodeManager = &t.d_nodeManager;
    /* Create two mutual datatypes corresponding to this definition
     * block:
     *
     *   DATATYPE
     *     tree = node(left: tree, right: tree) | leaf(list),
     *     list = cons(car: tree, cdr: list) | nil
     *   END;
     */
    let unresList: TypeNode = d_nodeManager.mkSort_name("list", None);
    let unresTree: TypeNode = d_nodeManager.mkSort_name("tree", None);

    let tree = DType::new("tree");
    let node: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("node", None));
    node.addArgSelf("left");
    node.addArgSelf("right");
    tree.addConstructor(node);

    let leaf: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("leaf", None));
    leaf.addArg("leaf", &unresList);
    tree.addConstructor(leaf);

    let list = DType::new("list");
    let cons: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("cons", None));
    cons.addArg("car", &unresTree);
    cons.addArgSelf("cdr");
    list.addConstructor(cons);

    let nil: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("nil", None));
    list.addConstructor(nil);

    assert!(!tree.isResolved());
    assert!(!list.isResolved());

    let mut dts: Vec<DType> = Vec::new();
    dts.push(tree.clone());
    dts.push(list.clone());
    let dtts: Vec<TypeNode> = d_nodeManager.mkMutualDatatypeTypes(&dts);

    assert!(dtts[0].getDType().isResolved());
    assert!(dtts[1].getDType().isResolved());

    assert!(!dtts[0].getDType().isFinite_self(None));
    assert!(
        dtts[0]
            .getDType()
            .getCardinality_self()
            .compare(&Cardinality::INTEGERS)
            == Cardinality::EQUAL
    );
    assert!(dtts[0].getDType().isWellFounded());
    assert!(NodeManager::mkGroundTerm(&dtts[0]).getType(None) == dtts[0]);

    assert!(!dtts[1].getDType().isFinite_self(None));
    assert!(
        dtts[1]
            .getDType()
            .getCardinality_self()
            .compare(&Cardinality::INTEGERS)
            == Cardinality::EQUAL
    );
    assert!(dtts[1].getDType().isWellFounded());
    assert!(NodeManager::mkGroundTerm(&dtts[1]).getType(None) == dtts[1]);
}

#[test]
#[ignore = "waits for SkolemManager::mkSkolemFunction"]
// The vectors are filled as cvc5 fills them.
#[allow(clippy::vec_init_then_push)]
fn mutual_list_trees2() {
    let t = TestUtilBlackDatatype::SetUp();
    let d_nodeManager = &t.d_nodeManager;
    let unresList: TypeNode = d_nodeManager.mkSort_name("list", None);
    let unresTree: TypeNode = d_nodeManager.mkSort_name("tree", None);

    let tree = DType::new("tree");
    let node: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("node", None));
    node.addArgSelf("left");
    node.addArgSelf("right");
    tree.addConstructor(node);

    let leaf: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("leaf", None));
    leaf.addArg("leaf", &unresList);
    tree.addConstructor(leaf);

    let list = DType::new("list");
    let cons: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("cons", None));
    cons.addArg("car", &unresTree);
    cons.addArgSelf("cdr");
    list.addConstructor(cons);

    let nil: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("nil", None));
    list.addConstructor(nil);

    // add another constructor to list datatype resulting in an
    // "otherNil-list"
    let otherNil: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("otherNil", None));
    list.addConstructor(otherNil);

    let mut dts: Vec<DType> = Vec::new();
    dts.push(tree.clone());
    dts.push(list.clone());
    // remake the types
    let dtts2: Vec<TypeNode> = d_nodeManager.mkMutualDatatypeTypes(&dts);

    assert!(!dtts2[0].getDType().isFinite_self(None));
    assert!(
        dtts2[0]
            .getDType()
            .getCardinality_self()
            .compare(&Cardinality::INTEGERS)
            == Cardinality::EQUAL
    );
    assert!(dtts2[0].getDType().isWellFounded());
    assert!(NodeManager::mkGroundTerm(&dtts2[0]).getType(None) == dtts2[0]);

    assert!(!dtts2[1].getDType().isParametric());
    assert!(!dtts2[1].getDType().isFinite_self(None));
    assert!(
        dtts2[1]
            .getDType()
            .getCardinality_self()
            .compare(&Cardinality::INTEGERS)
            == Cardinality::EQUAL
    );
    assert!(dtts2[1].getDType().isWellFounded());
    assert!(NodeManager::mkGroundTerm(&dtts2[1]).getType(None) == dtts2[1]);
}

#[test]
fn not_so_well_founded() {
    let t = TestUtilBlackDatatype::SetUp();
    let d_nodeManager = &t.d_nodeManager;
    let tree = DType::new("tree");

    let node: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("node", None));
    node.addArgSelf("left");
    node.addArgSelf("right");
    tree.addConstructor(node);

    let treeType: TypeNode = d_nodeManager.mkDatatypeType(&tree);

    assert!(!treeType.getDType().isParametric());
    assert!(!treeType.getDType().isFinite_self(None));
    assert!(
        treeType
            .getDType()
            .getCardinality_self()
            .compare(&Cardinality::INTEGERS)
            == Cardinality::EQUAL
    );
    assert!(!treeType.getDType().isWellFounded());
    assert!(NodeManager::mkGroundTerm(&treeType).isNull());
    assert!(treeType.getDType().mkGroundTerm(&treeType).isNull());
}

#[test]
// The vectors are filled as cvc5 fills them.
#[allow(clippy::vec_init_then_push)]
fn parametric_DType() {
    let t = TestUtilBlackDatatype::SetUp();
    let d_nodeManager = &t.d_nodeManager;
    let mut v: Vec<TypeNode> = Vec::new();
    let t1: TypeNode = d_nodeManager.mkSort_name("T1", None);
    v.push(t1.clone());
    let t2: TypeNode = d_nodeManager.mkSort_name("T2", None);
    v.push(t2.clone());
    let pair = DType::new_params("pair", &v);

    let mkpair: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("mk-pair", None));
    mkpair.addArg("first", &t1);
    mkpair.addArg("second", &t2);
    pair.addConstructor(mkpair);
    let pairType: TypeNode = d_nodeManager.mkDatatypeType(&pair);

    assert!(pairType.getDType().isParametric());
    v.clear();
    v.push(d_nodeManager.integerType());
    v.push(d_nodeManager.integerType());
    let pairIntInt: TypeNode = pairType.getDType().getTypeNode_params(&v);
    v.clear();
    v.push(d_nodeManager.realType());
    v.push(d_nodeManager.realType());
    let pairRealReal: TypeNode = pairType.getDType().getTypeNode_params(&v);
    v.clear();
    v.push(d_nodeManager.realType());
    v.push(d_nodeManager.integerType());
    let pairRealInt: TypeNode = pairType.getDType().getTypeNode_params(&v);
    v.clear();
    v.push(d_nodeManager.integerType());
    v.push(d_nodeManager.realType());
    let pairIntReal: TypeNode = pairType.getDType().getTypeNode_params(&v);

    assert_ne!(pairIntInt, pairRealReal);
    assert_ne!(pairIntReal, pairRealReal);
    assert_ne!(pairRealInt, pairRealReal);
    assert_ne!(pairIntInt, pairIntReal);
    assert_ne!(pairIntInt, pairRealInt);
    assert_ne!(pairIntReal, pairRealInt);
}

#[test]
fn parametric_DType_cardinality() {
    let t = TestUtilBlackDatatype::SetUp();
    let d_nodeManager = &t.d_nodeManager;
    // (Option X) = none | some(val : X)
    let x: TypeNode = d_nodeManager.mkSort_name("X", None);
    let option = DType::new_params("Option", std::slice::from_ref(&x));
    let none: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("none", None));
    option.addConstructor(none);
    let some: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("some", None));
    some.addArg("val", &x);
    option.addConstructor(some);
    let optionType: TypeNode = d_nodeManager.mkDatatypeType(&option);
    let optionDt = optionType.getDType();
    let optBool: TypeNode = optionDt.getTypeNode_params(&[d_nodeManager.booleanType()]);
    let optOptBool: TypeNode = optionDt.getTypeNode_params(std::slice::from_ref(&optBool));

    // R = mk(o : (Option Bool))
    let r = DType::new("R");
    let mk: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("mk", None));
    mk.addArg("o", &optBool);
    r.addConstructor(mk);
    let rType: TypeNode = d_nodeManager.mkDatatypeType(&r);

    assert_eq!(
        optBool.getCardinality().compare(&Cardinality::new(3)),
        Cardinality::EQUAL
    );
    assert_eq!(
        optOptBool.getCardinality().compare(&Cardinality::new(4)),
        Cardinality::EQUAL
    );
    assert_eq!(
        rType.getCardinality().compare(&Cardinality::new(3)),
        Cardinality::EQUAL
    );
    assert_eq!(
        optionDt
            .getTypeNode_params(std::slice::from_ref(&optOptBool))
            .getCardinality()
            .compare(&Cardinality::new(5)),
        Cardinality::EQUAL
    );
    assert_eq!(
        optionDt
            .getTypeNode_params(std::slice::from_ref(&rType))
            .getCardinality()
            .compare(&Cardinality::new(4)),
        Cardinality::EQUAL
    );
    assert_eq!(
        optionDt
            .getTypeNode_params(&[d_nodeManager.integerType()])
            .getCardinality()
            .compare(&Cardinality::INTEGERS),
        Cardinality::EQUAL
    );

    // (Pair X) = mk-pair(fst : X, snd : X), nested deeply, whose cardinality
    // is computed efficiently only if the cardinality of instances is cached
    let y: TypeNode = d_nodeManager.mkSort_name("Y", None);
    let pair = DType::new_params("Pair", std::slice::from_ref(&y));
    let mkpair: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("mk-pair", None));
    mkpair.addArg("fst", &y);
    mkpair.addArg("snd", &y);
    pair.addConstructor(mkpair);
    let pairType: TypeNode = d_nodeManager.mkDatatypeType(&pair);
    let mut tn: TypeNode = d_nodeManager.integerType();
    for _i in 0..64 {
        tn = pairType.getDType().getTypeNode_params(&[tn]);
    }
    assert_eq!(
        tn.getCardinality().compare(&Cardinality::INTEGERS),
        Cardinality::EQUAL
    );
}

#[test]
fn mutual_cardinality() {
    let t = TestUtilBlackDatatype::SetUp();
    let d_nodeManager = &t.d_nodeManager;
    /* Create two mutual datatypes corresponding to this definition
     * block:
     *
     *   DATATYPE
     *     a = mk-a(b) | mk-d(Array Real Real),
     *     b = mk-b(a)
     *   END;
     *
     * The cardinality of b computed while computing the cardinality of a is not
     * its cardinality, since the second constructor of a is not considered.
     */
    let unresA: TypeNode = d_nodeManager.mkUnresolvedDatatypeSort("a", None);
    let unresB: TypeNode = d_nodeManager.mkUnresolvedDatatypeSort("b", None);
    let arrType: TypeNode =
        NodeManager::mkArrayType(&d_nodeManager.realType(), &d_nodeManager.realType());

    let a = DType::new("a");
    let mka: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("mk-a", None));
    mka.addArg("ab", &unresB);
    a.addConstructor(mka);
    let mkd: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("mk-d", None));
    mkd.addArg("ad", &arrType);
    a.addConstructor(mkd);

    let b = DType::new("b");
    let mkb: Rc<DTypeConstructor> = Rc::new(DTypeConstructor::new("mk-b", None));
    mkb.addArg("ba", &unresA);
    b.addConstructor(mkb);

    let dts: Vec<DType> = vec![a.clone(), b.clone()];
    let dtts: Vec<TypeNode> = d_nodeManager.mkMutualDatatypeTypes(&dts);
    assert_eq!(dtts.len(), 2);
    assert!(dtts[0].getDType().index(0).getArgType(0) == dtts[1]);
    assert!(dtts[1].getDType().index(0).getArgType(0) == dtts[0]);
    let ca: Cardinality = dtts[0].getCardinality();
    let cb: Cardinality = dtts[1].getCardinality();
    assert_eq!(ca.compare(&arrType.getCardinality()), Cardinality::EQUAL);
    assert_eq!(cb.compare(&arrType.getCardinality()), Cardinality::EQUAL);
}
