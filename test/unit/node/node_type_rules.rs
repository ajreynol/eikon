//! Port of test/unit/node/node_type_rules.cpp.

use eikon::{Kind, Node, NodeManager, Rational, TypeNode};

/// `TestNodeTestRules::getTypeConcat`
fn getTypeConcat(nm: &NodeManager, a: &Node, b: &Node) -> TypeNode {
    let c = nm.mkNode(Kind::STRING_CONCAT, (a, b));
    c.getTypeOrNull(Some(true))
}

#[test]
fn gradual_types() {
    let nm = NodeManager::new();
    let at = nm.mkAbstractType(Kind::ABSTRACT_TYPE);
    let aseqt = nm.mkAbstractType(Kind::SEQUENCE_TYPE);
    let intt = nm.integerType();
    let sit = nm.mkSequenceType(&intt);

    let sm = nm.getSkolemManager();
    let kat = sm.mkDummySkolem("kat", &at, None);
    let kaseqt = sm.mkDummySkolem("kaseqt", &aseqt, None);
    let ksit = sm.mkDummySkolem("ksit", &sit, None);
    let one = nm.mkConstInt(&Rational::from(1));

    let t1 = getTypeConcat(&nm, &kat, &kat);
    assert!(t1 == at);
    let t2 = getTypeConcat(&nm, &kat, &kaseqt);
    assert!(t2 == aseqt);
    let t3 = getTypeConcat(&nm, &kat, &ksit);
    assert!(t3 == sit);
    let t4 = getTypeConcat(&nm, &kat, &one);
    assert!(t4.isNull());
}

/// eikon only: type rules that cvc5 gets wrong, and eikon does not copy. The
/// type of an ill-typed term is the null type, where cvc5 accepts a function
/// as a tester (docs/cvc5-changes.md, "The tester's type rule does not check
/// its operator"), dereferences a null error stream (`@bv`, "A type rule
/// writes to a null error stream"), and throws on pool annotations ("A pool
/// annotation's type error names another attribute").
#[test]
fn rules_cvc5_gets_wrong() {
    let nm = NodeManager::new();
    let sm = nm.getSkolemManager();
    let intt = nm.integerType();
    let boolt = nm.booleanType();
    let x = sm.mkDummySkolem("x", &intt, None);
    let f = sm.mkDummySkolem("f", &nm.mkFunctionType(&intt, &boolt), None);
    let s = sm.mkDummySkolem("s", &nm.mkSetType(&boolt), None);
    let tester = nm.mkNode(Kind::APPLY_TESTER, (&f, &x));
    assert!(tester.getTypeOrNull(Some(true)).isNull());
    let bv = nm.mkNode(
        Kind::CONST_BITVECTOR_SYMBOLIC,
        (&nm.mkConst(&true), &nm.mkConstInt(&Rational::from(4))),
    );
    assert!(bv.getTypeOrNull(Some(true)).isNull());
    let pool = nm.mkNode(Kind::INST_POOL, &x);
    assert!(pool.getTypeOrNull(Some(true)).isNull());
    let add = nm.mkNode(Kind::INST_ADD_TO_POOL, (&x, &s));
    assert!(add.getTypeOrNull(Some(true)).isNull());
    let add = nm.mkNode(Kind::INST_ADD_TO_POOL, (&x, &x));
    assert!(add.getTypeOrNull(Some(true)).isNull());
}
