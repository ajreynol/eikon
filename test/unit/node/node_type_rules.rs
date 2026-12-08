//! Port of test/unit/node/node_type_rules.cpp.
//!
//! The type of an integer constant waits for the type rules of arithmetic
//! (theory/arith/theory_arith_type_rules), so `gradual_types` does not yet
//! check the concatenation of a term of abstract type with an integer.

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
    let _one = nm.mkConstInt(&Rational::from(1));

    let t1 = getTypeConcat(&nm, &kat, &kat);
    assert!(t1 == at);
    let t2 = getTypeConcat(&nm, &kat, &kaseqt);
    assert!(t2 == aseqt);
    let t3 = getTypeConcat(&nm, &kat, &ksit);
    assert!(t3 == sit);
    // eikon: waits for the type rules of arithmetic.
    // let t4 = getTypeConcat(&nm, &kat, &_one);
    // assert!(t4.isNull());
}
