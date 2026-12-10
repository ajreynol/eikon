//! Substitution regressions; no upstream test-file counterpart.

use eikon::{Kind, Node, NodeManager, Rational, Subs};

#[test]
fn ordered_entries_and_map_conversion_have_distinct_duplicate_semantics() {
    let nm = NodeManager::new();
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let y = NodeManager::mkBoundVar("y", &nm.integerType());
    let a = nm.mkConstInt(&Rational::from(1));
    let b = nm.mkConstInt(&Rational::from(2));
    let s = Subs::default();
    assert!(s.empty());
    s.add(&x, Some(&a));
    s.add(&x, Some(&b));
    assert_eq!(s.size(), 2);
    assert!(s.contains(&x));
    assert_eq!(s.getSubs(&x), a);
    assert_eq!(s.find(&x), Some(a.clone()));
    assert_eq!(s.toMap()[&x], b);
    assert!(s.find(&y).is_none());
    s.add(&y, Some(&Node::null()));
    assert_eq!(s.find(&y), Some(Node::null()));
    assert!(s.getSubs(&y).isNull());
    assert_eq!(s.getEquality(0), x.eqNode(&a));
    assert_eq!(s.toString(), "[x -> 1 x -> 2 y -> null]");
    s.clear();
    assert!(s.empty());
    s.add_vectors(&[x.clone(), y.clone()], None);
    assert_ne!(s.getSubs(&x), s.getSubs(&y));
    assert_eq!(s.getSubs(&x).getType(None), x.getType(None));
    assert_eq!(s.getSubs(&y).getType(None), y.getType(None));
    s.clear();
    s.addEquality(&x.eqNode(&a));
    s.add_vectors(std::slice::from_ref(&y), Some(std::slice::from_ref(&b)));
    assert_eq!(s.toMap()[&y], b);
}

#[test]
fn substitution_is_simultaneous_including_parameterized_operators() {
    let nm = NodeManager::new();
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let y = NodeManager::mkBoundVar("y", &nm.integerType());
    let z = NodeManager::mkBoundVar("z", &nm.integerType());
    let ft = nm.mkFunctionType(&nm.integerType(), &nm.integerType());
    let f = NodeManager::mkBoundVar("f", &ft);
    let g = NodeManager::mkBoundVar("g", &ft);
    let n = nm.mkNode(Kind::APPLY_UF, (&f, &x));
    let s = Subs::default();
    assert_eq!(s.apply(&n), n);
    s.add(&x, Some(&y));
    s.add(&y, Some(&z));
    s.add(&f, Some(&g));
    assert_eq!(s.apply(&x), y);
    let replaced = nm.mkNode(Kind::APPLY_UF, (&g, &y));
    assert_eq!(s.apply(&n), replaced);
    assert_eq!(s.rapply(&replaced), n);
    assert_eq!(
        s.apply(&nm.mkNode(Kind::ADD, (&x, &y))),
        nm.mkNode(Kind::ADD, (&y, &z))
    );
}

#[test]
fn range_updates_observe_self_aliasing_and_append_keeps_order() {
    let nm = NodeManager::new();
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let y = NodeManager::mkBoundVar("y", &nm.integerType());
    for reverse in [false, true] {
        let s = Subs::default();
        s.add(&x, Some(&y));
        s.add(&y, Some(&x));
        if reverse {
            s.rapplyToRange(&s);
        } else {
            s.applyToRange(&s);
        }
        assert_eq!(&*s.d_subs.borrow(), &[x.clone(), x.clone()]);
        s.append(&s);
        assert_eq!(s.size(), 4);
        assert_eq!(
            &*s.d_vars.borrow(),
            &[x.clone(), y.clone(), x.clone(), y.clone()]
        );
        let t = Subs::default();
        t.add(&x, Some(&y));
        s.applyToRange(&t);
        assert_eq!(t.getSubs(&x), x);
    }
}
