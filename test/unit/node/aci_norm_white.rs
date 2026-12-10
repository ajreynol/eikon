//! ACI and absorption regressions; no upstream test-file counterpart.

use eikon::expr::aci_norm::*;
use eikon::theory::evaluator::Evaluator;
use eikon::{BitVector, Kind, NodeManager, Rational};

#[test]
fn normal_forms_remove_neutral_elements_flatten_and_preserve_semantics() {
    let nm = NodeManager::new();
    let p = NodeManager::mkBoundVar("p", &nm.booleanType());
    let q = NodeManager::mkBoundVar("q", &nm.booleanType());
    let eval = Evaluator::new(None, None);
    for k in [Kind::AND, Kind::OR] {
        let neutral = getNullTerminator(&nm, k, &nm.booleanType());
        let n = nm.mkNode(k, (&q, nm.mkNode(k, (&p, &q, &neutral)), &neutral));
        let normalized = getACINormalForm(&n);
        assert_eq!(normalized, nm.mkNode(k, (&p, &q)));
        assert_eq!(getACINormalForm(&n), normalized);
        assert_eq!(getACINormalForm(&normalized), normalized);
        for pv in [false, true] {
            for qv in [false, true] {
                let vars = [p.clone(), q.clone()];
                let vals = [nm.mkConst(&pv), nm.mkConst(&qv)];
                assert_eq!(
                    eval.eval(&n, &vars, &vals, None),
                    eval.eval(&normalized, &vars, &vals, None)
                );
            }
        }
    }
    let x = NodeManager::mkBoundVar("x", &nm.mkBitVectorType(4));
    let z = nm.mkConst(&BitVector::new(4, 0));
    let repeated = nm.mkNode(Kind::BITVECTOR_XOR, (&x, &x, &z));
    // XOR is sorted/flattened but is not idempotent; duplicate removal would
    // change its value. isAssoc deliberately does not list the AC-only case.
    assert!(!isAssoc(Kind::BITVECTOR_XOR));
    assert_eq!(
        getACINormalForm(&repeated),
        nm.mkNode(Kind::BITVECTOR_XOR, (&x, &x))
    );
    let a = nm.mkConst(&eikon::util::string::String::new(vec![97]));
    let b = nm.mkConst(&eikon::util::string::String::new(vec![98]));
    let empty = getNullTerminator(&nm, Kind::STRING_CONCAT, &nm.stringType());
    let word = nm.mkNode(
        Kind::STRING_CONCAT,
        (&b, nm.mkNode(Kind::STRING_CONCAT, (&empty, &a)), &b),
    );
    assert_eq!(
        getACINormalForm(&word),
        nm.mkNode(Kind::STRING_CONCAT, (&b, &a, &b))
    );
}

#[test]
fn cross_kind_equivalence_does_not_depend_on_the_chosen_sort_order() {
    let nm = NodeManager::new();
    let p = NodeManager::mkBoundVar("p", &nm.booleanType());
    let q = NodeManager::mkBoundVar("q", &nm.booleanType());
    let pq = nm.mkNode(Kind::AND, (&p, &q));
    let qp = nm.mkNode(Kind::AND, (&q, &p));
    let wrapped = nm.mkNode(Kind::OR, (&pq, nm.mkConst(&false)));
    assert!(isACINorm(&pq, &qp));
    assert_eq!(getACINormalForm(&wrapped), getACINormalForm(&qp));
    assert!(!isACINorm(&wrapped, &qp));
    assert!(isACINorm(&wrapped, &pq));
}

#[test]
fn absorption_looks_only_beneath_the_same_operator_and_caches_results() {
    let nm = NodeManager::new();
    let p = NodeManager::mkBoundVar("p", &nm.booleanType());
    let q = NodeManager::mkBoundVar("q", &nm.booleanType());
    let zero = getZeroElement(&nm, Kind::AND, &nm.booleanType());
    let nested = nm.mkNode(Kind::AND, (&p, nm.mkNode(Kind::AND, (&q, &zero))));
    assert!(nested.isAbsorb(&zero));
    assert!(nested.isAbsorb(&zero));
    let hidden = nm.mkNode(Kind::AND, (&p, nm.mkNode(Kind::OR, (&q, &zero))));
    assert!(!hidden.isAbsorb(&zero));
    let rzero = getZeroElement(&nm, Kind::MULT, &nm.realType());
    assert!(rzero.getType(None).isInteger());
    assert!(!isAssoc(Kind::MULT));
    assert!(getZeroElement(&nm, Kind::ABS, &nm.integerType()).isNull());
    assert!(getNullTerminator(&nm, Kind::BITVECTOR_AND, &nm.booleanType()).isNull());
    let realzero = getNullTerminator(&nm, Kind::ADD, &nm.realType());
    assert!(realzero.getType(None).isReal());
    assert_eq!(*realzero.getConst::<Rational>(), Rational::from(0));
}
