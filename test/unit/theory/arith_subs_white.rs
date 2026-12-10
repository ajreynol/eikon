//! Arithmetic-substitution regressions; no upstream test-file counterpart.

use eikon::theory::arith::arith_subs::{ArithSubs, ArithSubsTermContext};
use eikon::{Divisible, Integer, Kind, Node, NodeManager, Rational, TermContext};

#[test]
fn arithmetic_substitution_preserves_foreign_and_extended_boundaries() {
    let nm = NodeManager::new();
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let y = NodeManager::mkBoundVar("y", &nm.integerType());
    let f = NodeManager::mkBoundVar(
        "f",
        &nm.mkFunctionType(&nm.integerType(), &nm.integerType()),
    );
    let opaque = nm.mkNode(Kind::APPLY_UF, (&f, &x));
    let power = nm.mkNode(Kind::POW2, &x);
    let mult = nm.mkNode(Kind::MULT, (&x, &y));
    let nl = nm.mkNode(Kind::NONLINEAR_MULT, (&x, &y));
    let three = nm.mkConstInt(&Rational::from(3));
    let s = ArithSubs::default();
    assert_eq!(s.applyArith(&opaque, None), opaque);
    s.addArith(&x, &three);
    let term = nm.mkNode(Kind::ADD, (&opaque, &x, &power));
    assert_eq!(
        s.applyArith(&term, None),
        nm.mkNode(Kind::ADD, (&opaque, &three, &power))
    );
    assert_eq!(s.applyArith(&nl, Some(false)), nl);
    assert_eq!(
        s.applyArith(&mult, Some(false)),
        nm.mkNode(Kind::MULT, (&three, &y))
    );
    assert_eq!(
        s.applyArith(&nl, None),
        nm.mkNode(Kind::NONLINEAR_MULT, (&three, &y))
    );
    assert!(!ArithSubs::hasArithSubterm(&opaque, &x, None));
    assert!(ArithSubs::hasArithSubterm(&opaque, &opaque, None));
    assert!(!ArithSubs::hasArithSubterm(&power, &x, None));
    assert!(!ArithSubs::hasArithSubterm(&nl, &x, Some(false)));
    s.addArith(&opaque, &y);
    assert_eq!(s.applyArith(&opaque, None), y);
    assert_ne!(s.apply(&term), s.applyArith(&term, None));
}

#[test]
fn mixed_arithmetic_and_parameterized_operators_retain_source_behavior() {
    let nm = NodeManager::new();
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let y = NodeManager::mkBoundVar("y", &nm.integerType());
    let half = nm.mkConstReal(&Rational::new_frac(1, 2));
    let three = nm.mkConstInt(&Rational::from(3));
    let s = ArithSubs::default();
    s.addArith(&x, &half);
    let sum = nm.mkNode(Kind::ADD, (&x, &y));
    let result = s.applyArith(&sum, None);
    assert_eq!(result, nm.mkNode(Kind::ADD, (&half, &y)));
    assert!(result.getType(Some(true)).isReal());
    s.clear();
    let op2 = nm.mkConst(&Divisible::new(&Integer::from(2)));
    let op3 = nm.mkConst(&Divisible::new(&Integer::from(3)));
    s.add(&op2, Some(&op3));
    s.addArith(&x, &three);
    let atom = nm.mkNode(&op2, &x);
    assert_eq!(s.applyArith(&atom, None), nm.mkNode(&op2, &three));
    assert_eq!(s.apply(&atom), nm.mkNode(&op3, &three));
    assert!(!ArithSubs::hasArithSubterm(&atom, &op2, None));
    assert!(ArithSubs::hasArithSubterm(&atom, &x, None));
    let mut deep = x.clone();
    for _ in 0..3000 {
        deep = nm.mkNode(Kind::ADD, (&deep, &y));
    }
    let replaced = s.applyArith(&deep, None);
    let mut cur = replaced;
    for _ in 0..3000 {
        assert_eq!(cur[1], *y);
        cur = Node::from(&cur[0]);
    }
    assert_eq!(cur, three);
}

#[test]
fn term_context_preserves_nonzero_values_and_operator_context() {
    let nm = NodeManager::new();
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let f = NodeManager::mkBoundVar(
        "f",
        &nm.mkFunctionType(&nm.integerType(), &nm.integerType()),
    );
    let opaque = nm.mkNode(Kind::APPLY_UF, (&f, &x));
    let nl = nm.mkNode(Kind::NONLINEAR_MULT, (&x, &x));
    let normal = ArithSubsTermContext::default();
    let limited = ArithSubsTermContext::new(Some(false));
    assert_eq!(normal.initialValue(), 0);
    assert_eq!(normal.computeValue(&opaque, 0, 0), 1);
    assert_eq!(normal.computeValue(&nl, 0, 0), 0);
    assert_eq!(limited.computeValue(&nl, 0, 0), 1);
    for value in [0, 1, 17, u32::MAX] {
        assert_eq!(normal.computeValueOp(&opaque, value), value);
        if value != 0 {
            assert_eq!(normal.computeValue(&x, value, 0), value);
        }
    }
}
