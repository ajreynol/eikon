//! Monomial-sum regressions; no upstream test-file counterpart.

use eikon::theory::ArithMSum;
use eikon::theory::arith::arith_utilities::castToReal;
use eikon::theory::evaluator::Evaluator;
use eikon::{Kind, Node, NodeManager, Rational};
use std::collections::BTreeMap;

#[test]
fn duplicate_monomials_preserve_partial_maps_and_outputs() {
    let nm = NodeManager::new();
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let y = NodeManager::mkBoundVar("y", &nm.integerType());
    let two = nm.mkConstInt(&Rational::from(2));
    let three = nm.mkConstInt(&Rational::from(3));
    let twice = nm.mkNode(Kind::MULT, (&two, &x));
    let mut c = three.clone();
    let mut v = y.clone();
    assert!(!ArithMSum::getMonomial(&x, &mut c, &mut v));
    assert_eq!(c, three);
    assert_eq!(v, y);
    assert!(ArithMSum::getMonomial(&twice, &mut c, &mut v));
    assert_eq!(c, two);
    assert_eq!(v, x);
    let sum = nm.mkNode(Kind::ADD, (&y, &x, &twice));
    let mut map = BTreeMap::new();
    assert!(!ArithMSum::getMonomialSum(&sum, &mut map));
    assert_eq!(map.len(), 2);
    assert!(map[&x].isNull());
    assert!(map[&y].isNull());
    assert!(!ArithMSum::getMonomial_msum(&twice, &mut map));
    let other = nm.mkNode(Kind::ADD, (&two, &three));
    map.clear();
    assert!(!ArithMSum::getMonomialSum(&other, &mut map));
    assert_eq!(map.len(), 1);
    assert_eq!(map[&Node::null()], two);
    assert_eq!(ArithMSum::mkNode(&nm, &map), two);
    map.clear();
    assert_eq!(
        ArithMSum::mkNode(&nm, &map),
        nm.mkConstInt(&Rational::from(0))
    );
}

#[test]
fn monomial_construction_and_decomposition_preserve_values() {
    let nm = NodeManager::new();
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let y = NodeManager::mkBoundVar("y", &nm.realType());
    let half = nm.mkConstReal(&Rational::new_frac(1, 2));
    let third = nm.mkConstReal(&Rational::new_frac(1, 3));
    let one = nm.mkConstInt(&Rational::from(1));
    let product = ArithMSum::mkCoeffTerm(&half, &x);
    assert_eq!(product[1].getKind(), Kind::TO_REAL);
    assert!(product.getType(Some(true)).isReal());
    assert_eq!(castToReal(&nm, &one), nm.mkConstReal(&Rational::from(1)));
    assert_eq!(castToReal(&nm, &x).getKind(), Kind::TO_REAL);
    let mut map = BTreeMap::from([
        (x.clone(), half.clone()),
        (y.clone(), third.clone()),
        (Node::null(), one),
    ]);
    let sum = ArithMSum::mkNode(&nm, &map);
    let eval = Evaluator::new(None, None);
    for xv in -3..=3 {
        for yv in -3..=3 {
            let xr = Rational::from(xv);
            let yr = Rational::new_frac(yv, 2);
            let vals = [nm.mkConstInt(&xr), nm.mkConstReal(&yr)];
            let result = eval.eval(&sum, &[x.clone(), y.clone()], &vals, None);
            assert_eq!(
                *result.getConst::<Rational>(),
                &xr / Rational::from(2) + &yr / Rational::from(3) + Rational::from(1)
            );
        }
    }
    // decompose recognizes a syntactic monomial; TO_REAL(x) is its factor.
    let factor = Node::from(&product[1]);
    let mut coeff = Node::null();
    let mut remainder = Node::null();
    assert!(ArithMSum::decompose(
        &sum,
        &factor,
        &mut coeff,
        &mut remainder
    ));
    assert_eq!(coeff, half);
    assert!(remainder.getType(Some(true)).isReal());
    map.clear();
    let zero = nm.mkConstInt(&Rational::from(0));
    let lit = nm.mkNode(Kind::ADD, (&x, &zero)).eqNode(&x);
    assert!(ArithMSum::getMonomialSumLit(&lit, &mut map));
    assert_eq!(*map[&x].getConst::<Rational>(), Rational::from(0));
    let mut outc = Node::null();
    let mut out = y.clone();
    assert_eq!(
        ArithMSum::isolate(&x, &map, &mut outc, &mut out, Kind::EQUAL),
        0
    );
    assert_eq!(out, y);
    assert!(outc.isNull());
}

#[test]
fn isolation_preserves_rational_constraints_and_orientation() {
    let nm = NodeManager::new();
    let eval = Evaluator::new(None, None);
    for real in [false, true] {
        let ty = if real {
            nm.realType()
        } else {
            nm.integerType()
        };
        let x = NodeManager::mkBoundVar("x", &ty);
        let y = NodeManager::mkBoundVar("y", &ty);
        let cn = |r: &Rational| NodeManager::mkConstRealOrInt_type(&ty, r);
        for r in [
            Rational::from(-3),
            Rational::from(-1),
            Rational::from(1),
            Rational::from(2),
        ] {
            let rc = cn(&r);
            let three = cn(&Rational::from(3));
            let lhs = nm.mkNode(Kind::ADD, (nm.mkNode(Kind::MULT, (&rc, &x)), &y, three));
            for k in [Kind::EQUAL, Kind::GEQ, Kind::GT, Kind::LEQ, Kind::LT] {
                let original = nm.mkNode(k, (&lhs, cn(&Rational::from(0))));
                let mut map = BTreeMap::new();
                assert!(ArithMSum::getMonomialSum(&lhs, &mut map));
                let mut coeff = Node::null();
                let mut value = Node::null();
                let orientation = ArithMSum::isolate(&x, &map, &mut coeff, &mut value, k);
                assert_eq!(
                    orientation,
                    if r.sgn() > 0 || k == Kind::EQUAL {
                        1
                    } else {
                        -1
                    }
                );
                assert_eq!(!coeff.isNull(), !real && r.abs() != 1);
                let mut isolated = Node::null();
                assert_ne!(
                    ArithMSum::isolate_literal(&x, &map, &mut isolated, k, Some(true)),
                    0
                );
                assert!(isolated.getType(Some(true)).isBoolean());
                for xv in -3..=3 {
                    for yv in -3..=3 {
                        let xv = if real {
                            Rational::new_frac(xv, 2)
                        } else {
                            Rational::from(xv)
                        };
                        let yv = if real {
                            Rational::new_frac(yv, 3)
                        } else {
                            Rational::from(yv)
                        };
                        let vals = [cn(&xv), cn(&yv)];
                        assert_eq!(
                            eval.eval(&original, &[x.clone(), y.clone()], &vals, None),
                            eval.eval(&isolated, &[x.clone(), y.clone()], &vals, None)
                        );
                    }
                }
                let mut no_coeff = original.clone();
                let status = ArithMSum::isolate_literal(&x, &map, &mut no_coeff, k, None);
                assert_eq!(status == 0, !coeff.isNull());
                if !coeff.isNull() {
                    assert_eq!(no_coeff, original);
                }
            }
        }
    }
}

#[test]
fn equality_solving_rejects_integer_coefficients_and_fractional_sides() {
    let nm = NodeManager::new();
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let y = NodeManager::mkBoundVar("y", &nm.integerType());
    let zero = nm.mkConstInt(&Rational::from(0));
    let seven = nm.mkConstInt(&Rational::from(7));
    let three = nm.mkConstInt(&Rational::from(3));
    let eq = nm.mkNode(Kind::MULT, (&three, &x)).eqNode(&seven);
    assert!(ArithMSum::solveEqualityFor(&eq, &x).isNull());
    assert_eq!(ArithMSum::solveEqualityFor(&x.eqNode(&y), &x), y);
    let half = nm.mkConstReal(&Rational::new_frac(1, 2));
    let input = nm
        .mkNode(Kind::ADD, (&x, half))
        .eqNode(&nm.mkConstReal(&Rational::from(0)));
    assert!(input.getType(Some(true)).isBoolean());
    let mut map = BTreeMap::new();
    assert!(ArithMSum::getMonomialSumLit(&input, &mut map));
    let mut isolated = zero.clone();
    assert_eq!(
        ArithMSum::isolate_literal(&x, &map, &mut isolated, Kind::EQUAL, Some(true)),
        0
    );
    assert_eq!(isolated, zero);
    // The coefficient/value overload can retain the Real side exactly.
    let mut coeff = Node::null();
    let mut value = Node::null();
    assert_eq!(
        ArithMSum::isolate(&x, &map, &mut coeff, &mut value, Kind::EQUAL),
        1
    );
    let result = Evaluator::new(None, None).eval(&value, &[], &[], None);
    assert_eq!(*result.getConst::<Rational>(), Rational::new_frac(-1, 2));
    // An Int factor with a fractional coefficient has a Real left side,
    // which can be kept exact and must remain supported.
    let half = nm.mkConstReal(&Rational::new_frac(1, 2));
    let real_one = nm.mkConstReal(&Rational::from(1));
    let exact_input = nm
        .mkNode(Kind::ADD, (nm.mkNode(Kind::MULT, (&half, &x)), &real_one))
        .eqNode(&nm.mkConstReal(&Rational::from(0)));
    let exact_map = BTreeMap::from([(x.clone(), half), (Node::null(), real_one)]);
    let mut exact_literal = Node::null();
    assert_eq!(
        ArithMSum::isolate_literal(&x, &exact_map, &mut exact_literal, Kind::EQUAL, Some(true)),
        1
    );
    assert!(exact_literal.getType(Some(true)).isBoolean());
    let eval = Evaluator::new(None, None);
    for value in -4..=4 {
        let args = std::slice::from_ref(&x);
        let vals = [nm.mkConstInt(&Rational::from(value))];
        assert_eq!(
            eval.eval(&exact_input, args, &vals, None),
            eval.eval(&exact_literal, args, &vals, None)
        );
    }
}
