//! Arithmetic-construction regressions; no upstream test-file counterpart.

use eikon::theory::arith::rewriter::node_utils::*;
use eikon::theory::evaluator::Evaluator;
use eikon::{Integer, Kind, NodeManager, Rational, RealAlgebraicNumber};

#[test]
fn constants_coercions_and_zero_children_preserve_types_and_identity() {
    let nm = NodeManager::new();
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let iz = mkConst(&nm, &Integer::from(0));
    let rz = nm.mkConstReal(&Rational::from(0));
    let half = mkConst(&nm, &Rational::new_frac(1, 2));
    assert!(*mkConst(&nm, &true).getConst::<bool>());
    assert!(half.getType(Some(true)).isReal());
    assert!(
        mkConst(&nm, &RealAlgebraicNumber::from(Rational::from(2)))
            .getType(Some(true))
            .isInteger()
    );
    let sum = nm.mkNode(Kind::ADD, (&x, &rz, &iz));
    assert_eq!(getZeroChild(&sum), Some((*rz).clone()));
    assert_eq!(
        getZeroChild(&[x.clone(), iz.clone(), rz.clone()]),
        Some((*iz).clone())
    );
    assert!(getZeroChild(&[x.clone(), half.clone()]).is_none());
    assert_eq!(ensureReal(&iz), rz);
    assert_eq!(ensureReal(&half), half);
    let cast = ensureReal(&x);
    assert_eq!(cast.getKind(), Kind::TO_REAL);
    assert_eq!(removeToReal(&cast), *x);
    assert_eq!(removeToReal(&x), *x);
    assert_eq!(maybeEnsureReal(&nm.realType(), &x), cast);
    assert_eq!(maybeEnsureReal(&nm.integerType(), &half), half);
    assert!(isAtom(&x.eqNode(&iz)));
    assert!(isAtom(&nm.mkNode(Kind::LT, (&x, &iz))));
    assert!(isAtom(&nm.mkNode(Kind::IS_INTEGER, &half)));
    assert!(!isAtom(&sum));
}

#[test]
fn multiplication_overloads_sort_only_the_vector_form_and_preserve_values() {
    let nm = NodeManager::new();
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let r = NodeManager::mkBoundVar("r", &nm.realType());
    let one = Rational::from(1);
    assert_eq!(mkNonlinearMult(&nm, &[]), nm.mkConstInt(&one));
    assert_eq!(mkNonlinearMult(&nm, std::slice::from_ref(&x)), x);
    let unsorted = mkNonlinearMult(&nm, &[x.clone(), r.clone()]);
    assert_eq!(unsorted[0], *x);
    assert_eq!(one.mkMultTerm(&unsorted), unsorted);
    let zero = Rational::from(0).mkMultTerm(&x);
    assert_eq!(zero.getKind(), Kind::MULT);
    assert_eq!(zero[1], *x);
    let eval = Evaluator::new(None, None);
    for c in [
        Rational::from(-2),
        Rational::from(0),
        one,
        Rational::new_frac(1, 3),
    ] {
        let ran = RealAlgebraicNumber::from(&c);
        assert_eq!(ran.mkMultTerm(&unsorted), c.mkMultTerm(&unsorted));
        let sorted = nm.mkMultTerm(&ran, vec![x.clone(), r.clone(), x.clone()]);
        let monomial = if c.isOne() { &*sorted } else { &sorted[1] };
        assert_eq!(monomial.getKind(), Kind::NONLINEAR_MULT);
        assert_eq!(monomial[0], *r);
        assert_eq!(monomial[1], *x);
        assert_eq!(monomial[2], *x);
        assert_eq!(nm.mkMultTerm(&ran, vec![]), mkConst(&nm, &c));
        for xv in -2..=2 {
            for rv in -2..=2 {
                let xr = Rational::from(xv);
                let rr = Rational::new_frac(rv, 2);
                let value = eval.eval(
                    &sorted,
                    &[x.clone(), r.clone()],
                    &[nm.mkConstInt(&xr), nm.mkConstReal(&rr)],
                    None,
                );
                assert_eq!(*value.getConst::<Rational>(), &c * &xr * &xr * &rr);
            }
        }
        let constant = nm.mkConstReal(&Rational::new_frac(-3, 2));
        let product = c.mkMultTerm(&constant);
        assert_eq!(
            *product.getConst::<Rational>(),
            &c * Rational::new_frac(-3, 2)
        );
    }
}
