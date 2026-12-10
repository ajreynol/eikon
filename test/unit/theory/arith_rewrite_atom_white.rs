//! Arithmetic-atom regressions; no upstream test-file counterpart.

use eikon::theory::arith::rewriter::addition::{Sum, addToSum, collectSum};
use eikon::theory::arith::rewriter::node_utils::ensureReal;
use eikon::theory::arith::rewriter::rewrite_atom::*;
use eikon::theory::evaluator::Evaluator;
use eikon::{Kind, NodeManager, Rational};

#[test]
fn relations_evaluate_constants_and_reflexivity_with_optional_negation() {
    let nm = NodeManager::new();
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let zero = nm.mkConstInt(&Rational::from(0));
    let half = nm.mkConstReal(&Rational::new_frac(1, 2));
    for (k, lt, eq) in [
        (Kind::LT, true, false),
        (Kind::LEQ, true, true),
        (Kind::EQUAL, false, true),
        (Kind::DISTINCT, true, false),
        (Kind::GEQ, false, true),
        (Kind::GT, false, false),
    ] {
        assert_eq!(tryEvaluateRelation(k, &zero, &half), Some(lt));
        assert_eq!(tryEvaluateRelation(k, &x, &zero), None);
        assert_eq!(tryEvaluateRelationReflexive(k, &x, &x), Some(eq));
        assert_eq!(tryEvaluateRelationReflexive(k, &zero, &half), None);
        for negate in [false, true] {
            let constant = buildRelation(k, zero.clone(), half.clone(), Some(negate));
            assert_eq!(*constant.getConst::<bool>(), lt != negate);
            let relation = buildRelation(k, x.clone(), zero.clone(), Some(negate));
            assert_eq!(relation.getKind(), if negate { Kind::NOT } else { k });
        }
    }
    assert_eq!(tryEvaluateRelationReflexive(Kind::ADD, &x, &x), None);
}

#[test]
fn integer_and_real_inequalities_preserve_truth_after_scaling_and_rounding() {
    let nm = NodeManager::new();
    let eval = Evaluator::new(None, None);
    let zero = nm.mkConstInt(&Rational::from(0));
    for real in [false, true] {
        let ty = if real {
            nm.realType()
        } else {
            nm.integerType()
        };
        let x = NodeManager::mkBoundVar("x", &ty);
        let y = NodeManager::mkBoundVar("y", &ty);
        for c in [
            Rational::new_frac(-2, 3),
            Rational::from(1),
            Rational::new_frac(4, 5),
        ] {
            for offset in [
                Rational::from(-2),
                Rational::from(0),
                Rational::new_frac(7, 6),
            ] {
                let lhs = nm.mkNode(
                    Kind::ADD,
                    (
                        nm.mkNode(Kind::MULT, (nm.mkConstReal(&c), &x)),
                        nm.mkNode(Kind::MULT, (nm.mkConstReal(&Rational::new_frac(-3, 2)), &y)),
                        nm.mkConstReal(&offset),
                    ),
                );
                let mut sum = Sum::default();
                addToSum(&mut sum, &lhs, None);
                for k in [Kind::GT, Kind::GEQ] {
                    let original = nm.mkNode(k, (&lhs, &zero));
                    let normalized = if real {
                        buildRealInequality(&nm, sum.clone(), k)
                    } else {
                        buildIntegerInequality(&nm, sum.clone(), k)
                    };
                    normalized.getType(Some(true));
                    for xv in -4..=4 {
                        for yv in -4..=4 {
                            let vals: Vec<_> = [xv, yv]
                                .iter()
                                .map(|v| {
                                    if real {
                                        nm.mkConstReal(&Rational::new_frac(*v, 3))
                                    } else {
                                        nm.mkConstInt(&Rational::from(*v))
                                    }
                                })
                                .collect();
                            let vars = [x.clone(), y.clone()];
                            let a = eval.eval(&original, &vars, &vals, None);
                            let b = eval.eval(&normalized, &vars, &vals, None);
                            assert_eq!(*a.getConst::<bool>(), *b.getConst::<bool>());
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn equality_normalization_keeps_truth_orientation_and_real_operand_types() {
    let nm = NodeManager::new();
    let eval = Evaluator::new(None, None);
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let r = NodeManager::mkBoundVar("r", &nm.realType());
    let half = nm.mkConstReal(&Rational::new_frac(1, 2));
    let zero = nm.mkConstInt(&Rational::from(0));
    let two = nm.mkConstInt(&Rational::from(2));
    let mut negated = true;
    let conflict = nm.mkNode(Kind::ADD, (&x, &half)).eqNode(&ensureReal(&zero));
    assert!(!*normalizeEquality(&nm, &conflict, Some(&mut negated)).getConst::<bool>());
    assert!(!negated);
    let intlhs = nm.mkNode(Kind::MULT, (nm.mkConstInt(&Rational::from(-2)), &x));
    let real_lhs = nm.mkNode(
        Kind::ADD,
        (
            nm.mkNode(Kind::MULT, (nm.mkConstReal(&Rational::new_frac(-2, 3)), &r)),
            &x,
            &half,
        ),
    );
    for atom in [
        intlhs.eqNode(&two),
        ensureReal(&x).eqNode(&ensureReal(&two)),
        real_lhs.eqNode(&ensureReal(&zero)),
        x.eqNode(&x),
        half.eqNode(&half),
        nm.mkNode(Kind::ADD, (&x, &two))
            .eqNode(&nm.mkNode(Kind::ADD, (&two, &x))),
    ] {
        let normalized = normalizeEquality(&nm, &atom, Some(&mut negated));
        assert_eq!(normalizeEquality(&nm, &atom, None), normalized);
        normalized.getType(Some(true));
        if normalized.getKind() == Kind::EQUAL {
            assert_eq!(
                normalized[0].getType(None).isReal(),
                atom[0].getType(None).isReal()
            );
            assert_eq!(normalized[1].getType(None), normalized[0].getType(None));
        }
        for xv in -3..=3 {
            for rv in -3..=3 {
                let vars = [x.clone(), r.clone()];
                let vals = [
                    nm.mkConstInt(&Rational::from(xv)),
                    nm.mkConstReal(&Rational::new_frac(rv, 2)),
                ];
                let a = eval.eval(&atom, &vars, &vals, None);
                let b = eval.eval(&normalized, &vars, &vals, None);
                assert_eq!(*a.getConst::<bool>(), *b.getConst::<bool>());
                if !normalized.isConst() {
                    // The flag describes the sign of the scale between the
                    // differences, rather than negation of the equality.
                    let delta = nm.mkNode(Kind::SUB, (&atom[0], &atom[1]));
                    let norm_delta = nm.mkNode(Kind::SUB, (&normalized[0], &normalized[1]));
                    let old = eval.eval(&delta, &vars, &vals, None);
                    let new = eval.eval(&norm_delta, &vars, &vals, None);
                    let sign = old.getConst::<Rational>().sgn();
                    assert_eq!(
                        new.getConst::<Rational>().sgn(),
                        if negated { -sign } else { sign }
                    );
                }
            }
        }
    }
}

#[test]
fn decomposition_scales_nonconstant_coefficients_and_reports_sign() {
    let nm = NodeManager::new();
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let y = NodeManager::mkBoundVar("y", &nm.integerType());
    let lhs = nm.mkNode(
        Kind::ADD,
        (
            nm.mkNode(Kind::MULT, (nm.mkConstReal(&Rational::new_frac(-2, 3)), &x)),
            nm.mkNode(Kind::MULT, (nm.mkConstReal(&Rational::new_frac(4, 5)), &y)),
            nm.mkConstReal(&Rational::new_frac(7, 6)),
        ),
    );
    let mut sum = Sum::default();
    addToSum(&mut sum, &lhs, None);
    let mut negated = false;
    let (t, c) = decomposeSum(&nm, sum.clone(), Some(&mut negated), Some(true));
    assert!(negated);
    assert_eq!(*c.getConst::<Rational>(), Rational::new_frac(-35, 4));
    let eval = Evaluator::new(None, None);
    for xv in -2..=2 {
        for yv in -2..=2 {
            let v = eval.eval(
                &t,
                &[x.clone(), y.clone()],
                &[
                    nm.mkConstInt(&Rational::from(xv)),
                    nm.mkConstInt(&Rational::from(yv)),
                ],
                None,
            );
            assert_eq!(*v.getConst::<Rational>(), Rational::from(5 * xv - 6 * yv));
        }
    }
    let (t2, c2) = decomposeRelation(&nm, &lhs, &nm.mkConstInt(&Rational::from(0)));
    assert_eq!(*c2.getConst::<Rational>(), Rational::new_frac(-35, 4));
    let (tu, cu) = decomposeSum(&nm, sum, None, None);
    assert_eq!(tu, t2);
    assert_eq!(*cu.getConst::<Rational>(), Rational::new_frac(35, 4));
    let (empty, ec) = decomposeSum(&nm, Sum::default(), Some(&mut negated), Some(true));
    assert!(!negated);
    assert!(empty.getType(None).isInteger());
    assert!(ec.getType(None).isReal());
    assert!(
        collectSum(&nm, &Sum::default())
            .getConst::<Rational>()
            .isZero()
    );
}
