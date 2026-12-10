//! Polynomial normalization regressions; no upstream test-file counterpart.

use eikon::theory::arith::arith_poly_norm::PolyNorm;
use eikon::theory::evaluator::Evaluator;
use eikon::{BitVector, Kind, Node, NodeManager, Rational};

#[test]
fn arithmetic_normalization_preserves_exact_polynomial_values() {
    let nm = NodeManager::new();
    for real in [false, true] {
        let ty = if real {
            nm.realType()
        } else {
            nm.integerType()
        };
        let x = NodeManager::mkBoundVar("x", &ty);
        let y = NodeManager::mkBoundVar("y", &ty);
        let sum = nm.mkNode(Kind::ADD, (&x, &y));
        let diff = nm.mkNode(Kind::SUB, (&x, &y));
        let product = nm.mkNode(Kind::MULT, (&sum, &diff));
        let expanded = nm.mkNode(
            Kind::SUB,
            (
                nm.mkNode(Kind::MULT, (&x, &x)),
                nm.mkNode(Kind::NONLINEAR_MULT, (&y, &y)),
            ),
        );
        assert!(PolyNorm::isArithPolyNorm(&product, &expanded));
        let normal = PolyNorm::getPolyNorm(&product);
        assert_eq!(PolyNorm::getPolyNorm(&normal), normal);
        assert_eq!(PolyNorm::getPolyNorm(&product), normal);
        let eval = Evaluator::new(None, None);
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
                let vals = [
                    NodeManager::mkConstRealOrInt_type(&ty, &xv),
                    NodeManager::mkConstRealOrInt_type(&ty, &yv),
                ];
                let expected = &xv * &xv - &yv * &yv;
                for n in [&product, &expanded, &normal] {
                    let result = eval.eval(n, &[x.clone(), y.clone()], &vals, None);
                    assert!(!result.isNull());
                    assert_eq!(*result.getConst::<Rational>(), expected);
                }
            }
        }
        if real {
            let divisor = nm.mkConstReal(&Rational::new_frac(-2, 3));
            let div = nm.mkNode(Kind::DIVISION, (&product, divisor));
            let scaled = nm.mkNode(
                Kind::MULT,
                (nm.mkConstReal(&Rational::new_frac(-3, 2)), &expanded),
            );
            assert!(PolyNorm::isArithPolyNorm(&div, &scaled));
        }
    }
}

#[test]
fn bv_normalization_exhausts_small_widths_and_coefficient_overflow() {
    let nm = NodeManager::new();
    let eval = Evaluator::new(None, None);
    for width in 1..=4 {
        let ty = nm.mkBitVectorType(width);
        let x = NodeManager::mkBoundVar("x", &ty);
        let y = NodeManager::mkBoundVar("y", &ty);
        let sum = nm.mkNode(Kind::BITVECTOR_ADD, (&x, &y));
        let diff = nm.mkNode(
            Kind::BITVECTOR_ADD,
            (&x, nm.mkNode(Kind::BITVECTOR_NEG, &y)),
        );
        let product = nm.mkNode(Kind::BITVECTOR_MULT, (&sum, &diff));
        let expanded = nm.mkNode(
            Kind::BITVECTOR_ADD,
            (
                nm.mkNode(Kind::BITVECTOR_MULT, (&x, &x)),
                nm.mkNode(
                    Kind::BITVECTOR_NEG,
                    nm.mkNode(Kind::BITVECTOR_MULT, (&y, &y)),
                ),
            ),
        );
        assert!(PolyNorm::isArithPolyNorm(&product, &expanded));
        let normal = PolyNorm::getPolyNorm(&product);
        assert_eq!(PolyNorm::getPolyNorm(&normal), normal);
        let overflowing = nm.mkNode(
            Kind::BITVECTOR_MULT,
            (
                &x,
                nm.mkConst(&BitVector::new(width, 1u64 << (width - 1))),
                nm.mkConst(&BitVector::new(width, 2)),
            ),
        );
        let zero = nm.mkConst(&BitVector::new(width, 0));
        assert!(PolyNorm::isArithPolyNorm(&overflowing, &zero));
        let overflow_normal = PolyNorm::getPolyNorm(&overflowing);
        assert_eq!(PolyNorm::getPolyNorm(&overflow_normal), overflow_normal);
        let mask = (1u64 << width) - 1;
        for xv in 0..=mask {
            for yv in 0..=mask {
                let vals = [
                    nm.mkConst(&BitVector::new(width, xv)),
                    nm.mkConst(&BitVector::new(width, yv)),
                ];
                let expected = xv.wrapping_mul(xv).wrapping_sub(yv * yv) & mask;
                for n in [&product, &expanded, &normal] {
                    let result = eval.eval(n, &[x.clone(), y.clone()], &vals, None);
                    assert_eq!(
                        *result.getConst::<BitVector>(),
                        BitVector::new(width, expected)
                    );
                }
                assert_eq!(
                    eval.eval(&overflow_normal, &[x.clone(), y.clone()], &vals, None),
                    zero
                );
            }
        }
    }
}

#[test]
fn relation_scaling_respects_signs_and_bv_units() {
    let nm = NodeManager::new();
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let y = NodeManager::mkBoundVar("y", &nm.integerType());
    let one = nm.mkConstInt(&Rational::from(1));
    let lhs = nm.mkNode(Kind::ADD, (&x, one));
    let eval = Evaluator::new(None, None);
    for kind in [Kind::EQUAL, Kind::GEQ, Kind::GT, Kind::LEQ, Kind::LT] {
        let a = nm.mkNode(kind, (&lhs, &y));
        for c in [-3, 2, 5] {
            let coeff = nm.mkConstInt(&Rational::from(c));
            let b = nm.mkNode(
                kind,
                (
                    nm.mkNode(Kind::MULT, (&coeff, &lhs)),
                    nm.mkNode(Kind::MULT, (&coeff, &y)),
                ),
            );
            let (mut ca, mut cb) = (Rational::from(7), Rational::from(11));
            let success = PolyNorm::isArithPolyNormRel(&a, &b, &mut ca, &mut cb);
            assert_eq!(success, c > 0 || kind == Kind::EQUAL);
            if success {
                let premise = PolyNorm::getArithPolyNormRelPremise(&a, &b, &ca, &cb);
                assert!(PolyNorm::isArithPolyNorm(&premise[0], &premise[1]));
                assert!(premise.getType(Some(true)).isBoolean());
                for xv in -3..=3 {
                    for yv in -3..=3 {
                        let vals = [
                            nm.mkConstInt(&Rational::from(xv)),
                            nm.mkConstInt(&Rational::from(yv)),
                        ];
                        assert_eq!(
                            eval.eval(&a, &[x.clone(), y.clone()], &vals, None),
                            eval.eval(&b, &[x.clone(), y.clone()], &vals, None)
                        );
                    }
                }
            }
        }
    }
    for width in 1..=4 {
        let ty = nm.mkBitVectorType(width);
        let x = NodeManager::mkBoundVar("x", &ty);
        let y = NodeManager::mkBoundVar("y", &ty);
        let a = x.eqNode(&y);
        for c in [2, 3] {
            let coeff = nm.mkConst(&BitVector::new(width, c));
            let b = nm
                .mkNode(Kind::BITVECTOR_MULT, (&coeff, &x))
                .eqNode(&nm.mkNode(Kind::BITVECTOR_MULT, (&coeff, &y)));
            let (mut ca, mut cb) = (Rational::from(7), Rational::from(11));
            let success = PolyNorm::isArithPolyNormRel(&a, &b, &mut ca, &mut cb);
            assert_eq!(success, c == 3);
            if success {
                let premise = PolyNorm::getArithPolyNormRelPremise(&a, &b, &ca, &cb);
                assert!(PolyNorm::isArithPolyNorm(&premise[0], &premise[1]));
                assert!(premise.getType(Some(true)).isBoolean());
                for xv in 0..1u64 << width {
                    for yv in 0..1u64 << width {
                        let vals = [
                            nm.mkConst(&BitVector::new(width, xv)),
                            nm.mkConst(&BitVector::new(width, yv)),
                        ];
                        assert_eq!(
                            eval.eval(&a, &[x.clone(), y.clone()], &vals, None),
                            eval.eval(&b, &[x.clone(), y.clone()], &vals, None)
                        );
                    }
                }
            }
        }
    }
    let real_a = nm
        .mkNode(Kind::TO_REAL, &x)
        .eqNode(&nm.mkNode(Kind::TO_REAL, &y));
    let (mut ca, mut cb) = (Rational::from(0), Rational::from(0));
    let int_a = x.eqNode(&y);
    assert!(PolyNorm::isArithPolyNormRel(
        &int_a, &real_a, &mut ca, &mut cb
    ));
    let premise = PolyNorm::getArithPolyNormRelPremise(&int_a, &real_a, &ca, &cb);
    assert_eq!(premise[0][1].getKind(), Kind::TO_REAL);
    assert!(premise.getType(Some(true)).isBoolean());
}

#[test]
fn polynomial_operations_preserve_cancellation_and_output_parameters() {
    let nm = NodeManager::new();
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let y = NodeManager::mkBoundVar("y", &nm.integerType());
    let mut p = PolyNorm::default();
    p.addMonomial(&x, &Rational::from(3), None);
    p.addMonomial(&y, &Rational::from(-8), None);
    let mut c = Rational::from(17);
    assert!(!p.isConstant(&mut c));
    assert_eq!(c, Rational::from(17));
    let mut q = p.clone();
    q.mulCoeffs(&Rational::from(-2));
    assert!(p.isEqualMod(&q, &mut c));
    assert_eq!(c, Rational::new_frac(-1, 2));
    q.addMonomial(&Node::null(), &Rational::from(1), None);
    c = Rational::from(17);
    assert!(!p.isEqualMod(&q, &mut c));
    assert_eq!(c, Rational::from(17));
    p.modCoeffs(&Rational::from(8));
    q.clear();
    q.addMonomial(&x, &Rational::from(3), None);
    assert!(p.isEqual(&q));
    p.subtract(&q);
    assert!(p.empty());
    assert!(p.isConstant(&mut c));
    assert_eq!(c, Rational::from(0));
    q.multiply(&p);
    assert!(q.empty());
    p.addMonomial(&x, &Rational::from(3), None);
    p.addMonomial(&x, &Rational::from(3), Some(true));
    assert!(p.empty());
    p.addMonomial(&Node::null(), &Rational::from(5), None);
    p.multiplyMonomial(&Node::null(), &Rational::from(-2));
    assert!(p.isConstant(&mut c));
    assert_eq!(c, Rational::from(-10));
    p.mulCoeffs(&Rational::from(0));
    assert!(p.empty());
}

#[test]
fn mixed_arithmetic_monomials_keep_valid_real_promotion() {
    let nm = NodeManager::new();
    let i = NodeManager::mkBoundVar("i", &nm.integerType());
    let r = NodeManager::mkBoundVar("r", &nm.realType());
    let n = nm.mkNode(
        Kind::NEG,
        nm.mkNode(
            Kind::ADD,
            (
                nm.mkNode(Kind::MULT, (&r, &r)),
                nm.mkNode(Kind::TO_REAL, &i),
            ),
        ),
    );
    assert!(n.getType(Some(true)).isReal());
    let normal = PolyNorm::getPolyNorm(&n);
    assert!(normal.getType(Some(true)).isReal());
    assert!(PolyNorm::isArithPolyNorm(&n, &normal));
    for iv in -3..=3 {
        for rv in -3..=3 {
            let rv = Rational::new_frac(rv, 2);
            let vals = [nm.mkConstInt(&Rational::from(iv)), nm.mkConstReal(&rv)];
            let value =
                Evaluator::new(None, None).eval(&normal, &[i.clone(), r.clone()], &vals, None);
            assert_eq!(
                *value.getConst::<Rational>(),
                -(&rv * &rv + Rational::from(iv))
            );
        }
    }
}

#[test]
fn opaque_leaves_zero_division_and_deep_dags() {
    let nm = NodeManager::new();
    let string = nm.mkConst(&eikon::String::new_str("opaque", None));
    assert!(
        PolyNorm::mkPolyNorm(&string)
            .toNode(&string.getType(None))
            .isNull()
    );
    assert_eq!(PolyNorm::getPolyNorm(&string), string);
    assert_eq!(PolyNorm::getPolyNorm(&string), string);
    let x = NodeManager::mkBoundVar("x", &nm.realType());
    let zero = nm.mkConstReal(&Rational::from(0));
    let div = nm.mkNode(Kind::DIVISION, (&x, &zero));
    assert_eq!(PolyNorm::getPolyNorm(&div), div);
    assert!(!PolyNorm::isArithPolyNorm(&div, &x));
    let one = nm.mkConstReal(&Rational::from(1));
    let mut n = x.clone();
    for _ in 0..2000 {
        n = nm.mkNode(Kind::ADD, (&n, &one));
    }
    let normal = PolyNorm::getPolyNorm(&n);
    let expected = nm.mkNode(Kind::ADD, (&x, nm.mkConstReal(&Rational::from(2000))));
    assert!(PolyNorm::isArithPolyNorm(&normal, &expected));
    let result = Evaluator::new(None, None).eval(
        &normal,
        &[x],
        &[nm.mkConstReal(&Rational::from(-7))],
        None,
    );
    assert_eq!(*result.getConst::<Rational>(), Rational::from(1993));
}
