//! Arithmetic-addition regressions; no upstream test-file counterpart.

use eikon::base::ostream::stringstream;
use eikon::theory::arith::rewriter::addition::*;
use eikon::theory::evaluator::Evaluator;
use eikon::{Kind, Node, NodeManager, Rational, RealAlgebraicNumber, TNode, stream};

fn ran(n: i32, d: i32) -> RealAlgebraicNumber {
    RealAlgebraicNumber::from(Rational::new_frac(n, d))
}

#[test]
fn accumulation_combines_cancels_orders_and_strips_casts() {
    let nm = NodeManager::new();
    let i = NodeManager::mkBoundVar("i", &nm.integerType());
    let r = NodeManager::mkBoundVar("r", &nm.realType());
    let half = nm.mkConstReal(&Rational::new_frac(1, 2));
    let minus = nm.mkConstInt(&Rational::from(-1));
    let one = nm.mkConstInt(&Rational::from(1));
    let twice = nm.mkNode(Kind::ADD, (&i, &i));
    let nested = nm.mkNode(Kind::ADD, (&half, &r, &twice));
    let mut sum = Sum::default();
    addToSum(&mut sum, &nested, None);
    let keys: Vec<_> = sum.keys().map(|k| k.0.clone()).collect();
    assert_eq!(keys, [one.clone(), r.clone(), i.clone()]);
    assert_eq!(sum[&SumKey(i.clone())], ran(2, 1));
    addToSum(&mut sum, &twice, Some(true));
    assert!(!sum.contains_key(&SumKey(i.clone())));
    addToSum(&mut sum, &r, Some(true));
    assert_eq!(collectSum(&nm, &sum), half);
    let mut out = stringstream::new();
    stream!(&mut out, &sum);
    assert_eq!(out.str(), "1/2");
    addToSum(&mut sum, &half, Some(true));
    assert!(sum.is_empty());
    assert_eq!(collectSum(&nm, &sum), nm.mkConstInt(&Rational::from(0)));

    let cast = nm.mkNode(Kind::TO_REAL, &i);
    let cast_one = nm.mkNode(Kind::TO_REAL, &one);
    let mixed = nm.mkNode(Kind::MULT, (&half, &cast_one, &cast));
    addToSumNoMixed(&mut sum, &mixed, None);
    assert_eq!(sum[&SumKey(i.clone())], ran(1, 2));
    assert!(isIntegral(&sum));
    addToSumNoMixed(&mut sum, &nm.mkNode(Kind::TO_REAL, &twice), Some(true));
    assert_eq!(sum[&SumKey(i.clone())], ran(-3, 2));
    let product = nm.mkNode(Kind::NONLINEAR_MULT, (&minus, &i, &i));
    let mut coeff = ran(3, 2);
    addMonomialToSum(&mut sum, &product, &mut coeff);
    assert_eq!(coeff, ran(-3, 2));
    let square = nm.mkNode(Kind::NONLINEAR_MULT, (&i, &i));
    assert_eq!(sum[&SumKey(square)], coeff);
    // Adding a zero-coefficient monomial changes the caller's coefficient,
    // but inserts no map entry.
    let zero_product = nm.mkNode(Kind::MULT, (nm.mkConstInt(&Rational::from(0)), &r));
    addMonomialToSum(&mut sum, &zero_product, &mut coeff);
    assert!(coeff.isZero());
    assert_eq!(sum.len(), 2);
}

#[test]
fn integral_means_scalable_to_integer_and_respects_opaque_real_leaves() {
    let nm = NodeManager::new();
    let i = NodeManager::mkBoundVar("i", &nm.integerType());
    let r = NodeManager::mkBoundVar("r", &nm.realType());
    let half = nm.mkConstReal(&Rational::new_frac(1, 2));
    let mut sum = Sum::default();
    assert!(isIntegral(&sum));
    let sub = nm.mkNode(Kind::SUB, (&half, &i));
    let neg = nm.mkNode(Kind::NEG, &sub);
    addToSum(&mut sum, &nm.mkNode(Kind::MULT, (&half, &neg)), None);
    assert!(isIntegral(&sum));
    addToSum(&mut sum, &nm.mkNode(Kind::TO_REAL, &i), None);
    assert!(!isIntegral(&sum));
    sum.clear();
    addToSumNoMixed(&mut sum, &nm.mkNode(Kind::TO_REAL, &i), None);
    assert!(isIntegral(&sum));
    addToSum(&mut sum, &r, None);
    assert!(!isIntegral(&sum));
}

#[test]
fn distribution_preserves_exact_values_and_cancels_identical_products() {
    let nm = NodeManager::new();
    let i = NodeManager::mkBoundVar("i", &nm.integerType());
    let r = NodeManager::mkBoundVar("r", &nm.realType());
    let one = nm.mkConstInt(&Rational::from(1));
    let minus = nm.mkConstInt(&Rational::from(-1));
    let half = nm.mkConstReal(&Rational::new_frac(1, 2));
    let eval = Evaluator::new(None, None);
    let sums = [
        nm.mkNode(Kind::ADD, (&i, &one)),
        nm.mkNode(Kind::ADD, (&r, &half)),
    ];
    let cancel = nm.mkNode(Kind::ADD, (&i, nm.mkNode(Kind::MULT, (&minus, &i))));
    let cases = [
        vec![],
        vec![i.clone()],
        vec![half.clone(), i.clone(), r.clone()],
        vec![sums[0].clone(), sums[1].clone()],
        vec![sums[1].clone(), i.clone(), sums[0].clone(), half.clone()],
        vec![sums[0].clone(), sums[0].clone(), sums[1].clone()],
        vec![cancel, sums[1].clone()],
    ];
    for factors in cases {
        let tn: Vec<TNode> = factors.iter().map(TNode::from).collect();
        let distributed = distributeMultiplication(&nm, &tn);
        let original = match factors.len() {
            0 => one.clone(),
            1 => factors[0].clone(),
            _ => nm.mkNode(Kind::MULT, &factors),
        };
        assert!(distributed.getType(Some(true)).isRealOrInt());
        for iv in -3..=3 {
            for rv in -3..=3 {
                let vals = [
                    nm.mkConstInt(&Rational::from(iv)),
                    nm.mkConstReal(&Rational::new_frac(rv, 3)),
                ];
                let vars: [Node; 2] = [i.clone(), r.clone()];
                let a = eval.eval(&original, &vars, &vals, None);
                let b = eval.eval(&distributed, &vars, &vals, None);
                assert_eq!(*a.getConst::<Rational>(), *b.getConst::<Rational>());
            }
        }
    }
}
