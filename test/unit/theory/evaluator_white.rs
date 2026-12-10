//! Port of test/unit/theory/evaluator_white.cpp.
//!
//! eikon: these tests use the evaluator without a rewriter and compare the
//! expected constants directly. Variables are public bound variables, since
//! mkVar is private; the evaluator treats both as variables. `loop`, whose
//! lambda applications need the UF and bit-vector rewriters, waits for them.
//! Additional regressions exercise the
//! no-rewriter contract and symbolic indexed applications.

use eikon::theory::builtin::generic_op::GenericOp;
use eikon::theory::evaluator::Evaluator;
use eikon::util::hash::HashMap;
use eikon::{BitVector, Kind, Node, NodeManager, Rational, String};

#[test]
fn simple() {
    let nm = NodeManager::new();
    let bv64Type = nm.mkBitVectorType(64);
    let w = NodeManager::mkBoundVar("w", &bv64Type);
    let x = NodeManager::mkBoundVar("x", &bv64Type);
    let y = NodeManager::mkBoundVar("y", &bv64Type);
    let z = NodeManager::mkBoundVar("z", &bv64Type);
    let zero = nm.mkConst(&BitVector::new(64, 0));
    let one = nm.mkConst(&BitVector::new(64, 1));
    // cvc5 explicitly casts this literal to unsigned int.
    let c1 = nm.mkConst(&BitVector::new(64, 0x2e75bce7u32));
    let t = nm.mkNode(Kind::ITE, (nm.mkNode(Kind::EQUAL, (&y, &one)), &x, &w));
    let r = Evaluator::new(None, None).eval(
        &t,
        &[w, x, y, z],
        &[c1.clone(), zero.clone(), one, c1],
        None,
    );
    assert_eq!(r, zero);
}

#[test]
fn strIdOf() {
    let nm = NodeManager::new();
    let a = nm.mkConst(&String::new_str("A", None));
    let empty = nm.mkConst(&String::new_str("", None));
    let one = nm.mkConstInt(&Rational::from(1));
    let two = nm.mkConstInt(&Rational::from(2));
    let eval = Evaluator::new(None, None);
    for (needle, start, expected) in [
        (&empty, &one, 1),
        (&a, &one, -1),
        (&empty, &two, -1),
        (&a, &two, -1),
    ] {
        let n = nm.mkNode(Kind::STRING_INDEXOF, (&a, needle, start));
        assert_eq!(
            eval.eval(&n, &[], &[], None),
            nm.mkConstInt(&Rational::from(expected))
        );
    }
}

#[test]
fn code() {
    let nm = NodeManager::new();
    for (s, expected) in [("A", 65), ("", -1)] {
        let n = nm.mkNode(Kind::STRING_TO_CODE, nm.mkConst(&String::new_str(s, None)));
        assert_eq!(
            Evaluator::new(None, None).eval(&n, &[], &[], None),
            nm.mkConstInt(&Rational::from(expected))
        );
    }
}

#[test]
fn visited_and_incomplete_evaluation() {
    let nm = NodeManager::new();
    let eval = Evaluator::new(None, None);
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let one = nm.mkConstInt(&Rational::from(1));
    let two = nm.mkConstInt(&Rational::from(2));
    let sum = nm.mkNode(Kind::ADD, (&x, &one));
    assert!(eval.eval(&sum, &[], &[], None).isNull());
    let mut visited = HashMap::default();
    visited.insert(x.clone(), two.clone());
    assert_eq!(
        eval.eval(&sum, &[], &[], Some(&visited)),
        nm.mkConstInt(&Rational::from(3))
    );
    // A visited value is evaluated under the same substitution.
    visited.clear();
    visited.insert(sum.clone(), x.clone());
    assert_eq!(
        eval.eval(&sum, &[x], std::slice::from_ref(&two), Some(&visited)),
        two
    );
    // There is no short-circuit evaluation of an unsupported branch.
    let t = nm.mkNode(Kind::ITE, (nm.mkConst(&true), &one, &sum));
    assert!(eval.eval(&t, &[], &[], None).isNull());
}

#[test]
fn symbolic_indices() {
    let nm = NodeManager::new();
    let bv = nm.mkConst(&BitVector::new(8, 0b10110110));
    let op = nm.mkConst(&GenericOp::new(Kind::BITVECTOR_EXTRACT));
    let one = nm.mkConstInt(&Rational::from(1));
    let two = nm.mkConstInt(&Rational::from(2));
    let high = nm.mkNode(Kind::ADD, (&two, &two));
    let n = nm.mkNode(
        Kind::APPLY_INDEXED_SYMBOLIC,
        vec![op.clone(), high, one.clone(), bv.clone()],
    );
    assert_eq!(n.getType(Some(true)), nm.mkBitVectorType(4));
    let concrete = GenericOp::getConcreteApp(&n);
    assert_eq!(concrete.getKind(), Kind::BITVECTOR_EXTRACT);
    assert_eq!(
        Evaluator::new(None, None).eval(&n, &[], &[], None),
        nm.mkConst(&BitVector::new(4, 0b1011))
    );
    for index in [-1i64, 1i64 << 32] {
        let invalid = nm.mkNode(
            Kind::APPLY_INDEXED_SYMBOLIC,
            vec![
                op.clone(),
                nm.mkConstInt(&Rational::from(index)),
                one.clone(),
                bv.clone(),
            ],
        );
        assert_eq!(GenericOp::getConcreteApp(&invalid), invalid);
        assert!(
            Evaluator::new(None, None)
                .eval(&invalid, &[], &[], None)
                .isNull()
        );
    }
    // A concrete operator with an invalid extract range is also left symbolic.
    let invalid = nm.mkNode(Kind::APPLY_INDEXED_SYMBOLIC, vec![op, one, two, bv]);
    assert_eq!(GenericOp::getConcreteApp(&invalid), invalid);
}

#[test]
fn real_constants_keep_their_type() {
    let nm = NodeManager::new();
    let one = nm.mkConstReal(&Rational::from(1));
    let sum = nm.mkNode(Kind::ADD, (&one, &one));
    let r: Node = Evaluator::new(None, None).eval(&sum, &[], &[], None);
    assert_eq!(r, nm.mkConstReal(&Rational::from(2)));
    assert_eq!(r.getKind(), Kind::CONST_RATIONAL);
}
