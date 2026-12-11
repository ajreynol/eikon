//! Port of test/unit/theory/evaluator_white.cpp.
//!
//! eikon: these tests use the evaluator without a rewriter and compare the
//! expected constants directly. Variables are public bound variables, since
//! mkVar is private; the evaluator treats both as variables. `loop` uses
//! UF and BV rewriting and checks the upstream rewrite-after-substitution
//! comparison directly.
//! Additional regressions exercise the
//! no-rewriter contract and symbolic indexed applications.

use std::rc::Rc;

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
fn r#loop() {
    use eikon::BitVectorExtract;
    use eikon::theory::booleans::theory_bool_rewriter::TheoryBoolRewriter;
    use eikon::theory::builtin::theory_builtin_rewriter::TheoryBuiltinRewriter;
    use eikon::theory::bv::theory_bv_rewriter::TheoryBVRewriter;
    use eikon::theory::rewriter::Rewriter;
    use eikon::theory::theory_id::*;
    use eikon::theory::uf::theory_uf_rewriter::TheoryUfRewriter;
    let nm = NodeManager::new();
    let builtin = Rc::new(TheoryBuiltinRewriter::new(&nm));
    let boolean = Rc::new(TheoryBoolRewriter::new(&nm));
    let uf = Rc::new(TheoryUfRewriter::new(&nm));
    let bv = Rc::new(TheoryBVRewriter::new(&nm));
    let rr = Rewriter::new(&nm);
    for i in 0..THEORY_LAST.0 {
        rr.registerTheoryRewriter(TheoryId(i), Some(builtin.clone()));
    }
    rr.registerTheoryRewriter(THEORY_BOOL, Some(boolean.clone()));
    rr.registerTheoryRewriter(THEORY_UF, Some(uf.clone()));
    rr.registerTheoryRewriter(THEORY_BV, Some(bv.clone()));
    let bv64Type = nm.mkBitVectorType(64);
    let w = NodeManager::mkBoundVar("w", &bv64Type);
    let x = NodeManager::mkBoundVar("x", &bv64Type);
    let zero = nm.mkConst(&BitVector::new(1, 0));
    let one = nm.mkConst(&BitVector::new(64, 1));
    let c = nm.mkConst(&BitVector::new(64, 0x5ee6c154u32));
    let extract = nm.mkNode(&nm.mkConst(&BitVectorExtract::new(62, 0)), &w);
    let lbody = nm.mkNode(Kind::BITVECTOR_CONCAT, (&extract, &zero));
    let lambda = nm.mkNode(Kind::LAMBDA, (nm.mkNode(Kind::BOUND_VAR_LIST, w), lbody));
    let t = nm.mkNode(
        Kind::BITVECTOR_AND,
        (
            nm.mkNode(Kind::APPLY_UF, (&lambda, one)),
            nm.mkNode(Kind::APPLY_UF, (&lambda, &x)),
        ),
    );
    let r = Evaluator::new(Some(&rr), None).eval(
        &t,
        std::slice::from_ref(&x),
        std::slice::from_ref(&c),
        None,
    );
    assert_eq!(r, rr.rewrite(&t.substitute(&x, &c, None)));
    assert_eq!(r, nm.mkConst(&BitVector::new(64, 0)));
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

/// See "The evaluator takes the start of str.indexof modulo 2^32" in
/// docs/cvc5-changes.md.
#[test]
fn indexof_start_beyond_32_bits() {
    let nm = NodeManager::new();
    let ab = nm.mkConst(&String::new_str("AB", None));
    let b = nm.mkConst(&String::new_str("B", None));
    let empty = nm.mkConst(&String::new_str("", None));
    let eval = Evaluator::new(None, None);
    let indexof = |t: &Node, start: i64| {
        let start = nm.mkConstInt(&Rational::from(start));
        let n = nm.mkNode(Kind::STRING_INDEXOF, (&ab, t, &start));
        eval.eval(&n, &[], &[], None)
    };
    let int = |i: i64| nm.mkConstInt(&Rational::from(i));
    for (start, ofB, ofEmpty) in [
        (-1, -1, -1),
        (0, 1, 0),
        (1, 1, 1),
        (2, -1, 2),
        (3, -1, -1),
        (1 << 32, -1, -1),
        ((1 << 32) + 1, -1, -1),
    ] {
        assert_eq!(indexof(&b, start), int(ofB), "{start}");
        assert_eq!(indexof(&empty, start), int(ofEmpty), "{start}");
    }
}
