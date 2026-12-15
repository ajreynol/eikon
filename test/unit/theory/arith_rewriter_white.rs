//! Arithmetic-rewriter regressions; no upstream test-file counterpart.

use std::rc::Rc;

use eikon::expr::algorithm::flatten::canFlatten;
use eikon::theory::arith::arith_rewriter::{ArithRewriter, flattenAndCollectSum};
use eikon::theory::booleans::theory_bool_rewriter::TheoryBoolRewriter;
use eikon::theory::builtin::theory_builtin_rewriter::TheoryBuiltinRewriter;
use eikon::theory::bv::theory_bv_rewriter::TheoryBVRewriter;
use eikon::theory::evaluator::Evaluator;
use eikon::theory::rewriter::Rewriter;
use eikon::theory::theory_id::*;
use eikon::theory::theory_rewriter::{
    REWRITE_AGAIN_FULL, REWRITE_DONE, TheoryRewriteCtx, TheoryRewriter,
};
use eikon::theory::uf::theory_uf_rewriter::TheoryUfRewriter;
use eikon::{BitVector, Divisible, Integer, Kind, NodeManager, ProofRewriteRule, Rational};

fn with_rewriter(f: impl FnOnce(&NodeManager, &ArithRewriter, &Rewriter)) {
    let nm = NodeManager::new();
    let builtin = Rc::new(TheoryBuiltinRewriter::new(&nm));
    let boolean = Rc::new(TheoryBoolRewriter::new(&nm));
    let uf = Rc::new(TheoryUfRewriter::new(&nm));
    let bv = Rc::new(TheoryBVRewriter::new(&nm));
    let arith = Rc::new(ArithRewriter::new(&nm, &std::rc::Weak::new()));
    let rr = Rewriter::new(&nm);
    for i in 0..THEORY_LAST.0 {
        rr.registerTheoryRewriter(TheoryId(i), Some(builtin.clone()));
    }
    rr.registerTheoryRewriter(THEORY_BOOL, Some(boolean.clone()));
    rr.registerTheoryRewriter(THEORY_UF, Some(uf.clone()));
    rr.registerTheoryRewriter(THEORY_BV, Some(bv.clone()));
    rr.registerTheoryRewriter(THEORY_ARITH, Some(arith.clone()));
    f(&nm, &arith, &rr);
}

#[test]
fn string_entailment_named_rules_normalize_guard_and_dispatch() {
    with_rewriter(|nm, arith, rr| {
        use ProofRewriteRule::*;
        let s = NodeManager::mkBoundVar("s", &nm.stringType());
        let t = NodeManager::mkBoundVar("t", &nm.stringType());
        let x = NodeManager::mkBoundVar("x", &nm.integerType());
        let zero = nm.mkConstInt(&Rational::from(0));
        let one = nm.mkConstInt(&Rational::from(1));
        let minus = nm.mkConstInt(&Rational::from(-1));
        let len = nm.mkNode(Kind::STRING_LENGTH, &s);
        let cat = nm.mkNode(
            Kind::STRING_LENGTH,
            nm.mkNode(Kind::STRING_CONCAT, (&s, &t)),
        );
        let pred = nm.mkNode(Kind::GEQ, (&cat, &len));
        assert_eq!(
            arith.rewriteViaRule(MACRO_ARITH_STRING_PRED_ENTAIL, &pred),
            nm.mkConst(&true)
        );
        assert_eq!(
            rr.rewriteViaRule(MACRO_ARITH_STRING_PRED_ENTAIL, &pred),
            nm.mkConst(&true)
        );
        for ctx in [
            TheoryRewriteCtx::PRE_DSL,
            TheoryRewriteCtx::DSL_SUBCALL,
            TheoryRewriteCtx::POST_DSL,
        ] {
            let expected = if ctx != TheoryRewriteCtx::POST_DSL {
                MACRO_ARITH_STRING_PRED_ENTAIL
            } else {
                NONE
            };
            assert_eq!(arith.findRule(&pred, &nm.mkConst(&true), ctx), expected);
            assert_eq!(rr.findRule(&pred, &nm.mkConst(&true), ctx), expected);
        }
        let impossible = nm.mkNode(Kind::EQUAL, (&len, &minus));
        assert_eq!(
            arith.rewriteViaRule(MACRO_ARITH_STRING_PRED_ENTAIL, &impossible),
            nm.mkConst(&false)
        );
        let strict = nm.mkNode(Kind::LT, (&minus, &len));
        assert_eq!(
            arith.rewriteViaRule(MACRO_ARITH_STRING_PRED_ENTAIL, &strict),
            nm.mkConst(&true)
        );
        let same = nm.mkNode(Kind::EQUAL, (&len, &len));
        assert!(
            arith
                .rewriteViaRule(MACRO_ARITH_STRING_PRED_ENTAIL, &same)
                .isNull()
        );
        let simple = nm.mkNode(Kind::GEQ, (&len, &zero));
        assert_eq!(
            arith.rewriteViaRule(ARITH_STRING_PRED_ENTAIL, &simple),
            nm.mkConst(&true)
        );
        assert!(
            arith
                .rewriteViaRule(ARITH_STRING_PRED_SAFE_APPROX, &simple)
                .isNull()
        );
        let stoi = nm.mkNode(Kind::STRING_STOI, &s);
        let approx = nm.mkNode(Kind::GEQ, (nm.mkNode(Kind::ADD, (&one, &stoi)), &zero));
        assert_eq!(
            arith.rewriteViaRule(ARITH_STRING_PRED_SAFE_APPROX, &approx),
            nm.mkNode(Kind::GEQ, (nm.mkNode(Kind::ADD, (&one, &minus)), &zero))
        );
        for rule in [ARITH_STRING_PRED_ENTAIL, ARITH_STRING_PRED_SAFE_APPROX] {
            assert!(
                arith
                    .rewriteViaRule(rule, &nm.mkNode(Kind::LEQ, (&len, &zero)))
                    .isNull()
            );
            assert!(
                arith
                    .rewriteViaRule(rule, &nm.mkNode(Kind::GEQ, (&len, &one)))
                    .isNull()
            );
        }
        let unknown = nm.mkNode(Kind::GEQ, (&x, &zero));
        assert!(
            arith
                .rewriteViaRule(MACRO_ARITH_STRING_PRED_ENTAIL, &unknown)
                .isNull()
        );
        // The pinned C++ builds a malformed GEQ(null, 0) here.
        assert!(
            arith
                .rewriteViaRule(ARITH_STRING_PRED_SAFE_APPROX, &unknown)
                .isNull()
        );
        let real = nm.mkNode(
            Kind::GEQ,
            (
                nm.mkNode(Kind::TO_REAL, &len),
                nm.mkConstReal(&Rational::from(0)),
            ),
        );
        assert!(
            arith
                .rewriteViaRule(MACRO_ARITH_STRING_PRED_ENTAIL, &real)
                .isNull()
        );
    });
}

#[test]
fn flattening_preserves_order_appends_and_counts_shared_dags() {
    with_rewriter(|nm, _, rr| {
        let x = NodeManager::mkBoundVar("x", &nm.integerType());
        let y = NodeManager::mkBoundVar("y", &nm.integerType());
        let z = NodeManager::mkBoundVar("z", &nm.integerType());
        let nested = nm.mkNode(Kind::ADD, (&x, nm.mkNode(Kind::ADD, (&y, &z))));
        assert!(canFlatten(&nested, &[]));
        assert!(!canFlatten(&nested, &[Kind::MULT]));
        let mut leaves = vec![(*x).clone()];
        nested.flatten(&mut leaves, &[]);
        assert_eq!(
            leaves,
            [(*x).clone(), (*x).clone(), (*y).clone(), (*z).clone()]
        );
        assert_eq!(nm.flatten(&nested, &[]), nm.mkNode(Kind::ADD, (&x, &y, &z)));
        let mut counts = vec![];
        assert!(!flattenAndCollectSum(&x, &mut counts, &[]));
        assert!(counts.is_empty());
        let mut dag = x.clone();
        for _ in 0..300 {
            dag = nm.mkNode(Kind::ADD, (&dag, &dag));
        }
        assert!(flattenAndCollectSum(&dag, &mut counts, &[Kind::ADD]));
        let power = Rational::from(Integer::from(2).pow(300));
        assert_eq!(counts, vec![((*x).clone(), power.clone())]);
        let normal = rr.rewrite(&dag);
        assert_eq!(normal.getKind(), Kind::MULT);
        assert_eq!(*normal[0].getConst::<Rational>(), power);
        assert_eq!(normal[1], *x);
        assert_eq!(rr.rewrite(&normal), normal);
    });
}

#[test]
fn normalized_polynomials_preserve_values_and_types_under_substitutions() {
    with_rewriter(|nm, _, rr| {
        let x = NodeManager::mkBoundVar("x", &nm.integerType());
        let r = NodeManager::mkBoundVar("r", &nm.realType());
        let one = nm.mkConstInt(&Rational::from(1));
        let half = nm.mkConstReal(&Rational::new_frac(1, 2));
        let cast = nm.mkNode(Kind::TO_REAL, &x);
        let sum = nm.mkNode(Kind::ADD, (&x, &one));
        let product = nm.mkNode(Kind::MULT, (&sum, nm.mkNode(Kind::ADD, (&r, &half))));
        let cancel = nm.mkNode(Kind::SUB, (&product, &product));
        let div = nm.mkNode(Kind::DIVISION, (&product, &half));
        let expressions = [
            product,
            cancel,
            div,
            nm.mkNode(Kind::ADD, (&cast, nm.mkNode(Kind::NEG, &r), &cast)),
            nm.mkNode(Kind::TO_INTEGER, nm.mkNode(Kind::ADD, (&r, &half))),
            nm.mkNode(Kind::ABS, nm.mkNode(Kind::SUB, (&cast, &r))),
            nm.mkNode(Kind::MULT, (&r, nm.mkConstInt(&Rational::from(0)))),
            nm.mkNode(Kind::IS_INTEGER, &cast),
        ];
        let eval = Evaluator::new(None, None);
        for original in expressions {
            let normalized = rr.rewrite(&original);
            assert_eq!(normalized.getType(Some(true)), original.getType(Some(true)));
            assert_eq!(rr.rewrite(&normalized), normalized);
            for xv in -3..=3 {
                for rv in -3..=3 {
                    let vars = [x.clone(), r.clone()];
                    let vals = [
                        nm.mkConstInt(&Rational::from(xv)),
                        nm.mkConstReal(&Rational::new_frac(rv, 3)),
                    ];
                    let a = eval.eval(&original, &vars, &vals, None);
                    let b = eval.eval(&normalized, &vars, &vals, None);
                    assert_eq!(a, b, "{original:?} versus {normalized:?}");
                }
            }
        }
    });
}

#[test]
fn integer_division_modulus_and_internal_powers_match_exact_arithmetic() {
    with_rewriter(|nm, arith, rr| {
        let x = NodeManager::mkBoundVar("x", &nm.integerType());
        let zero = nm.mkConstInt(&Rational::from(0));
        for a in -9i32..=9 {
            for b in -4i32..=4 {
                let num = nm.mkConstInt(&Rational::from(a));
                let den = nm.mkConstInt(&Rational::from(b));
                for k in [Kind::INTS_DIVISION_TOTAL, Kind::INTS_MODULUS_TOTAL] {
                    let n = nm.mkNode(k, (&num, &den));
                    let result = rr.rewrite(&n);
                    let expected = if b == 0 {
                        if k == Kind::INTS_MODULUS_TOTAL { a } else { 0 }
                    } else if k == Kind::INTS_MODULUS_TOTAL {
                        a.rem_euclid(b.abs())
                    } else {
                        (a - a.rem_euclid(b.abs())) / b
                    };
                    assert_eq!(*result.getConst::<Rational>(), Rational::from(expected));
                }
            }
        }
        assert_eq!(
            rr.rewrite(&nm.mkNode(Kind::INTS_MODULUS_TOTAL, (&x, &zero))),
            x
        );
        assert_eq!(
            rr.rewrite(&nm.mkNode(Kind::INTS_DIVISION_TOTAL, (&x, &zero))),
            zero
        );
        let partial = nm.mkNode(Kind::INTS_DIVISION, (&x, &zero));
        assert_eq!(rr.rewrite(&partial), partial);
        for n in -3i32..=20 {
            let c = nm.mkConstInt(&Rational::from(n));
            assert_eq!(
                *rr.rewrite(&nm.mkNode(Kind::INTS_ISPOW2, &c))
                    .getConst::<bool>(),
                n > 0 && (n & (n - 1)) == 0
            );
            let log = if n <= 0 {
                0
            } else {
                (31 - (n as u32).leading_zeros()) as i32
            };
            assert_eq!(
                *rr.rewrite(&nm.mkNode(Kind::INTS_LOG2, &c))
                    .getConst::<Rational>(),
                Rational::from(log)
            );
            let power = if n < 0 {
                Integer::from(0)
            } else {
                Integer::from(2).pow(n as u32)
            };
            assert_eq!(
                *rr.rewrite(&nm.mkNode(Kind::POW2, &c))
                    .getConst::<Rational>(),
                Rational::from(power)
            );
        }
        let d = nm.mkConst(&Divisible::new(&Integer::from(3)));
        for n in -6..=6 {
            let term = nm.mkNode(&d, nm.mkConstInt(&Rational::from(n)));
            assert_eq!(*rr.rewrite(&term).getConst::<bool>(), n % 3 == 0);
        }
        assert_eq!(
            arith
                .preRewrite(&nm.mkNode(Kind::INTS_DIVISION_TOTAL, (&x, &zero)))
                .d_status,
            REWRITE_DONE
        );
        assert_eq!(
            arith
                .postRewrite(&nm.mkNode(Kind::INTS_DIVISION_TOTAL, (&x, &zero)))
                .d_status,
            REWRITE_AGAIN_FULL
        );
    });
}

#[test]
fn equalities_keep_terms_while_named_rules_tighten_integer_constraints() {
    with_rewriter(|nm, arith, rr| {
        let x = NodeManager::mkBoundVar("x", &nm.integerType());
        let one = nm.mkConstInt(&Rational::from(1));
        let two = nm.mkConstInt(&Rational::from(2));
        let lhs = nm.mkNode(Kind::ADD, (&x, &one));
        let eq = lhs.eqNode(&two);
        let rewritten = rr.rewrite(&eq);
        assert_eq!(rewritten.getKind(), Kind::EQUAL);
        let rewritten_lhs = rr.rewrite(&lhs);
        assert!(
            (rewritten[0] == *rewritten_lhs && rewritten[1] == *two)
                || (rewritten[1] == *rewritten_lhs && rewritten[0] == *two)
        );
        assert_eq!(arith.rewriteEqualityExt(&rewritten), x.eqNode(&one));
        let twice = nm.mkNode(Kind::MULT, (&two, &x));
        let impossible = twice.eqNode(&one);
        let id = ProofRewriteRule::MACRO_ARITH_INT_EQ_CONFLICT;
        let result = arith.rewriteViaRule(id, &impossible);
        assert!(!*result.getConst::<bool>());
        assert_eq!(
            arith.findRule(&impossible, &result, TheoryRewriteCtx::DSL_SUBCALL),
            id
        );
        assert!(arith.rewriteViaRule(id, &eq).isNull());
        assert!(!*rr.rewrite(&impossible).getConst::<bool>());
        let bound = nm.mkNode(Kind::GEQ, (&twice, &one));
        let tight = arith.rewriteViaRule(ProofRewriteRule::MACRO_ARITH_INT_GEQ_TIGHTEN, &bound);
        assert_eq!(tight, nm.mkNode(Kind::GEQ, (&x, &one)));
    });
}

#[test]
fn inequality_to_bitvector_keeps_both_boundary_guards() {
    with_rewriter(|nm, arith, _| {
        let x = NodeManager::mkBoundVar("x", &nm.mkBitVectorType(4));
        let asint = nm.mkNode(Kind::BITVECTOR_UBV_TO_INT, &x);
        let eval = Evaluator::new(None, None);
        for bound in [-1, 0, 1, 15, 16, 17] {
            let c = nm.mkConstInt(&Rational::from(bound));
            for (a, b) in [(&asint, &c), (&c, &asint)] {
                let original = nm.mkNode(Kind::GEQ, (a, b));
                let result = arith.rewriteIneqToBv(&original);
                assert_eq!(result.getKind(), Kind::ITE);
                for v in 0..16 {
                    let vals = [nm.mkConst(&BitVector::new(4, v))];
                    assert_eq!(
                        eval.eval(&original, std::slice::from_ref(&x), &vals, None),
                        eval.eval(&result, std::slice::from_ref(&x), &vals, None)
                    );
                }
            }
        }
    });
}
