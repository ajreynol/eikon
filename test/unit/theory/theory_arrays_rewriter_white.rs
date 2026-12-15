//! Array-rewriter regressions; no upstream test-file counterpart.

use std::rc::Rc;

use eikon::theory::arith::arith_rewriter::ArithRewriter;
use eikon::theory::arrays::theory_arrays_rewriter::TheoryArraysRewriter;
use eikon::theory::booleans::theory_bool_rewriter::TheoryBoolRewriter;
use eikon::theory::builtin::theory_builtin_rewriter::TheoryBuiltinRewriter;
use eikon::theory::rewriter::Rewriter;
use eikon::theory::theory_id::*;
use eikon::theory::theory_rewriter::{
    REWRITE_AGAIN, REWRITE_DONE, TheoryRewriteCtx, TheoryRewriter,
};
use eikon::{ArrayStoreAll, BitVector, Kind, NodeManager, ProofRewriteRule, Rational};

fn with_rewriter(f: impl FnOnce(&NodeManager, &TheoryArraysRewriter, &Rewriter)) {
    let nm = NodeManager::new();
    let rr = Rewriter::new(&nm);
    let builtin = Rc::new(TheoryBuiltinRewriter::new(&nm));
    for i in 0..THEORY_LAST.0 {
        rr.registerTheoryRewriter(TheoryId(i), Some(builtin.clone()));
    }
    rr.registerTheoryRewriter(THEORY_BOOL, Some(Rc::new(TheoryBoolRewriter::new(&nm))));
    rr.registerTheoryRewriter(
        THEORY_ARITH,
        Some(Rc::new(ArithRewriter::new(&nm, &std::rc::Weak::new()))),
    );
    let arrays = Rc::new(TheoryArraysRewriter::new(&nm, Some(&rr)));
    rr.registerTheoryRewriter(THEORY_ARRAYS, Some(arrays.clone()));
    f(&nm, &arrays, &rr);
}

#[test]
fn read_over_write_and_symbolic_index_boundaries() {
    with_rewriter(|nm, arrays, rr| {
        let int = nm.integerType();
        let a = NodeManager::mkBoundVar("a", &NodeManager::mkArrayType(&int, &int));
        let x = NodeManager::mkBoundVar("x", &int);
        let y = NodeManager::mkBoundVar("y", &int);
        let one = nm.mkConstInt(&Rational::from(1));
        let two = nm.mkConstInt(&Rational::from(2));
        let store = nm.mkNode(Kind::STORE, (&a, &x, &one));
        let read = nm.mkNode(Kind::SELECT, (&store, &x));
        let pre = arrays.preRewrite(&read);
        assert_eq!(pre.d_status, REWRITE_AGAIN);
        assert_eq!(pre.d_node, one);
        let post = arrays.postRewrite(&read);
        assert_eq!(post.d_status, REWRITE_DONE);
        assert_eq!(post.d_node, one);
        assert_eq!(rr.rewrite(&read), one);
        let unknown = nm.mkNode(Kind::SELECT, (&store, &y));
        assert_eq!(arrays.postRewrite(&unknown).d_node, unknown);
        assert!(arrays.computeNormalizeOp(&unknown, None).isNull());

        let plus = rr.rewrite(&nm.mkNode(Kind::ADD, (&x, &one)));
        let symbolic = nm.mkNode(
            Kind::SELECT,
            (nm.mkNode(Kind::STORE, (&a, &plus, &two)), &x),
        );
        assert_eq!(arrays.preRewrite(&symbolic).d_node, symbolic);
        let expected = nm.mkNode(Kind::SELECT, (&a, &x));
        assert_eq!(arrays.postRewrite(&symbolic).d_node, expected);
        assert_eq!(arrays.computeNormalizeOp(&symbolic, None), expected);
        assert_eq!(rr.rewrite(&symbolic), expected);
    });
}

#[test]
fn store_permutations_overwrites_and_read_back() {
    with_rewriter(|nm, _, rr| {
        let int = nm.integerType();
        let a = NodeManager::mkBoundVar("a", &NodeManager::mkArrayType(&int, &int));
        let one = nm.mkConstInt(&Rational::from(1));
        let two = nm.mkConstInt(&Rational::from(2));
        let x = NodeManager::mkBoundVar("x", &int);
        let y = NodeManager::mkBoundVar("y", &int);
        let left = nm.mkNode(
            Kind::STORE,
            (nm.mkNode(Kind::STORE, (&a, &one, &x)), &two, &y),
        );
        let right = nm.mkNode(
            Kind::STORE,
            (nm.mkNode(Kind::STORE, (&a, &two, &y)), &one, &x),
        );
        assert_eq!(rr.rewrite(&left), rr.rewrite(&right));
        let overwrite = nm.mkNode(Kind::STORE, (&left, &one, &y));
        assert_eq!(rr.rewrite(&nm.mkNode(Kind::SELECT, (&overwrite, &one))), y);
        assert_eq!(rr.rewrite(&nm.mkNode(Kind::SELECT, (&overwrite, &two))), y);
        let read = nm.mkNode(Kind::SELECT, (&a, &one));
        let redundant = nm.mkNode(Kind::STORE, (&right, &one, &read));
        assert_eq!(
            rr.rewrite(&redundant),
            rr.rewrite(&nm.mkNode(Kind::STORE, (&a, &two, &y)))
        );
        let normal = rr.rewrite(&overwrite);
        assert_eq!(rr.rewrite(&normal), normal);
        assert_eq!(rr.rewrite(&overwrite), normal);
    });
}

#[test]
fn finite_arrays_change_default_and_have_canonical_equalities() {
    with_rewriter(|nm, _, rr| {
        let array_type = NodeManager::mkArrayType(&nm.booleanType(), &nm.integerType());
        let zero = nm.mkConstInt(&Rational::from(0));
        let one = nm.mkConstInt(&Rational::from(1));
        let f = nm.mkConst(&false);
        let t = nm.mkConst(&true);
        let zeros = nm.mkConst(&ArrayStoreAll::new(&array_type, &zero));
        let ones = nm.mkConst(&ArrayStoreAll::new(&array_type, &one));
        let all_one = nm.mkNode(
            Kind::STORE,
            (nm.mkNode(Kind::STORE, (&zeros, &f, &one)), &t, &one),
        );
        assert_eq!(rr.rewrite(&all_one), ones);
        let first = nm.mkNode(Kind::STORE, (&zeros, &t, &one));
        let second = nm.mkNode(Kind::STORE, (&ones, &f, &zero));
        let normal = rr.rewrite(&first);
        assert!(normal.isConst());
        assert_eq!(normal, rr.rewrite(&second));
        assert_eq!(rr.rewrite(&nm.mkNode(Kind::EQUAL, (&first, &second))), t);
        assert_eq!(rr.rewrite(&nm.mkNode(Kind::EQUAL, (&zeros, &ones))), f);
        for (index, expected) in [(&f, &zero), (&t, &one)] {
            assert_eq!(
                rr.rewrite(&nm.mkNode(Kind::SELECT, (&normal, index))),
                *expected
            );
        }
    });
}

#[test]
fn finite_bitvector_indices_choose_the_most_frequent_default() {
    with_rewriter(|nm, _, rr| {
        let array_type = NodeManager::mkArrayType(&nm.mkBitVectorType(2), &nm.integerType());
        let zero = nm.mkConstInt(&Rational::from(0));
        let one = nm.mkConstInt(&Rational::from(1));
        let zeros = nm.mkConst(&ArrayStoreAll::new(&array_type, &zero));
        let ones = nm.mkConst(&ArrayStoreAll::new(&array_type, &one));
        let indices: Vec<_> = (0..4u32)
            .map(|i| nm.mkConst(&BitVector::new(2, i)))
            .collect();
        let mut filled = zeros;
        for index in &indices[..3] {
            filled = nm.mkNode(Kind::STORE, (&filled, index, &one));
        }
        let complement = nm.mkNode(Kind::STORE, (&ones, &indices[3], &zero));
        let normal = rr.rewrite(&filled);
        assert!(normal.isConst());
        assert_eq!(normal, rr.rewrite(&complement));
        for (i, index) in indices.iter().enumerate() {
            let expected = if i < 3 { &one } else { &zero };
            assert_eq!(
                rr.rewrite(&nm.mkNode(Kind::SELECT, (&normal, index))),
                *expected
            );
        }
        assert_eq!(
            rr.rewrite(&nm.mkNode(Kind::STORE, (&normal, &indices[3], &one))),
            ones
        );
    });
}

#[test]
fn nested_array_values_rewrite_through_both_selects() {
    with_rewriter(|nm, _, rr| {
        let inner_type = NodeManager::mkArrayType(&nm.integerType(), &nm.integerType());
        let outer_type = NodeManager::mkArrayType(&nm.booleanType(), &inner_type);
        let zero = nm.mkConstInt(&Rational::from(0));
        let one = nm.mkConstInt(&Rational::from(1));
        let f = nm.mkConst(&false);
        let inner = nm.mkConst(&ArrayStoreAll::new(&inner_type, &zero));
        let outer = nm.mkConst(&ArrayStoreAll::new(&outer_type, &inner));
        let updated = nm.mkNode(Kind::STORE, (&inner, &zero, &one));
        let nested = nm.mkNode(Kind::STORE, (&outer, &f, &updated));
        let selected = nm.mkNode(
            Kind::SELECT,
            (nm.mkNode(Kind::SELECT, (&nested, &f)), &zero),
        );
        assert_eq!(rr.rewrite(&selected), one);
        assert!(rr.rewrite(&nested).isConst());
    });
}

#[test]
fn named_rule_dispatch_lookup_and_failure_contracts() {
    with_rewriter(|nm, arrays, rr| {
        use ProofRewriteRule::*;
        let int = nm.integerType();
        let array_type = NodeManager::mkArrayType(&int, &int);
        let a = NodeManager::mkBoundVar("a", &array_type);
        let zero = nm.mkConstInt(&Rational::from(0));
        let one = nm.mkConstInt(&Rational::from(1));
        let constant = nm.mkConst(&ArrayStoreAll::new(&array_type, &zero));
        let read_const = nm.mkNode(Kind::SELECT, (&constant, &one));
        let read_write = nm.mkNode(
            Kind::SELECT,
            (nm.mkNode(Kind::STORE, (&a, &one, &zero)), &one),
        );
        let redundant = nm.mkNode(Kind::STORE, (&constant, &one, &zero));
        for (rule, term, expected) in [
            (ARRAYS_SELECT_CONST, read_const, zero.clone()),
            (MACRO_ARRAYS_NORMALIZE_OP, read_write, zero.clone()),
            (MACRO_ARRAYS_NORMALIZE_CONSTANT, redundant, constant.clone()),
        ] {
            assert_eq!(arrays.rewriteViaRule(rule, &term), expected);
            assert_eq!(rr.rewriteViaRule(rule, &term), expected);
            for ctx in [
                TheoryRewriteCtx::PRE_DSL,
                TheoryRewriteCtx::DSL_SUBCALL,
                TheoryRewriteCtx::POST_DSL,
            ] {
                let expected_rule = if ctx == TheoryRewriteCtx::PRE_DSL {
                    rule
                } else {
                    NONE
                };
                assert_eq!(arrays.findRule(&term, &expected, ctx), expected_rule);
                assert_eq!(rr.findRule(&term, &expected, ctx), expected_rule);
            }
            assert!(arrays.rewriteViaRule(rule, &nm.mkConst(&true)).isNull());
        }
        assert!(
            arrays
                .rewriteViaRule(MACRO_ARRAYS_NORMALIZE_CONSTANT, &constant)
                .isNull()
        );
        let store = nm.mkNode(Kind::STORE, (&a, &one, &zero));
        let overwrite = nm.mkNode(Kind::STORE, (&store, &one, &one));
        // As in cvc5, operator normalization returns null when a store has
        // crossed no other index, even if it found an overwrite immediately.
        assert!(arrays.computeNormalizeOp(&overwrite, None).isNull());
        assert_eq!(
            rr.rewrite(&overwrite),
            nm.mkNode(Kind::STORE, (&a, &one, &one))
        );
    });
}
