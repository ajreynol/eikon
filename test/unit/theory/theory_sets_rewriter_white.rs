//! Port of test/unit/theory/theory_sets_rewriter_white.cpp.
//!
//! Its only upstream test uses set.map, which safe mode excludes. These are
//! eikon's regressions for the safe rewriter and its normal-form utilities.

use std::collections::BTreeSet;
use std::rc::Rc;

use eikon::theory::arith::arith_rewriter::ArithRewriter;
use eikon::theory::booleans::theory_bool_rewriter::TheoryBoolRewriter;
use eikon::theory::builtin::theory_builtin_rewriter::TheoryBuiltinRewriter;
use eikon::theory::rewriter::Rewriter;
use eikon::theory::sets::normal_form::NormalForm;
use eikon::theory::sets::theory_sets_rewriter::TheorySetsRewriter;
use eikon::theory::theory_id::*;
use eikon::theory::theory_rewriter::{
    REWRITE_AGAIN, REWRITE_DONE, TheoryRewriteCtx, TheoryRewriter,
};
use eikon::{EmptySet, Kind, Node, NodeManager, ProofRewriteRule, Rational};

fn with_rewriter(f: impl FnOnce(&NodeManager, &TheorySetsRewriter, &Rewriter)) {
    let nm = NodeManager::new();
    let rr = Rewriter::new(&nm);
    let builtin = Rc::new(TheoryBuiltinRewriter::new(&nm));
    for i in 0..THEORY_LAST.0 {
        rr.registerTheoryRewriter(TheoryId(i), Some(builtin.clone()));
    }
    rr.registerTheoryRewriter(THEORY_BOOL, Some(Rc::new(TheoryBoolRewriter::new(&nm))));
    rr.registerTheoryRewriter(THEORY_ARITH, Some(Rc::new(ArithRewriter::new(&nm))));
    let sets = Rc::new(TheorySetsRewriter::new(&nm));
    rr.registerTheoryRewriter(THEORY_SETS, Some(sets.clone()));
    f(&nm, &sets, &rr);
}

#[test]
fn constant_algebra_and_membership() {
    with_rewriter(|nm, _, rr| {
        let tn = nm.mkSetType(&nm.integerType());
        let values: Vec<Node> = (0..4).map(|i| nm.mkConstInt(&Rational::from(i))).collect();
        let make = |indices: &[usize]| {
            NormalForm::elementsToSet(
                &indices
                    .iter()
                    .map(|&i| values[i].clone())
                    .collect::<BTreeSet<_>>(),
                &tn,
            )
        };
        let left = make(&[2, 0, 1, 0]);
        let right = make(&[3, 1]);
        for (kind, expected) in [
            (Kind::SET_UNION, make(&[0, 1, 2, 3])),
            (Kind::SET_INTER, make(&[1])),
            (Kind::SET_MINUS, make(&[0, 2])),
        ] {
            let term = nm.mkNode(kind, (&left, &right));
            let normal = rr.rewrite(&term);
            assert!(normal.isConst());
            assert_eq!(normal, expected);
            assert_eq!(rr.rewrite(&term), normal);
            assert_eq!(rr.rewrite(&normal), normal);
        }
        for (i, value) in values.iter().enumerate() {
            assert_eq!(
                rr.rewrite(&nm.mkNode(Kind::SET_MEMBER, (value, &left))),
                nm.mkConst(&(i < 3))
            );
        }
        assert_eq!(
            rr.rewrite(&nm.mkNode(Kind::SET_SUBSET, (&make(&[0, 1]), &left))),
            nm.mkConst(&true)
        );
        assert_eq!(
            rr.rewrite(&nm.mkNode(Kind::SET_SUBSET, (&right, &left))),
            nm.mkConst(&false)
        );
    });
}

#[test]
fn symbolic_set_identities_and_membership_expansion() {
    with_rewriter(|nm, sets, rr| {
        let tn = nm.mkSetType(&nm.integerType());
        let a = NodeManager::mkBoundVar("a", &tn);
        let b = NodeManager::mkBoundVar("b", &tn);
        let x = NodeManager::mkBoundVar("x", &nm.integerType());
        let empty = nm.mkConst(&EmptySet::new(&tn));
        for (kind, lhs, rhs, expected) in [
            (Kind::SET_UNION, &a, &empty, &a),
            (Kind::SET_INTER, &a, &a, &a),
            (Kind::SET_INTER, &a, &empty, &empty),
            (Kind::SET_MINUS, &a, &a, &empty),
            (Kind::SET_MINUS, &a, &empty, &a),
        ] {
            assert_eq!(rr.rewrite(&nm.mkNode(kind, (lhs, rhs))), *expected);
        }
        assert_eq!(
            rr.rewrite(&nm.mkNode(Kind::SET_SUBSET, (&a, &a))),
            nm.mkConst(&true)
        );
        let in_a = nm.mkNode(Kind::SET_MEMBER, (&x, &a));
        let in_b = nm.mkNode(Kind::SET_MEMBER, (&x, &b));
        for (kind, expected) in [
            (Kind::SET_UNION, nm.mkNode(Kind::OR, (&in_a, &in_b))),
            (Kind::SET_INTER, nm.mkNode(Kind::AND, (&in_a, &in_b))),
            (
                Kind::SET_MINUS,
                nm.mkNode(Kind::AND, (&in_a, in_b.negate())),
            ),
        ] {
            let term = nm.mkNode(Kind::SET_MEMBER, (&x, nm.mkNode(kind, (&a, &b))));
            assert_eq!(
                rr.rewrite(&sets.rewriteMembershipBinaryOp(&term)),
                rr.rewrite(&expected)
            );
            assert_eq!(rr.rewrite(&term), rr.rewrite(&expected));
        }
        assert_eq!(
            rr.rewrite(&nm.mkNode(Kind::SET_MEMBER, (&x, &empty))),
            nm.mkConst(&false)
        );
    });
}

#[test]
fn insert_choice_predicates_and_opaque_cardinality() {
    with_rewriter(|nm, sets, rr| {
        let tn = nm.mkSetType(&nm.integerType());
        let x = NodeManager::mkBoundVar("x", &nm.integerType());
        let a = NodeManager::mkBoundVar("a", &tn);
        let empty = nm.mkConst(&EmptySet::new(&tn));
        let singleton = nm.mkNode(Kind::SET_SINGLETON, &x);
        assert_eq!(
            rr.rewrite(&nm.mkNode(Kind::SET_INSERT, (&x, &empty))),
            singleton
        );
        assert_eq!(rr.rewrite(&nm.mkNode(Kind::SET_CHOOSE, &singleton)), x);
        let empty_choice = nm.mkNode(Kind::SET_CHOOSE, &empty);
        assert_eq!(rr.rewrite(&empty_choice), empty_choice);
        assert_eq!(
            rr.rewrite(&nm.mkNode(Kind::SET_IS_SINGLETON, &empty)),
            nm.mkConst(&false)
        );
        assert_eq!(
            rr.rewrite(&nm.mkNode(Kind::SET_IS_SINGLETON, &singleton)),
            nm.mkConst(&true)
        );
        assert_eq!(
            rr.rewrite(&nm.mkNode(Kind::SET_IS_EMPTY, &empty)),
            nm.mkConst(&true)
        );
        let constant_singleton = nm.mkNode(Kind::SET_SINGLETON, nm.mkConstInt(&Rational::from(1)));
        assert_eq!(
            rr.rewrite(&nm.mkNode(Kind::SET_IS_EMPTY, &constant_singleton)),
            nm.mkConst(&false)
        );
        let predicate = nm.mkNode(Kind::SET_IS_EMPTY, &a);
        assert_eq!(sets.postRewrite(&predicate).d_status, REWRITE_AGAIN);
        assert_eq!(
            rr.rewrite(&predicate),
            rr.rewrite(&nm.mkNode(Kind::EQUAL, (&a, &empty)))
        );
        for n in [&empty, &singleton, &a] {
            let card = nm.mkNode(Kind::SET_CARD, n);
            assert_eq!(sets.postRewrite(&card).d_status, REWRITE_DONE);
            assert_eq!(sets.postRewrite(&card).d_node, card);
            assert_eq!(rr.rewrite(&card), card);
        }
    });
}

#[test]
fn named_evaluation_registration_and_failure_contracts() {
    with_rewriter(|nm, sets, rr| {
        use ProofRewriteRule::*;
        let zero = nm.mkConstInt(&Rational::from(0));
        let one = nm.mkConstInt(&Rational::from(1));
        let left = nm.mkNode(Kind::SET_SINGLETON, &zero);
        let right = nm.mkNode(Kind::SET_SINGLETON, &one);
        for kind in [Kind::SET_UNION, Kind::SET_INTER, Kind::SET_MINUS] {
            let term = nm.mkNode(kind, (&left, &right));
            let expected = rr.rewrite(&term);
            assert_eq!(sets.rewriteViaRule(SETS_EVAL_OP, &term), expected);
            assert_eq!(rr.rewriteViaRule(SETS_EVAL_OP, &term), expected);
            for ctx in [
                TheoryRewriteCtx::PRE_DSL,
                TheoryRewriteCtx::DSL_SUBCALL,
                TheoryRewriteCtx::POST_DSL,
            ] {
                let rule = if ctx == TheoryRewriteCtx::POST_DSL {
                    SETS_EVAL_OP
                } else {
                    NONE
                };
                assert_eq!(sets.findRule(&term, &expected, ctx), rule);
                assert_eq!(rr.findRule(&term, &expected, ctx), rule);
            }
        }
        for n in [
            &left,
            &nm.mkNode(Kind::EQUAL, (&zero, &one)),
            &nm.mkConst(&true),
        ] {
            assert!(sets.rewriteViaRule(SETS_EVAL_OP, n).isNull());
        }
        let a = NodeManager::mkBoundVar("a", &left.getType(None));
        assert!(
            sets.rewriteViaRule(SETS_EVAL_OP, &nm.mkNode(Kind::SET_UNION, (&a, &left)))
                .isNull()
        );
        let equality = nm.mkNode(Kind::EQUAL, (&left, &right));
        assert_eq!(sets.rewriteEquality(&equality), nm.mkConst(&false));
    });
}

#[test]
fn normal_form_helpers_preserve_order_suffixes_and_types() {
    with_rewriter(|nm, _, rr| {
        let tn = nm.mkSetType(&nm.integerType());
        let elements: BTreeSet<_> = [2, 0, 1, 0]
            .iter()
            .map(|&i| nm.mkConstInt(&Rational::from(i)))
            .collect();
        let normal = NormalForm::elementsToSet(&elements, &tn);
        assert!(NormalForm::checkNormalConstant(&normal));
        assert_eq!(NormalForm::getElementsFromNormalConstant(&normal), elements);
        let empty = nm.mkConst(&EmptySet::new(&tn));
        let singles: Vec<Node> = elements
            .iter()
            .map(|n| nm.mkNode(Kind::SET_SINGLETON, n))
            .collect();
        assert_eq!(NormalForm::mkBop(Kind::SET_UNION, &[], &tn, None), empty);
        assert_eq!(
            NormalForm::mkBop(Kind::SET_UNION, &singles, &tn, Some(4)),
            empty
        );
        assert_eq!(
            NormalForm::mkBop(Kind::SET_UNION, &singles, &tn, Some(2)),
            singles[2]
        );
        assert_eq!(
            rr.rewrite(&NormalForm::mkBop(Kind::SET_UNION, &singles, &tn, None)),
            normal
        );
        let suffix = NormalForm::getElementsFromNormalConstant(&rr.rewrite(&NormalForm::mkBop(
            Kind::SET_UNION,
            &singles,
            &tn,
            Some(1),
        )));
        assert_eq!(suffix, elements.iter().skip(1).cloned().collect());
        assert_eq!(NormalForm::getCharacteristicSet(nm, &normal, 0), empty);
        assert_eq!(
            rr.rewrite(&NormalForm::getCharacteristicSet(nm, &singles[0], 1)),
            singles[0]
        );
    });
}

#[test]
fn nested_sets_have_canonical_membership_and_equality() {
    with_rewriter(|nm, _, rr| {
        let tn = nm.mkSetType(&nm.integerType());
        let outer = nm.mkSetType(&tn);
        let zero = nm.mkConstInt(&Rational::from(0));
        let empty = nm.mkConst(&EmptySet::new(&tn));
        let singleton = nm.mkNode(Kind::SET_SINGLETON, &zero);
        let values = BTreeSet::from([empty.clone(), singleton.clone()]);
        let set = NormalForm::elementsToSet(&values, &outer);
        assert!(set.isConst());
        for n in [&empty, &singleton] {
            assert_eq!(
                rr.rewrite(&nm.mkNode(Kind::SET_MEMBER, (n, &set))),
                nm.mkConst(&true)
            );
        }
        let other = nm.mkNode(Kind::SET_SINGLETON, &singleton);
        assert_eq!(
            rr.rewrite(&nm.mkNode(Kind::SET_MINUS, (&set, &other))),
            nm.mkNode(Kind::SET_SINGLETON, &empty)
        );
        assert_eq!(
            rr.rewrite(&nm.mkNode(Kind::EQUAL, (&set, &other))),
            nm.mkConst(&false)
        );
    });
}
