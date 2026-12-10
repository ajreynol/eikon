//! Port of test/unit/theory/rewriter_white.cpp, plus core rewrite regressions.
//!
//! eikon: deepFullRewrite uses a test-only theory rewriter implementing the
//! two membership rewrites the upstream test needs, since the set rewriter
//! is not ported yet. This isolates the core's explicit full-rewrite stack.

use eikon::base::exception::catch;
use eikon::smt::logic_exception::{LogicException, SafeLogicException};
use eikon::theory::booleans::theory_bool_rewriter::TheoryBoolRewriter;
use eikon::theory::builtin::theory_builtin_rewriter::TheoryBuiltinRewriter;
use eikon::theory::evaluator::Evaluator;
use eikon::theory::rewriter::Rewriter;
use eikon::theory::rewriter_attributes::RewriteAttibute;
use eikon::theory::theory_id::*;
use eikon::theory::theory_rewriter::*;
use eikon::{Kind, Node, NodeManager, Rational, TNode};

struct MembershipRewriter {
    base: TheoryRewriter_data,
}
impl TheoryRewriter for MembershipRewriter {
    fn TheoryRewriter_data(&self) -> &TheoryRewriter_data {
        &self.base
    }
    fn preRewrite(&self, n: &TNode) -> RewriteResponse {
        RewriteResponse::new(REWRITE_DONE, Node::from(n))
    }
    fn postRewrite(&self, n: &TNode) -> RewriteResponse {
        if n.getKind() == Kind::SET_MEMBER {
            if n[1].getKind() == Kind::SET_UNION {
                let nm = self.nodeManager();
                let a = nm.mkNode(Kind::SET_MEMBER, (&n[0], &n[1][0]));
                let b = nm.mkNode(Kind::SET_MEMBER, (&n[0], &n[1][1]));
                return RewriteResponse::new(REWRITE_AGAIN_FULL, a.orNode(&b));
            } else if n[1].getKind() == Kind::SET_SINGLETON {
                return RewriteResponse::new(REWRITE_AGAIN_FULL, n[0].eqNode(&n[1][0]));
            }
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(n))
    }
}

fn register<'a>(
    rr: &mut Rewriter<'a>,
    builtin: &'a dyn TheoryRewriter,
    boolean: &'a dyn TheoryRewriter,
) {
    for i in 0..THEORY_LAST.0 {
        rr.registerTheoryRewriter(TheoryId(i), Some(builtin));
    }
    rr.registerTheoryRewriter(THEORY_BOOL, Some(boolean));
}

#[test]
fn deepFullRewrite() {
    let nm = NodeManager::new();
    let builtin = TheoryBuiltinRewriter::new(&nm);
    let boolean = TheoryBoolRewriter::new(&nm);
    let sets = MembershipRewriter {
        base: TheoryRewriter_data::new(&nm),
    };
    let mut rr = Rewriter::new(&nm);
    register(&mut rr, &builtin, &boolean);
    rr.registerTheoryRewriter(THEORY_SETS, Some(&sets));
    let intType = nm.integerType();
    let setType = nm.mkSetType(&intType);
    let x = nm.getSkolemManager().mkDummySkolem("x", &intType, None);
    let tail = nm.getSkolemManager().mkDummySkolem("tail", &setType, None);
    let mut set = tail.clone();
    const K_DEPTH: usize = 4000;
    for i in 0..K_DEPTH {
        let elem = nm.mkConstInt(&Rational::from(i as u64));
        let singleton = nm.mkNode(Kind::SET_SINGLETON, elem);
        set = nm.mkNode(Kind::SET_UNION, (singleton, set));
    }
    let mem = nm.mkNode(Kind::SET_MEMBER, (&x, &set));
    let rewritten = rr.rewrite(&mem);
    assert_eq!(rewritten.getKind(), Kind::OR);
    assert_eq!(rewritten.getNumChildren(), K_DEPTH + 1);
    let memberTail = nm.mkNode(Kind::SET_MEMBER, (&x, &tail));
    assert!(rewritten.begin().any(|c| *c == *memberTail));
    assert_eq!(rr.rewrite(&mem), rewritten);
}

#[test]
fn boolean_rewrites_and_evaluation() {
    let nm = NodeManager::new();
    let builtin = TheoryBuiltinRewriter::new(&nm);
    let boolean = TheoryBoolRewriter::new(&nm);
    let mut rr = Rewriter::new(&nm);
    register(&mut rr, &builtin, &boolean);
    let x = NodeManager::mkBoundVar("x", &nm.booleanType());
    let y = NodeManager::mkBoundVar("y", &nm.booleanType());
    let t = nm.mkConst(&true);
    let f = nm.mkConst(&false);
    let nested = nm.mkNode(Kind::OR, (&f, x.andNode(&t), &x));
    assert_eq!(rr.rewrite(&nested), x);
    for (n, expected) in [
        (x.notNode().notNode(), x.clone()),
        (x.eqNode(&x.notNode()), f.clone()),
        (x.iteNode(&t, &y), x.orNode(&y)),
        (x.iteNode(&x.notNode(), &y), x.iteNode(&f, &y)),
    ] {
        assert_eq!(rr.rewrite(&n), rr.rewrite(&expected));
    }
    let eval = Evaluator::new(Some(&rr), None);
    let n = nm.mkNode(Kind::AND, (&x, &y));
    assert_eq!(
        eval.eval(&n, std::slice::from_ref(&x), std::slice::from_ref(&f), None),
        f
    );
    // Without the rewriter, the unassigned y prevents complete evaluation.
    assert!(
        Evaluator::new(None, None)
            .eval(&n, &[x], &[f], None)
            .isNull()
    );
}

#[test]
fn evaluation_and_rewriting_can_have_different_normal_forms() {
    let nm = NodeManager::new();
    let builtin = TheoryBuiltinRewriter::new(&nm);
    let boolean = TheoryBoolRewriter::new(&nm);
    let mut rr = Rewriter::new(&nm);
    register(&mut rr, &builtin, &boolean);
    let p = NodeManager::mkBoundVar("p", &nm.booleanType());
    let np = p.notNode();
    let n = p.iteNode(&nm.mkConst(&true), &np.orNode(&np));
    assert_eq!(rr.rewrite(&n), p.orNode(&np));
    assert_eq!(
        Evaluator::new(Some(&rr), None).eval(&n, &[], &[], None),
        nm.mkConst(&true)
    );
}

#[test]
fn identity_and_theory_specific_caches() {
    let nm = NodeManager::new();
    let x = NodeManager::mkBoundVar("x", &nm.booleanType());
    let y = NodeManager::mkBoundVar("y", &nm.booleanType());
    type B = RewriteAttibute<{ THEORY_BOOL.0 }>;
    type U = RewriteAttibute<{ THEORY_UF.0 }>;
    assert!(B::getPreRewriteCache(&x).isNull());
    B::setPreRewriteCache(&x, &x);
    assert_eq!(B::getPreRewriteCache(&x), x);
    assert!(B::getPostRewriteCache(&x).isNull());
    assert!(U::getPreRewriteCache(&x).isNull());
    B::setPostRewriteCache(&x, &y);
    assert_eq!(B::getPostRewriteCache(&x), y);
    assert_eq!(B::getPreRewriteCache(&x), x);
}

#[test]
fn disabled_theory_exception() {
    let nm = NodeManager::new();
    let mut rr = Rewriter::new(&nm);
    rr.registerTheoryRewriter(THEORY_BOOL, None);
    let n = nm.mkNode(Kind::AND, (nm.mkConst(&true), nm.mkConst(&false)));
    let e = catch(|| rr.rewrite(&n)).unwrap_err();
    assert!(e.is::<SafeLogicException>());
    assert!(e.is::<LogicException>());
    assert!(
        e.what()
            .starts_with("Logic restricted in safe mode. The theory THEORY_BOOL is disabled")
    );
}

#[cfg(feature = "assertions")]
#[test]
fn pre_rewrite_type_check_precedes_cache_writes() {
    struct TypeChanging {
        base: TheoryRewriter_data,
    }
    impl TheoryRewriter for TypeChanging {
        fn TheoryRewriter_data(&self) -> &TheoryRewriter_data {
            &self.base
        }
        fn preRewrite(&self, _n: &TNode) -> RewriteResponse {
            RewriteResponse::new(
                REWRITE_DONE,
                self.nodeManager().mkConstInt(&Rational::from(0)),
            )
        }
        fn postRewrite(&self, n: &TNode) -> RewriteResponse {
            RewriteResponse::new(REWRITE_DONE, Node::from(n))
        }
    }
    let nm = NodeManager::new();
    let bad = TypeChanging {
        base: TheoryRewriter_data::new(&nm),
    };
    let mut rr = Rewriter::new(&nm);
    rr.registerTheoryRewriter(THEORY_BOOL, Some(&bad));
    let n = nm.mkNode(Kind::AND, (nm.mkConst(&true), nm.mkConst(&false)));
    crate::ASSERT_DEATH!(1, rr.rewrite(&n), "Pre-rewriting does not preserve type");
}

#[test]
fn uf_beta_reduction_avoids_capture() {
    use eikon::expr::node_algorithm::{getFreeVariables, hasSubterm_nodes};
    use eikon::theory::uf::theory_uf_rewriter::TheoryUfRewriter;
    use eikon::util::hash::HashSet;
    let nm = NodeManager::new();
    let builtin = TheoryBuiltinRewriter::new(&nm);
    let boolean = TheoryBoolRewriter::new(&nm);
    let uf = TheoryUfRewriter::new(&nm);
    let mut rr = Rewriter::new(&nm);
    register(&mut rr, &builtin, &boolean);
    rr.registerTheoryRewriter(THEORY_UF, Some(&uf));
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let y = NodeManager::mkBoundVar("y", &nm.integerType());
    let bvl = nm.mkNode(Kind::BOUND_VAR_LIST, &x);
    let body = nm.mkNode(Kind::SUB, (&x, &y));
    let lambda = nm.mkNode(
        Kind::LAMBDA,
        (nm.mkNode(Kind::BOUND_VAR_LIST, (&x, &y)), body),
    );
    let app = nm.mkNode(Kind::APPLY_UF, (&lambda, &y, &x));
    assert_eq!(rr.rewrite(&app), nm.mkNode(Kind::SUB, (&y, &x)));
    let partial = rr.rewrite(&nm.mkNode(Kind::HO_APPLY, (&lambda, &y)));
    assert_eq!(partial.getKind(), Kind::LAMBDA);
    assert_ne!(partial[0][0], *y);
    assert_eq!(partial[1][0], *y);
    assert_eq!(partial[1][1], partial[0][0]);
    let forall = nm.mkNode(
        Kind::FORALL,
        (nm.mkNode(Kind::BOUND_VAR_LIST, &y), x.eqNode(&y)),
    );
    let lambda = nm.mkNode(Kind::LAMBDA, (&bvl, &forall));
    let result = rr.rewrite(&nm.mkNode(Kind::APPLY_UF, (&lambda, &y)));
    assert_eq!(result.getKind(), Kind::FORALL);
    assert_ne!(result[0][0], *y);
    let mut free = HashSet::default();
    assert!(getFreeVariables(&result, &mut free));
    assert_eq!(free, HashSet::from_iter([y.clone()]));
    assert!(hasSubterm_nodes(&result, &[y], None));
    assert!(!hasSubterm_nodes(&result, &[x], None));
    assert!(!hasSubterm_nodes(&result, &[], None));
    assert!(!hasSubterm_nodes(
        &result,
        std::slice::from_ref(&result),
        Some(true)
    ));
}

#[test]
fn uf_lambda_normalization_and_eta() {
    use eikon::ProofRewriteRule;
    use eikon::expr::node_algorithm::hasFreeVar;
    use eikon::theory::uf::theory_uf_rewriter::TheoryUfRewriter;
    let nm = NodeManager::new();
    let uf = TheoryUfRewriter::new(&nm);
    let ty = nm.integerType();
    let x = NodeManager::mkBoundVar("x", &ty);
    let y = NodeManager::mkBoundVar("y", &ty);
    let f = nm.getSkolemManager().mkDummySkolem(
        "f",
        &nm.mkFunctionType_args(std::slice::from_ref(&ty), &ty),
        None,
    );
    let eta = nm.mkNode(
        Kind::LAMBDA,
        (
            nm.mkNode(Kind::BOUND_VAR_LIST, &x),
            nm.mkNode(Kind::APPLY_UF, (&f, &x)),
        ),
    );
    assert_eq!(uf.postRewrite(&eta).d_node, f);
    let one = nm.mkConstInt(&Rational::from(1));
    let lx = nm.mkNode(Kind::LAMBDA, (nm.mkNode(Kind::BOUND_VAR_LIST, &x), &one));
    let ly = nm.mkNode(Kind::LAMBDA, (nm.mkNode(Kind::BOUND_VAR_LIST, &y), &one));
    let value = uf.postRewrite(&lx).d_node;
    assert_eq!(value.getKind(), Kind::FUNCTION_ARRAY_CONST);
    assert_eq!(value, uf.postRewrite(&ly).d_node);
    assert!(!hasFreeVar(&value));
    assert!(!hasFreeVar(&lx));
    assert!(hasFreeVar(&x));
    // Eta elimination cannot drop a variable still used in an earlier argument.
    let f2 = nm.getSkolemManager().mkDummySkolem(
        "f2",
        &nm.mkFunctionType_args(&[ty.clone(), ty.clone()], &ty),
        None,
    );
    let body = nm.mkNode(Kind::APPLY_UF, (&f2, &x, &x));
    let lambda = nm.mkNode(Kind::LAMBDA, (nm.mkNode(Kind::BOUND_VAR_LIST, &x), body));
    assert!(
        uf.rewriteViaRule(ProofRewriteRule::LAMBDA_ELIM, &lambda)
            .isNull()
    );
}

#[test]
fn uf_conversion_elimination_preserves_values() {
    use eikon::theory::uf::theory_uf_rewriter::TheoryUfRewriter;
    use eikon::{BitVector, IntToBitVector, Integer, ProofRewriteRule};
    let nm = NodeManager::new();
    let uf = TheoryUfRewriter::new(&nm);
    let eval = Evaluator::new(None, None);
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    for width in [1, 4, 8, 64] {
        let v = NodeManager::mkBoundVar("v", &nm.mkBitVectorType(width));
        let ubv = nm.mkNode(Kind::BITVECTOR_UBV_TO_INT, &v);
        let ubvExpanded = uf.rewriteViaRule(ProofRewriteRule::UBV_TO_INT_ELIM, &ubv);
        let i2b = nm.mkNode(&nm.mkConst(&IntToBitVector::new(width)), &x);
        let i2bExpanded = uf.rewriteViaRule(ProofRewriteRule::INT_TO_BV_ELIM, &i2b);
        for value in [-257, -1, 0, 1, 17, 256] {
            let iv = nm.mkConstInt(&Rational::from(value));
            let bv = nm.mkConst(&BitVector::new(width, Integer::from(value)));
            assert_eq!(
                eval.eval(
                    &i2bExpanded,
                    std::slice::from_ref(&x),
                    std::slice::from_ref(&iv),
                    None
                ),
                bv
            );
            assert_eq!(
                eval.eval(
                    &ubvExpanded,
                    std::slice::from_ref(&v),
                    std::slice::from_ref(&bv),
                    None
                ),
                nm.mkConstInt(&Rational::from(bv.getConst::<BitVector>().toInteger()))
            );
        }
    }
}

#[test]
fn uf_distinct_and_named_rule_contexts() {
    use eikon::theory::uf::theory_uf_rewriter::TheoryUfRewriter;
    use eikon::{BitVector, ProofRewriteRule};
    let nm = NodeManager::new();
    let uf = TheoryUfRewriter::new(&nm);
    let vars: Vec<Node> = (0..11)
        .map(|_| NodeManager::mkBoundVar("x", &nm.integerType()))
        .collect();
    let n10 = nm.mkNode(Kind::DISTINCT, &vars[..10]);
    let n11 = nm.mkNode(Kind::DISTINCT, &vars);
    assert_eq!(uf.preRewrite(&n10).d_node.getKind(), Kind::AND);
    assert_eq!(uf.preRewrite(&n11).d_node, n11);
    let dupe = nm.mkNode(Kind::DISTINCT, (&vars[0], &vars[1], &vars[0]));
    let f = nm.mkConst(&false);
    assert_eq!(uf.preRewrite(&dupe).d_node, f);
    assert_eq!(
        uf.findRule(&dupe, &f, TheoryRewriteCtx::PRE_DSL),
        ProofRewriteRule::DISTINCT_FALSE
    );
    for ctx in [TheoryRewriteCtx::DSL_SUBCALL, TheoryRewriteCtx::POST_DSL] {
        assert_eq!(uf.findRule(&dupe, &f, ctx), ProofRewriteRule::NONE);
    }
    let bvty = nm.mkBitVectorType(1);
    let v = NodeManager::mkBoundVar("v", &bvty);
    let impossible = nm.mkNode(
        Kind::DISTINCT,
        (
            &v,
            nm.mkConst(&BitVector::new(1, 0)),
            nm.mkConst(&BitVector::new(1, 1)),
        ),
    );
    assert_eq!(
        uf.findRule(&impossible, &f, TheoryRewriteCtx::PRE_DSL),
        ProofRewriteRule::DISTINCT_CARD_CONFLICT
    );
    let mut rr = Rewriter::new(&nm);
    assert!(
        rr.rewriteViaRule(ProofRewriteRule::DISTINCT_FALSE, &dupe)
            .isNull()
    );
    assert_eq!(
        rr.findRule(&dupe, &f, TheoryRewriteCtx::PRE_DSL),
        ProofRewriteRule::NONE
    );
    rr.registerTheoryRewriter(THEORY_UF, Some(&uf));
    assert_eq!(
        rr.rewriteViaRule(ProofRewriteRule::DISTINCT_FALSE, &dupe),
        f
    );
    assert_eq!(
        rr.findRule(&dupe, &f, TheoryRewriteCtx::PRE_DSL),
        ProofRewriteRule::DISTINCT_FALSE
    );
}

#[test]
fn named_rule_subcalls_are_also_registered_before_dsl() {
    use eikon::ProofRewriteRule;
    let nm = NodeManager::new();
    let tr = TheoryBuiltinRewriter::new(&nm);
    let n = nm.mkConst(&true);
    // Base rewriteViaRule is the identity; use it to test context registration.
    tr.registerProofRewriteRule(ProofRewriteRule::LAMBDA_ELIM, TheoryRewriteCtx::DSL_SUBCALL);
    for ctx in [TheoryRewriteCtx::PRE_DSL, TheoryRewriteCtx::DSL_SUBCALL] {
        assert_eq!(tr.findRule(&n, &n, ctx), ProofRewriteRule::LAMBDA_ELIM);
    }
    assert_eq!(
        tr.findRule(&n, &n, TheoryRewriteCtx::POST_DSL),
        ProofRewriteRule::NONE
    );
}

#[test]
fn boolean_nnf_preserves_truth_tables_and_theory_atoms() {
    let nm = NodeManager::new();
    let p = NodeManager::mkBoundVar("p", &nm.booleanType());
    let q = NodeManager::mkBoundVar("q", &nm.booleanType());
    let r = NodeManager::mkBoundVar("r", &nm.booleanType());
    let np = p.notNode();
    let nq = q.notNode();
    let nr = r.notNode();
    let cases = [
        (p.impNode(&q), np.orNode(&q)),
        (p.orNode(&q).notNode(), np.andNode(&nq)),
        (p.andNode(&q).notNode(), np.orNode(&nq)),
        (p.impNode(&q).notNode(), p.andNode(&nq)),
        (nm.mkNode(Kind::XOR, (&p, &q)).notNode(), p.eqNode(&q)),
        (p.eqNode(&q).notNode(), np.eqNode(&q)),
        (p.iteNode(&q, &r).notNode(), p.iteNode(&nq, &nr)),
        (p.notNode().notNode(), p.clone()),
        (p.andNode(&q.andNode(&p)), p.andNode(&q)),
        (p.orNode(&q.orNode(&np)), nm.mkConst(&true)),
    ];
    let eval = Evaluator::new(None, None);
    let args = [p.clone(), q.clone(), r.clone()];
    for (original, expected) in &cases {
        let normalized = TheoryBoolRewriter::computeNnfNorm(&nm, original);
        assert_eq!(&normalized, expected);
        assert_eq!(
            TheoryBoolRewriter::computeNnfNorm(&nm, original),
            normalized
        );
        assert_eq!(
            TheoryBoolRewriter::computeNnfNorm(&nm, &normalized),
            normalized
        );
    }
    let mut formulas: Vec<Node> = cases.into_iter().map(|(n, _)| n).collect();
    for kind in [Kind::AND, Kind::OR, Kind::IMPLIES, Kind::XOR, Kind::EQUAL] {
        for a in &args {
            for b in &args {
                formulas.push(nm.mkNode(kind, (a.notNode(), b.impNode(&r))).notNode());
            }
        }
    }
    for formula in formulas {
        let normalized = TheoryBoolRewriter::computeNnfNorm(&nm, &formula);
        for assignment in 0..8 {
            let vals: Vec<Node> = (0..3)
                .map(|i| nm.mkConst(&(assignment & (1 << i) != 0)))
                .collect();
            assert_eq!(
                eval.eval(&formula, &args, &vals, None),
                eval.eval(&normalized, &args, &vals, None)
            );
        }
    }
    let i = NodeManager::mkBoundVar("i", &nm.integerType());
    let zero = nm.mkConstInt(&Rational::from(0));
    let atom = i.eqNode(&p.impNode(&q).iteNode(&zero, &i));
    let quantified = nm.mkNode(
        Kind::FORALL,
        (nm.mkNode(Kind::BOUND_VAR_LIST, &p), p.impNode(&q)),
    );
    for literal in [atom.clone(), atom.notNode(), quantified] {
        assert_eq!(TheoryBoolRewriter::computeNnfNorm(&nm, &literal), literal);
    }
}

#[test]
fn boolean_named_rules_and_nnf_depth() {
    use eikon::ProofRewriteRule;
    let nm = NodeManager::new();
    let tr = TheoryBoolRewriter::new(&nm);
    let p = NodeManager::mkBoundVar("p", &nm.booleanType());
    let mut deep = p.clone();
    for _ in 0..4000 {
        deep = deep.notNode().notNode();
    }
    assert_eq!(TheoryBoolRewriter::computeNnfNorm(&nm, &deep), p);
    assert_eq!(
        tr.rewriteViaRule(ProofRewriteRule::MACRO_BOOL_NNF_NORM, &deep),
        p
    );
    assert!(
        tr.rewriteViaRule(ProofRewriteRule::MACRO_BOOL_NNF_NORM, &p)
            .isNull()
    );
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let e0 = x.eqNode(&nm.mkConstInt(&Rational::from(0)));
    let e1 = x.eqNode(&nm.mkConstInt(&Rational::from(1)));
    let n = e0.eqNode(&e1);
    let expected = e0.notNode().andNode(&e1.notNode());
    assert_eq!(
        tr.rewriteViaRule(ProofRewriteRule::MACRO_BOOL_EQ_CONST_EQ, &n),
        expected
    );
    assert_eq!(
        tr.findRule(&n, &expected, TheoryRewriteCtx::PRE_DSL),
        ProofRewriteRule::MACRO_BOOL_EQ_CONST_EQ
    );
    assert_eq!(
        tr.findRule(&n, &expected, TheoryRewriteCtx::DSL_SUBCALL),
        ProofRewriteRule::NONE
    );
    assert!(tr.rewriteViaRule(ProofRewriteRule::NONE, &p).isNull());
}
