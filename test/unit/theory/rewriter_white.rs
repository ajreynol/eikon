//! Port of test/unit/theory/rewriter_white.cpp, plus core rewrite regressions.
//!
//! eikon: deepFullRewrite uses a test-only theory rewriter implementing the
//! two membership rewrites the upstream test needs, since the set rewriter
//! is not ported yet. This isolates the core's explicit full-rewrite stack.

use std::rc::Rc;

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

fn register(rr: &Rewriter, builtin: &Rc<TheoryBuiltinRewriter>, boolean: &Rc<TheoryBoolRewriter>) {
    for i in 0..THEORY_LAST.0 {
        rr.registerTheoryRewriter(TheoryId(i), Some(builtin.clone()));
    }
    rr.registerTheoryRewriter(THEORY_BOOL, Some(boolean.clone()));
}

#[test]
fn deepFullRewrite() {
    let nm = NodeManager::new();
    let builtin = Rc::new(TheoryBuiltinRewriter::new(&nm));
    let boolean = Rc::new(TheoryBoolRewriter::new(&nm));
    let sets = Rc::new(MembershipRewriter {
        base: TheoryRewriter_data::new(&nm),
    });
    let rr = Rewriter::new(&nm);
    register(&rr, &builtin, &boolean);
    rr.registerTheoryRewriter(THEORY_SETS, Some(sets.clone()));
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
    let builtin = Rc::new(TheoryBuiltinRewriter::new(&nm));
    let boolean = Rc::new(TheoryBoolRewriter::new(&nm));
    let rr = Rewriter::new(&nm);
    register(&rr, &builtin, &boolean);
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
    let builtin = Rc::new(TheoryBuiltinRewriter::new(&nm));
    let boolean = Rc::new(TheoryBoolRewriter::new(&nm));
    let rr = Rewriter::new(&nm);
    register(&rr, &builtin, &boolean);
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
    let rr = Rewriter::new(&nm);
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
    let bad = Rc::new(TypeChanging {
        base: TheoryRewriter_data::new(&nm),
    });
    let rr = Rewriter::new(&nm);
    rr.registerTheoryRewriter(THEORY_BOOL, Some(bad.clone()));
    let n = nm.mkNode(Kind::AND, (nm.mkConst(&true), nm.mkConst(&false)));
    crate::ASSERT_DEATH!(1, rr.rewrite(&n), "Pre-rewriting does not preserve type");
}

#[test]
fn uf_beta_reduction_avoids_capture() {
    use eikon::expr::node_algorithm::{getFreeVariables, hasSubterm_nodes};
    use eikon::theory::uf::theory_uf_rewriter::TheoryUfRewriter;
    use eikon::util::hash::HashSet;
    let nm = NodeManager::new();
    let builtin = Rc::new(TheoryBuiltinRewriter::new(&nm));
    let boolean = Rc::new(TheoryBoolRewriter::new(&nm));
    let uf = Rc::new(TheoryUfRewriter::new(&nm));
    let rr = Rewriter::new(&nm);
    register(&rr, &builtin, &boolean);
    rr.registerTheoryRewriter(THEORY_UF, Some(uf.clone()));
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
    let uf = Rc::new(TheoryUfRewriter::new(&nm));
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
    let uf = Rc::new(TheoryUfRewriter::new(&nm));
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
    let uf = Rc::new(TheoryUfRewriter::new(&nm));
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
    let rr = Rewriter::new(&nm);
    assert!(
        rr.rewriteViaRule(ProofRewriteRule::DISTINCT_FALSE, &dupe)
            .isNull()
    );
    assert_eq!(
        rr.findRule(&dupe, &f, TheoryRewriteCtx::PRE_DSL),
        ProofRewriteRule::NONE
    );
    rr.registerTheoryRewriter(THEORY_UF, Some(uf.clone()));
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

#[test]
fn bv_rewrite_strategies_preserve_order_and_child_boundaries() {
    use eikon::theory::bv::theory_bv_rewrite_rules::*;
    use eikon::theory::bv::utils;
    let nm = NodeManager::new();
    let x = NodeManager::mkBoundVar("x", &nm.mkBitVectorType(8));
    let y = NodeManager::mkBoundVar("y", &nm.mkBitVectorType(8));
    let whole = utils::mkExtract(&x, 7, 0);
    assert_eq!(RewriteRule::<{ ExtractWhole as u32 }>::run::<true>(&x), x);
    assert_eq!(
        RewriteRule::<{ ExtractWhole as u32 }>::run::<false>(&whole),
        x
    );
    assert_eq!(
        RewriteRule::<{ EmptyRule as u32 }>::run::<true>(&whole),
        whole
    );
    let high = utils::mkExtract(&x, 7, 4);
    let low = utils::mkExtract(&x, 3, 0);
    let concat = utils::mkConcat(&[high, low]);
    type MergeFirst = LinearRewriteStrategy<
        RewriteRule<{ ConcatExtractMerge as u32 }>,
        RewriteRule<{ ExtractWhole as u32 }>,
    >;
    type ExtractFirst = LinearRewriteStrategy<
        RewriteRule<{ ExtractWhole as u32 }>,
        RewriteRule<{ ConcatExtractMerge as u32 }>,
    >;
    assert_eq!(MergeFirst::apply(&concat), x);
    assert_eq!(ExtractFirst::apply(&concat), whole);
    type Children = ApplyRuleToChildren<{ Kind::BITVECTOR_CONCAT as i32 }, { ExtractWhole as u32 }>;
    let wy = utils::mkExtract(&y, 7, 0);
    assert_eq!(
        Children::run::<true>(&utils::mkConcat(&[whole.clone(), wy])),
        utils::mkConcat(&[x.clone(), y])
    );
    assert_eq!(Children::run::<true>(&whole), x);
    assert_eq!(utils::mkConcat(std::slice::from_ref(&whole)), whole);
    // The upstream printer misses this valid enum value and aborts; eikon
    // prints its name ("The BV rewrite-rule printer omits EvalUltBv").
    assert_eq!(EvalUltBv.to_string(), "EvalUltBv");
    assert_eq!(NegoEliminate.to_string(), "NegoEliminate");
    assert_eq!(SdivoEliminate.to_string(), "SdivoEliminate");
    assert_eq!(UsuboEliminate.to_string(), "UsuboEliminate");
    assert_eq!(SltSelf.to_string(), "SltSelf");
    assert_eq!(UltSelf.to_string(), "UltSelf");
}

#[test]
fn bv_core_rewrites_preserve_evaluation() {
    use eikon::theory::bv::theory_bv_rewrite_rules::*;
    use eikon::theory::bv::utils;
    use eikon::{BitVector, BitVectorExtract};
    fn check<const RULE: u32>(n: &Node, args: &[Node], vals: &[Node])
    where
        RewriteRule<RULE>: RewriteRuleImplementation,
    {
        let r = RewriteRule::<RULE>::run::<true>(n);
        let eval = Evaluator::new(None, None);
        let a = eval.eval(n, args, vals, None);
        let b = eval.eval(&r, args, vals, None);
        assert!(!a.isNull());
        assert_eq!(a, b);
        assert_eq!(n.getType(Some(true)), r.getType(Some(true)));
    }
    let nm = NodeManager::new();
    let x = NodeManager::mkBoundVar("x", &nm.mkBitVectorType(8));
    let y = NodeManager::mkBoundVar("y", &nm.mkBitVectorType(8));
    let c0 = nm.mkConst(&BitVector::new(8, 0));
    let c1 = nm.mkConst(&BitVector::new(8, 1));
    let nested = utils::mkConcat(&[
        utils::mkConcat(&[x.clone(), c0.clone()]),
        utils::mkConcat(&[c1.clone(), y.clone()]),
    ]);
    let merge = utils::mkConcat(&[
        utils::mkExtract(&x, 7, 5),
        utils::mkExtract(&x, 4, 2),
        utils::mkExtract(&x, 1, 0),
        y.clone(),
    ]);
    let consts = utils::mkConcat(&[c0.clone(), c1.clone(), x.clone(), c1.clone(), c0]);
    let cross = utils::mkExtract(&nested, 25, 3);
    let extracts = utils::mkExtract(&utils::mkExtract(&utils::mkExtract(&x, 7, 1), 5, 2), 2, 1);
    for va in [0, 1, 0xa5, 0xff] {
        for vb in [0, 1, 0x5a, 0xff] {
            let args = [x.clone(), y.clone()];
            let vals = [
                nm.mkConst(&BitVector::new(8, va)),
                nm.mkConst(&BitVector::new(8, vb)),
            ];
            check::<{ ConcatFlatten as u32 }>(&nested, &args, &vals);
            check::<{ ConcatExtractMerge as u32 }>(&merge, &args, &vals);
            check::<{ ConcatConstantMerge as u32 }>(&consts, &args, &vals);
            check::<{ ExtractConcat as u32 }>(&cross, &args, &vals);
            check::<{ ExtractExtract as u32 }>(&extracts, &args, &vals);
        }
    }
    // ExtractConcat deliberately leaves whole-child extracts to later rules.
    let simple = utils::mkExtract(&utils::mkConcat(&[x.clone(), y]), 15, 8);
    let r = RewriteRule::<{ ExtractConcat as u32 }>::run::<false>(&simple);
    assert_eq!(r.getKind(), Kind::BITVECTOR_EXTRACT);
    assert_eq!(
        *r.getOperator().getConst::<BitVectorExtract>(),
        BitVectorExtract::new(7, 0)
    );
    assert_eq!(r[0], *x);
}

#[test]
fn bv_constant_rule_boundaries_and_symbolic_widths() {
    use eikon::theory::bv::theory_bv_rewrite_rules::*;
    use eikon::{BitVector, Integer};
    let nm = NodeManager::new();
    for width in [1, 8, 65, 127] {
        let zero = nm.mkConst(&BitVector::new(width, 0));
        let one = nm.mkConst(&BitVector::new(width, 1));
        let ones = nm.mkConst(&BitVector::mkOnes(width));
        let div = nm.mkNode(Kind::BITVECTOR_UDIV, (&one, &zero));
        let rem = nm.mkNode(Kind::BITVECTOR_UREM, (&ones, &zero));
        assert_eq!(RewriteRule::<{ EvalUdiv as u32 }>::run::<false>(&div), ones);
        assert_eq!(RewriteRule::<{ EvalUrem as u32 }>::run::<false>(&rem), ones);
        let shift = nm.mkConst(&BitVector::new(width, width));
        for kind in [Kind::BITVECTOR_SHL, Kind::BITVECTOR_LSHR] {
            let n = nm.mkNode(kind, (&one, &shift));
            let r = if kind == Kind::BITVECTOR_SHL {
                RewriteRule::<{ EvalShl as u32 }>::run::<false>(&n)
            } else {
                RewriteRule::<{ EvalLshr as u32 }>::run::<false>(&n)
            };
            assert_eq!(r, zero);
        }
        let ashr = nm.mkNode(Kind::BITVECTOR_ASHR, (&ones, &shift));
        assert_eq!(
            RewriteRule::<{ EvalAshr as u32 }>::run::<false>(&ashr),
            ones
        );
        let symbolic = nm.mkNode(
            Kind::CONST_BITVECTOR_SYMBOLIC,
            (
                nm.mkConstInt(&Rational::from(-1)),
                nm.mkConstInt(&Rational::from(width)),
            ),
        );
        assert_eq!(
            RewriteRule::<{ EvalConstBvSym as u32 }>::run::<false>(&symbolic),
            ones
        );
        let nary = nm.mkNode(Kind::BITVECTOR_ADD, (&ones, &one, &one));
        assert_eq!(RewriteRule::<{ EvalAdd as u32 }>::run::<false>(&nary), one);
    }
    let value = nm.mkConstInt(&Rational::from(3));
    for width in [Integer::from(-1), Integer::from(2).pow(32)] {
        let n = nm.mkNode(
            Kind::CONST_BITVECTOR_SYMBOLIC,
            (&value, nm.mkConstInt(&Rational::from(width))),
        );
        assert!(!RewriteRule::<{ EvalConstBvSym as u32 }>::applies(&n));
        assert_eq!(RewriteRule::<{ EvalConstBvSym as u32 }>::run::<true>(&n), n);
    }
}

#[test]
fn bv_signed_elimination_and_overflow_exhaustive_small_widths() {
    use eikon::expr::node_converter::{NodeConverter, NodeConverter_data};
    use eikon::theory::bv::theory_bv_rewrite_rules::*;
    use eikon::{BitVector, Integer};
    struct EliminateSub {
        base: NodeConverter_data,
    }
    impl NodeConverter for EliminateSub {
        fn NodeConverter_data(&self) -> &NodeConverter_data {
            &self.base
        }
        fn preConvert(&self, n: &Node) -> Node {
            if n.getKind() == Kind::BITVECTOR_SUB {
                RewriteRule::<{ SubEliminate as u32 }>::run::<false>(n)
            } else {
                n.clone()
            }
        }
    }
    let nm = NodeManager::new();
    let eval = Evaluator::new(None, None);
    for width in 1..=4 {
        let m = 1i32 << width;
        let min = -(m / 2);
        let max = m / 2 - 1;
        let x = NodeManager::mkBoundVar("x", &nm.mkBitVectorType(width));
        let y = NodeManager::mkBoundVar("y", &nm.mkBitVectorType(width));
        macro_rules! expand {
            ($r:ident, $kind:ident) => {
                RewriteRule::<{ $r as u32 }>::run::<false>(&nm.mkNode(Kind::$kind, (&x, &y)))
            };
        }
        let signed = [
            expand!(SdivEliminate, BITVECTOR_SDIV),
            expand!(SremEliminate, BITVECTOR_SREM),
            expand!(SmodEliminate, BITVECTOR_SMOD),
        ];
        let overflow = [
            expand!(UaddoEliminate, BITVECTOR_UADDO),
            expand!(SaddoEliminate, BITVECTOR_SADDO),
            expand!(UmuloEliminate, BITVECTOR_UMULO),
            expand!(SmuloEliminate, BITVECTOR_SMULO),
            expand!(UsuboEliminate, BITVECTOR_USUBO),
            expand!(SsuboEliminate, BITVECTOR_SSUBO),
            expand!(SdivoEliminate, BITVECTOR_SDIVO),
        ];
        let converter = EliminateSub {
            base: NodeConverter_data::new(&nm, None),
        };
        // Evaluator does not handle BV_SUB until its rewriter is present.
        let overflow: Vec<Node> = overflow
            .iter()
            .map(|n| converter.convert(n, None))
            .collect();
        let nego = RewriteRule::<{ NegoEliminate as u32 }>::run::<false>(
            &nm.mkNode(Kind::BITVECTOR_NEGO, &x),
        );
        for a in 0..m {
            for b in 0..m {
                let sa = if a >= m / 2 { a - m } else { a };
                let sb = if b >= m / 2 { b - m } else { b };
                let vals = [
                    nm.mkConst(&BitVector::new(width, a)),
                    nm.mkConst(&BitVector::new(width, b)),
                ];
                let args = [x.clone(), y.clone()];
                let div = if sb == 0 {
                    if sa < 0 { 1 } else { -1 }
                } else {
                    sa / sb
                };
                let rem = if sb == 0 { sa } else { sa % sb };
                let modu = if rem != 0 && sb != 0 && (rem < 0) != (sb < 0) {
                    rem + sb
                } else {
                    rem
                };
                for (n, expected) in signed.iter().zip([div, rem, modu]) {
                    assert_eq!(
                        eval.eval(n, &args, &vals, None),
                        nm.mkConst(&BitVector::new(width, Integer::from(expected)))
                    );
                }
                let outside = |v: i32| v < min || v > max;
                let expected = [
                    a + b >= m,
                    outside(sa + sb),
                    a * b >= m,
                    outside(sa * sb),
                    a < b,
                    outside(sa - sb),
                    sa == min && sb == -1,
                ];
                for (n, expected) in overflow.iter().zip(expected) {
                    assert_eq!(eval.eval(n, &args, &vals, None), nm.mkConst(&expected));
                }
                assert_eq!(
                    eval.eval(&nego, &args, &vals, None),
                    nm.mkConst(&(sa == min))
                );
            }
        }
    }
}

#[test]
fn bv_rotation_elimination_normalizes_amounts() {
    use eikon::theory::bv::theory_bv_rewrite_rules::*;
    use eikon::{BitVector, BitVectorRotateLeft, BitVectorRotateRight};
    let nm = NodeManager::new();
    let eval = Evaluator::new(None, None);
    for width in [1, 2, 3, 8] {
        let x = NodeManager::mkBoundVar("x", &nm.mkBitVectorType(width));
        let mask = (1u32 << width) - 1;
        for amount in [0, 1, width - 1, width, width + 1, u32::MAX] {
            let a = amount % width;
            let l = nm.mkNode(&nm.mkConst(&BitVectorRotateLeft::new(amount)), &x);
            let r = nm.mkNode(&nm.mkConst(&BitVectorRotateRight::new(amount)), &x);
            let le = RewriteRule::<{ RotateLeftEliminate as u32 }>::run::<false>(&l);
            let re = RewriteRule::<{ RotateRightEliminate as u32 }>::run::<false>(&r);
            for value in [0, 1, mask / 2, mask] {
                let val = nm.mkConst(&BitVector::new(width, value));
                let left = if a == 0 {
                    value
                } else {
                    ((value << a) | (value >> (width - a))) & mask
                };
                let right = if a == 0 {
                    value
                } else {
                    ((value >> a) | (value << (width - a))) & mask
                };
                assert_eq!(
                    eval.eval(
                        &le,
                        std::slice::from_ref(&x),
                        std::slice::from_ref(&val),
                        None
                    ),
                    nm.mkConst(&BitVector::new(width, left))
                );
                assert_eq!(
                    eval.eval(
                        &re,
                        std::slice::from_ref(&x),
                        std::slice::from_ref(&val),
                        None
                    ),
                    nm.mkConst(&BitVector::new(width, right))
                );
            }
        }
    }
}

// Test oracle adapter for operations Evaluator does not yet handle without
// the full BV/arith rewriters. The test modulo divisors are positive powers
// of two; DISTINCT is binary. These conversions preserve the term's type.
struct PrimitiveBvConverter {
    base: eikon::expr::node_converter::NodeConverter_data,
}
impl eikon::expr::node_converter::NodeConverter for PrimitiveBvConverter {
    fn NodeConverter_data(&self) -> &eikon::expr::node_converter::NodeConverter_data {
        &self.base
    }
    fn preConvert(&self, n: &Node) -> Node {
        use eikon::BitVector;
        use eikon::theory::bv::theory_bv_rewrite_rules::*;
        let nm = self.nodeManagerForTest();
        match n.getKind() {
            Kind::BITVECTOR_SUB => RewriteRule::<{ SubEliminate as u32 }>::run::<false>(n),
            Kind::BITVECTOR_ITE => {
                let one = nm.mkConst(&BitVector::new(1, 1));
                nm.mkNode(Kind::ITE, (n[0].eqNode(&one), &n[1], &n[2]))
            }
            Kind::BITVECTOR_COMP => {
                let one = nm.mkConst(&BitVector::new(1, 1));
                let zero = nm.mkConst(&BitVector::new(1, 0));
                n[0].eqNode(&n[1]).iteNode(&one, &zero)
            }
            Kind::DISTINCT => {
                assert_eq!(n.getNumChildren(), 2);
                n[0].eqNode(&n[1]).notNode()
            }
            Kind::INTS_MODULUS => nm.mkNode(Kind::INTS_MODULUS_TOTAL, (&n[0], &n[1])),
            _ => n.clone(),
        }
    }
}
impl PrimitiveBvConverter {
    fn new(nm: &NodeManager) -> Self {
        Self {
            base: eikon::expr::node_converter::NodeConverter_data::new(nm, None),
        }
    }
    fn nodeManagerForTest(&self) -> &NodeManager {
        &self.base.d_nm
    }
}

#[test]
fn bv_simplification_ite_order_and_truth_tables() {
    use eikon::expr::node_converter::NodeConverter;
    use eikon::theory::bv::theory_bv_rewrite_rules::*;
    use eikon::theory::bv::utils;
    use eikon::{BitVector, Integer};
    let nm = NodeManager::new();
    let c = NodeManager::mkBoundVar("c", &nm.mkBitVectorType(1));
    let d = NodeManager::mkBoundVar("d", &nm.mkBitVectorType(1));
    let zero = nm.mkConst(&BitVector::new(1, 0));
    let q = nm.mkNode(Kind::BITVECTOR_ITE, (&d, &zero, &zero));
    let original = nm.mkNode(Kind::BITVECTOR_ITE, (&c, &q, &q));
    type FirstStage = LinearRewriteStrategy<
        RewriteRule<{ EvalITEBv as u32 }>,
        RewriteRule<{ BvIteConstCond as u32 }>,
        RewriteRule<{ BvIteEqualChildren as u32 }>,
    >;
    let mut current = original;
    loop {
        let next = FirstStage::apply(&current);
        if next == current {
            break;
        }
        current = next;
    }
    assert_eq!(current, zero);
    assert_eq!(
        RewriteRule::<{ BvIteConstChildren as u32 }>::run::<true>(&current),
        zero
    );
    let eval = Evaluator::new(None, None);
    for width in [1, 2, 3] {
        let x = NodeManager::mkBoundVar("x", &nm.mkBitVectorType(width));
        let y = NodeManager::mkBoundVar("y", &nm.mkBitVectorType(width));
        let it = |a: &Node, b: &Node, e: &Node| nm.mkNode(Kind::BITVECTOR_ITE, (a, b, e));
        let pairs = [
            (it(&c, &it(&d, &x, &y), &x), BvIteMergeThenIf),
            (it(&c, &it(&d, &x, &y), &y), BvIteMergeElseIf),
            (it(&c, &x, &it(&d, &x, &y)), BvIteMergeThenElse),
            (it(&c, &x, &it(&d, &y, &x)), BvIteMergeElseElse),
            (it(&c, &it(&c, &x, &y), &it(&c, &y, &x)), BvIteEqualCond),
        ];
        let converter = PrimitiveBvConverter::new(&nm);
        for (n, rule) in pairs {
            let r = match rule {
                BvIteMergeThenIf => RewriteRule::<{ BvIteMergeThenIf as u32 }>::run::<false>(&n),
                BvIteMergeElseIf => RewriteRule::<{ BvIteMergeElseIf as u32 }>::run::<false>(&n),
                BvIteMergeThenElse => {
                    RewriteRule::<{ BvIteMergeThenElse as u32 }>::run::<false>(&n)
                }
                BvIteMergeElseElse => {
                    RewriteRule::<{ BvIteMergeElseElse as u32 }>::run::<false>(&n)
                }
                _ => RewriteRule::<{ BvIteEqualCond as u32 }>::run::<false>(&n),
            };
            let n = converter.convert(&n, None);
            let r = converter.convert(&r, None);
            for cval in 0..2 {
                for dval in 0..2 {
                    for a in 0..1u32 << width {
                        for b in 0..1u32 << width {
                            let vals = [
                                nm.mkConst(&BitVector::new(1, cval)),
                                nm.mkConst(&BitVector::new(1, dval)),
                                nm.mkConst(&BitVector::new(width, a)),
                                nm.mkConst(&BitVector::new(width, b)),
                            ];
                            let args = [c.clone(), d.clone(), x.clone(), y.clone()];
                            assert_eq!(
                                eval.eval(&n, &args, &vals, None),
                                eval.eval(&r, &args, &vals, None)
                            );
                        }
                    }
                }
            }
        }
    }
    // Preserve isNeg on failure; positive powers take precedence when the
    // same modular value is also a negative power (notably the top bit).
    let mut neg = true;
    assert_eq!(
        utils::isPow2Const(&nm.mkConst(&BitVector::new(8, 3)), &mut neg),
        0
    );
    assert!(neg);
    assert_eq!(
        utils::isPow2Const(&nm.mkConst(&BitVector::new(8, 128)), &mut neg),
        8
    );
    assert!(!neg);
    assert_eq!(
        utils::isPow2Const(&nm.mkConst(&BitVector::new(8, Integer::from(-4))), &mut neg),
        3
    );
    assert!(neg);
}

#[test]
fn bv_extension_comparisons_exhaustive() {
    use eikon::expr::node_converter::NodeConverter;
    use eikon::theory::bv::theory_bv_rewrite_rules::*;
    use eikon::{BitVector, BitVectorSignExtend, BitVectorZeroExtend};
    let nm = NodeManager::new();
    let eval = Evaluator::new(None, None);
    for width in 1..=4 {
        let x = NodeManager::mkBoundVar("x", &nm.mkBitVectorType(width));
        let args = std::slice::from_ref(&x);
        for amount in 0..=3 {
            let se = nm.mkNode(&nm.mkConst(&BitVectorSignExtend::new(amount)), &x);
            let ze = nm.mkNode(&nm.mkConst(&BitVectorZeroExtend::new(amount)), &x);
            let converter = PrimitiveBvConverter::new(&nm);
            for value in 0..1u32 << (width + amount) {
                let constant = nm.mkConst(&BitVector::new(width + amount, value));
                for (a, b) in [(&se, &constant), (&constant, &se)] {
                    let eq = a.eqNode(b);
                    let rewritten = RewriteRule::<{ SignExtendEqConst as u32 }>::run::<true>(&eq);
                    let ult = nm.mkNode(Kind::BITVECTOR_ULT, (a, b));
                    let ur = RewriteRule::<{ SignExtendUltConst as u32 }>::run::<true>(&ult);
                    for val in 0..1u32 << width {
                        let vals = [nm.mkConst(&BitVector::new(width, val))];
                        assert_eq!(
                            eval.eval(&eq, args, &vals, None),
                            eval.eval(&rewritten, args, &vals, None)
                        );
                        assert_eq!(
                            eval.eval(&ult, args, &vals, None),
                            eval.eval(&ur, args, &vals, None)
                        );
                    }
                }
                for (a, b) in [(&ze, &constant), (&constant, &ze)] {
                    let ult = nm.mkNode(Kind::BITVECTOR_ULT, (a, b));
                    let ur = converter.convert(
                        &RewriteRule::<{ ZeroExtendUltConst as u32 }>::run::<true>(&ult),
                        None,
                    );
                    for val in 0..1u32 << width {
                        let vals = [nm.mkConst(&BitVector::new(width, val))];
                        assert_eq!(
                            eval.eval(&ult, args, &vals, None),
                            eval.eval(&ur, args, &vals, None)
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn bv_shifts_products_and_xor_match_small_integer_arithmetic() {
    use eikon::theory::bv::theory_bv_rewrite_rules::*;
    use eikon::{BitVector, Integer};
    let nm = NodeManager::new();
    let eval = Evaluator::new(None, None);
    for width in 1..=5 {
        let m = 1u32 << width;
        let mask = m - 1;
        let x = NodeManager::mkBoundVar("x", &nm.mkBitVectorType(width));
        let args = std::slice::from_ref(&x);
        for amount in 0..m {
            let c = nm.mkConst(&BitVector::new(width, amount));
            let sl = RewriteRule::<{ ShlByConst as u32 }>::run::<false>(
                &nm.mkNode(Kind::BITVECTOR_SHL, (&x, &c)),
            );
            let sr = RewriteRule::<{ LshrByConst as u32 }>::run::<false>(
                &nm.mkNode(Kind::BITVECTOR_LSHR, (&x, &c)),
            );
            let sa = RewriteRule::<{ AshrByConst as u32 }>::run::<false>(
                &nm.mkNode(Kind::BITVECTOR_ASHR, (&x, &c)),
            );
            for value in 0..m {
                let vals = [nm.mkConst(&BitVector::new(width, value))];
                let signed = if value >= m / 2 {
                    value as i32 - m as i32
                } else {
                    value as i32
                };
                let left = if amount >= width {
                    0
                } else {
                    (value << amount) & mask
                };
                let right = if amount >= width { 0 } else { value >> amount };
                let arith = if amount >= width {
                    if signed < 0 { mask } else { 0 }
                } else {
                    (signed >> amount) as u32 & mask
                };
                for (n, expected) in [(&sl, left), (&sr, right), (&sa, arith)] {
                    assert_eq!(
                        eval.eval(n, args, &vals, None),
                        nm.mkConst(&BitVector::new(width, expected))
                    );
                }
            }
        }
        for a in -8..=8 {
            for b in -8..=8 {
                let ca = nm.mkConst(&BitVector::new(width, a));
                let cb = nm.mkConst(&BitVector::new(width, b));
                let n = nm.mkNode(Kind::BITVECTOR_MULT, (&x, &ca, &cb));
                let r = RewriteRule::<{ MultPow2 as u32 }>::run::<true>(&n);
                for value in [0, 1, m / 2, mask] {
                    let vals = [nm.mkConst(&BitVector::new(width, value))];
                    assert_eq!(
                        eval.eval(&r, args, &vals, None),
                        nm.mkConst(&BitVector::new(
                            width,
                            Integer::from(value as i64 * a as i64 * b as i64)
                        ))
                    );
                }
            }
        }
        let ones = nm.mkConst(&BitVector::mkOnes(width));
        let zero = nm.mkConst(&BitVector::new(width, 0));
        let rz = RewriteRule::<{ XorZero as u32 }>::run::<false>(
            &nm.mkNode(Kind::BITVECTOR_XOR, (&x, &zero, &zero)),
        );
        let r1 = RewriteRule::<{ XorOnes as u32 }>::run::<false>(
            &nm.mkNode(Kind::BITVECTOR_XOR, (&x, &ones)),
        );
        let r2 = RewriteRule::<{ XorOnes as u32 }>::run::<false>(
            &nm.mkNode(Kind::BITVECTOR_XOR, (&x, &ones, &ones)),
        );
        for value in 0..m {
            let vals = [nm.mkConst(&BitVector::new(width, value))];
            for (n, expected) in [(&rz, value), (&r1, value ^ mask), (&r2, value)] {
                assert_eq!(
                    eval.eval(n, args, &vals, None),
                    nm.mkConst(&BitVector::new(width, expected))
                );
            }
        }
    }
}

#[test]
fn bv_multiplication_comparisons_preserve_widened_products() {
    use eikon::expr::node_converter::NodeConverter;
    use eikon::theory::bv::theory_bv_rewrite_rules::*;
    use eikon::theory::bv::utils;
    use eikon::{BitVector, BitVectorSignExtend};
    let nm = NodeManager::new();
    let eval = Evaluator::new(None, None);
    for width in 1..=3 {
        let m = 1u32 << width;
        let x = NodeManager::mkBoundVar("x", &nm.mkBitVectorType(width));
        let t = NodeManager::mkBoundVar("t", &nm.mkBitVectorType(width));
        let a = NodeManager::mkBoundVar("a", &nm.mkBitVectorType(width));
        let op = nm.mkConst(&BitVectorSignExtend::new(width));
        let add = nm.mkNode(Kind::BITVECTOR_ADD, (&x, &t));
        let sa = nm.mkNode(&op, &a);
        let zero = nm.mkConst(&BitVector::new(width, 0));
        for mixed in [false, true] {
            let sx = if mixed {
                utils::mkConcat_pair(&zero, &x)
            } else {
                nm.mkNode(&op, &x)
            };
            let sadd = if mixed {
                utils::mkConcat_pair(&zero, &add)
            } else {
                nm.mkNode(&op, &add)
            };
            for lr in [false, true] {
                for rr in [false, true] {
                    let lhs = nm.mkNode(
                        Kind::BITVECTOR_MULT,
                        if lr { (&sa, &sadd) } else { (&sadd, &sa) },
                    );
                    let rhs = nm.mkNode(
                        Kind::BITVECTOR_MULT,
                        if rr { (&sa, &sx) } else { (&sx, &sa) },
                    );
                    let n = nm.mkNode(Kind::BITVECTOR_SLT, (&lhs, &rhs));
                    assert!(RewriteRule::<{ MultSltMult as u32 }>::applies(&n));
                    let r = RewriteRule::<{ MultSltMult as u32 }>::run::<false>(&n);
                    let r = PrimitiveBvConverter::new(&nm).convert(&r, None);
                    let args = [x.clone(), t.clone(), a.clone()];
                    for xv in 0..m {
                        for tv in 0..m {
                            for av in 0..m {
                                let vals: Vec<Node> = [xv, tv, av]
                                    .iter()
                                    .map(|v| nm.mkConst(&BitVector::new(width, *v)))
                                    .collect();
                                let signed = |v: u32| {
                                    if v >= m / 2 {
                                        v as i32 - m as i32
                                    } else {
                                        v as i32
                                    }
                                };
                                let sum = (xv + tv) % m;
                                let aa = signed(av);
                                let xx = if mixed { xv as i32 } else { signed(xv) };
                                let ss = if mixed { sum as i32 } else { signed(sum) };
                                let expected = nm.mkConst(&(ss * aa < xx * aa));
                                assert_eq!(eval.eval(&n, &args, &vals, None), expected);
                                assert_eq!(eval.eval(&r, &args, &vals, None), expected);
                            }
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn bv_inequality_conversion_handles_negative_integers() {
    use eikon::IntToBitVector;
    use eikon::expr::node_converter::NodeConverter;
    use eikon::theory::bv::theory_bv_rewrite_rules::*;
    let nm = NodeManager::new();
    let eval = Evaluator::new(None, None);
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let y = NodeManager::mkBoundVar("y", &nm.integerType());
    for width in [1, 2, 3, 4, 8, 65] {
        let op = nm.mkConst(&IntToBitVector::new(width));
        let bx = nm.mkNode(&op, &x);
        let by = nm.mkNode(&op, &y);
        for k in [
            Kind::BITVECTOR_ULT,
            Kind::BITVECTOR_ULE,
            Kind::BITVECTOR_UGT,
            Kind::BITVECTOR_UGE,
        ] {
            let n = nm.mkNode(k, (&bx, &by));
            let r = RewriteRule::<{ IneqElimConversion as u32 }>::run::<false>(&n);
            let r = PrimitiveBvConverter::new(&nm).convert(&r, None);
            for a in [-33, -1, 0, 1, 16, 33] {
                for b in [-33, -1, 0, 1, 16, 33] {
                    let args = [x.clone(), y.clone()];
                    let vals = [
                        nm.mkConstInt(&Rational::from(a)),
                        nm.mkConstInt(&Rational::from(b)),
                    ];
                    assert_eq!(
                        eval.eval(&n, &args, &vals, None),
                        eval.eval(&r, &args, &vals, None)
                    );
                }
            }
        }
    }
}

#[test]
fn bv_normalization_preserves_coefficients_and_cancellation() {
    use eikon::BitVector;
    use eikon::expr::node_converter::NodeConverter;
    use eikon::theory::bv::theory_bv_rewrite_rules::*;
    let nm = NodeManager::new();
    let eval = Evaluator::new(None, None);
    for width in 1..=3 {
        let x = NodeManager::mkBoundVar("x", &nm.mkBitVectorType(width));
        let y = NodeManager::mkBoundVar("y", &nm.mkBitVectorType(width));
        let z = NodeManager::mkBoundVar("z", &nm.mkBitVectorType(width));
        let zero = nm.mkConst(&BitVector::new(width, 0));
        let one = nm.mkConst(&BitVector::new(width, 1));
        let two = nm.mkConst(&BitVector::new(width, 2));
        let three = nm.mkConst(&BitVector::new(width, 3));
        let px = nm.mkNode(Kind::BITVECTOR_MULT, (&x, &two));
        let py = nm.mkNode(Kind::BITVECTOR_MULT, (&x, &three));
        let pxy = nm.mkNode(Kind::BITVECTOR_MULT, (&x, &y, &three));
        let nx = nm.mkNode(Kind::BITVECTOR_NEG, &x);
        let sub = nm.mkNode(Kind::BITVECTOR_SUB, (&x, &y));
        let add = nm.mkNode(Kind::BITVECTOR_ADD, (&x, &y));
        let mut pairs = Vec::new();
        macro_rules! case {
            ($rule:ident, $n:expr) => {{
                let n = $n;
                let r = RewriteRule::<{ $rule as u32 }>::run::<true>(&n);
                pairs.push((n, r));
            }};
        }
        case!(
            AddCombineLikeTerms,
            nm.mkNode(Kind::BITVECTOR_ADD, (&px, &py, &nx, &one))
        );
        case!(
            AddCombineLikeTerms,
            nm.mkNode(Kind::BITVECTOR_ADD, (&pxy, &pxy, &nx, &two))
        );
        case!(
            AddCombineLikeTerms,
            nm.mkNode(Kind::BITVECTOR_ADD, (&sub, &nx, &y))
        );
        case!(
            MultSimplify,
            nm.mkNode(Kind::BITVECTOR_MULT, (&nx, &y, &two, &three))
        );
        case!(
            MultSimplify,
            nm.mkNode(Kind::BITVECTOR_MULT, (&x, &zero, &y))
        );
        case!(
            MultDistribConst,
            nm.mkNode(Kind::BITVECTOR_MULT, (&add, &three))
        );
        case!(
            MultDistribConst,
            nm.mkNode(Kind::BITVECTOR_MULT, (&nx, &three))
        );
        case!(MultDistrib, nm.mkNode(Kind::BITVECTOR_MULT, (&z, &sub)));
        case!(NegAdd, nm.mkNode(Kind::BITVECTOR_NEG, &add));
        case!(NegSub, nm.mkNode(Kind::BITVECTOR_NEG, &sub));
        case!(
            SolveEq,
            nm.mkNode(Kind::BITVECTOR_ADD, (&px, &y, &one))
                .eqNode(&nm.mkNode(Kind::BITVECTOR_ADD, (&py, &x, &two)))
        );
        case!(SolveEq, x.eqNode(&add));
        case!(SolveEq, x.eqNode(&nm.mkNode(Kind::BITVECTOR_NOT, &x)));
        let converter = PrimitiveBvConverter::new(&nm);
        for (n, r) in pairs {
            assert_eq!(n.getType(Some(true)), r.getType(Some(true)));
            let n = converter.convert(&n, None);
            let r = converter.convert(&r, None);
            for xv in 0..1u32 << width {
                for yv in 0..1u32 << width {
                    for zv in 0..1u32 << width {
                        let args = [x.clone(), y.clone(), z.clone()];
                        let vals: Vec<Node> = [xv, yv, zv]
                            .iter()
                            .map(|v| nm.mkConst(&BitVector::new(width, *v)))
                            .collect();
                        let expected = eval.eval(&n, &args, &vals, None);
                        assert!(!expected.isNull());
                        assert_eq!(eval.eval(&r, &args, &vals, None), expected);
                    }
                }
            }
        }
    }
}

#[test]
fn bv_bitwise_normalization_exhaustive_small_widths() {
    use eikon::BitVector;
    use eikon::expr::node_converter::NodeConverter;
    use eikon::theory::bv::theory_bv_rewrite_rules::*;
    let nm = NodeManager::new();
    let eval = Evaluator::new(None, None);
    for width in 1..=3 {
        let x = NodeManager::mkBoundVar("x", &nm.mkBitVectorType(width));
        let y = NodeManager::mkBoundVar("y", &nm.mkBitVectorType(width));
        let nx = nm.mkNode(Kind::BITVECTOR_NOT, &x);
        let ny = nm.mkNode(Kind::BITVECTOR_NOT, &y);
        let c3 = nm.mkConst(&BitVector::new(width, 3));
        let c5 = nm.mkConst(&BitVector::new(width, 5));
        let mut pairs = Vec::new();
        for k in [Kind::BITVECTOR_AND, Kind::BITVECTOR_OR, Kind::BITVECTOR_XOR] {
            for children in [
                vec![x.clone(), nx.clone(), y.clone()],
                vec![nx.clone(), ny.clone(), x.clone(), y.clone()],
                vec![x.clone(), x.clone(), ny.clone(), c3.clone(), c5.clone()],
                vec![nx.clone(), nx.clone(), ny.clone()],
            ] {
                let n = nm.mkNode(k, children);
                let r = match k {
                    Kind::BITVECTOR_AND => RewriteRule::<{ AndSimplify as u32 }>::run::<false>(&n),
                    Kind::BITVECTOR_OR => RewriteRule::<{ OrSimplify as u32 }>::run::<false>(&n),
                    _ => RewriteRule::<{ XorSimplify as u32 }>::run::<false>(&n),
                };
                pairs.push((n, r));
            }
            let n = nm.mkNode(k, (&x, &y, &c3));
            let r = RewriteRule::<{ BitwiseSlicing as u32 }>::run::<true>(&n);
            pairs.push((n, r));
            let n = nm.mkNode(k, (&x, nm.mkNode(k, (&x, &y))));
            let r = RewriteRule::<{ FlattenAssocCommut as u32 }>::run::<false>(&n);
            pairs.push((n.clone(), r));
            if k != Kind::BITVECTOR_XOR {
                pairs.push((
                    n.clone(),
                    RewriteRule::<{ FlattenAssocCommutNoDuplicates as u32 }>::run::<false>(&n),
                ));
            }
        }
        let converter = PrimitiveBvConverter::new(&nm);
        for (n, r) in pairs {
            let n = converter.convert(&n, None);
            let r = converter.convert(&r, None);
            for xv in 0..1u32 << width {
                for yv in 0..1u32 << width {
                    let args = [x.clone(), y.clone()];
                    let vals = [
                        nm.mkConst(&BitVector::new(width, xv)),
                        nm.mkConst(&BitVector::new(width, yv)),
                    ];
                    let expected = eval.eval(&n, &args, &vals, None);
                    assert!(!expected.isNull());
                    assert_eq!(eval.eval(&r, &args, &vals, None), expected);
                }
            }
        }
    }
}

#[test]
fn bv_one_bit_equalities_match_boolean_truth_tables() {
    use eikon::BitVector;
    use eikon::theory::bv::theory_bv_rewrite_rules::*;
    let nm = NodeManager::new();
    let eval = Evaluator::new(None, None);
    let x = NodeManager::mkBoundVar("x", &nm.mkBitVectorType(1));
    let y = NodeManager::mkBoundVar("y", &nm.mkBitVectorType(1));
    for k in [
        Kind::BITVECTOR_AND,
        Kind::BITVECTOR_OR,
        Kind::BITVECTOR_NAND,
        Kind::BITVECTOR_NOR,
        Kind::BITVECTOR_COMP,
        Kind::BITVECTOR_NOT,
        Kind::BITVECTOR_NEG,
    ] {
        let term = if matches!(k, Kind::BITVECTOR_NOT | Kind::BITVECTOR_NEG) {
            nm.mkNode(k, &x)
        } else {
            nm.mkNode(k, (&x, &y))
        };
        for c in 0..2 {
            let constant = nm.mkConst(&BitVector::new(1, c));
            for n in [term.eqNode(&constant), constant.eqNode(&term)] {
                assert!(RewriteRule::<{ BitwiseEq as u32 }>::applies(&n));
                let r = RewriteRule::<{ BitwiseEq as u32 }>::run::<false>(&n);
                for a in 0..2 {
                    for b in 0..2 {
                        let expected = match k {
                            Kind::BITVECTOR_AND => a & b,
                            Kind::BITVECTOR_OR => a | b,
                            Kind::BITVECTOR_NAND => !(a & b) & 1,
                            Kind::BITVECTOR_NOR => !(a | b) & 1,
                            Kind::BITVECTOR_COMP => u32::from(a == b),
                            Kind::BITVECTOR_NOT => !a & 1,
                            _ => a,
                        } == c;
                        let args = [x.clone(), y.clone()];
                        let vals = [
                            nm.mkConst(&BitVector::new(1, a)),
                            nm.mkConst(&BitVector::new(1, b)),
                        ];
                        assert_eq!(eval.eval(&r, &args, &vals, None), nm.mkConst(&expected));
                    }
                }
            }
        }
    }
}

#[test]
fn bv_normalization_preserves_idempotency_guards_and_deep_flattening() {
    use eikon::BitVector;
    use eikon::theory::bv::theory_bv_rewrite_rules::*;
    let nm = NodeManager::new();
    let x = NodeManager::mkBoundVar("x", &nm.mkBitVectorType(8));
    let y = NodeManager::mkBoundVar("y", &nm.mkBitVectorType(8));
    let py = nm.mkNode(
        Kind::BITVECTOR_MULT,
        (&y, nm.mkConst(&BitVector::new(8, 2))),
    );
    let px = nm.mkNode(
        Kind::BITVECTOR_MULT,
        (&x, nm.mkConst(&BitVector::new(8, 3))),
    );
    let n = nm.mkNode(Kind::BITVECTOR_ADD, (&py, &px));
    assert_eq!(
        RewriteRule::<{ AddCombineLikeTerms as u32 }>::run::<false>(&n),
        n
    );
    let eq = n.eqNode(&nm.mkConst(&BitVector::new(8, 0)));
    assert_eq!(RewriteRule::<{ SolveEq as u32 }>::run::<false>(&eq), eq);
    let mut deep = x.clone();
    for _ in 0..2000 {
        deep = nm.mkNode(Kind::BITVECTOR_ADD, (&deep, &y));
    }
    let flat = RewriteRule::<{ FlattenAssocCommut as u32 }>::run::<false>(&deep);
    assert_eq!(flat.getNumChildren(), 2001);
    assert_eq!(flat[2000], *x);
    assert!(flat.begin().take(2000).all(|n| n == &y));
}

#[test]
fn bv_full_rewriter_preserves_stage_order_and_deep_caches() {
    use eikon::theory::bv::theory_bv_rewriter::TheoryBVRewriter;
    use eikon::{BitVector, BitVectorExtract};
    let nm = NodeManager::new();
    let builtin = Rc::new(TheoryBuiltinRewriter::new(&nm));
    let boolean = Rc::new(TheoryBoolRewriter::new(&nm));
    let bv = Rc::new(TheoryBVRewriter::new(&nm));
    let rr = Rewriter::new(&nm);
    register(&rr, &builtin, &boolean);
    rr.registerTheoryRewriter(THEORY_BV, Some(bv.clone()));
    let c = NodeManager::mkBoundVar("c", &nm.mkBitVectorType(1));
    let d = NodeManager::mkBoundVar("d", &nm.mkBitVectorType(1));
    let zero = nm.mkConst(&BitVector::new(8, 0));
    let q = nm.mkNode(Kind::BITVECTOR_ITE, (&d, &zero, &zero));
    let n = nm.mkNode(Kind::BITVECTOR_ITE, (&c, &q, &q));
    let first = bv.preRewrite(&n);
    assert_eq!(first.d_status, REWRITE_AGAIN);
    assert_eq!(first.d_node, q);
    assert_eq!(rr.rewrite(&n), zero);
    assert_eq!(rr.rewrite(&n), zero);
    let x = NodeManager::mkBoundVar("x", &nm.mkBitVectorType(8));
    let hi = nm.mkNode(&nm.mkConst(&BitVectorExtract::new(7, 4)), &x);
    let lo = nm.mkNode(&nm.mkConst(&BitVectorExtract::new(3, 0)), &x);
    let joined = nm.mkNode(Kind::BITVECTOR_CONCAT, (&hi, &lo));
    assert_eq!(rr.rewrite(&joined), x);
    let whole = nm.mkNode(&nm.mkConst(&BitVectorExtract::new(7, 0)), &joined);
    assert_eq!(rr.rewrite(&whole), x);
    let mut deep = x.clone();
    for _ in 0..6000 {
        deep = nm.mkNode(Kind::BITVECTOR_NOT, &deep);
    }
    assert_eq!(rr.rewrite(&deep), x);
    let mut sum = x.clone();
    for _ in 0..2000 {
        sum = nm.mkNode(Kind::BITVECTOR_ADD, (&sum, &zero));
    }
    assert_eq!(rr.rewrite(&sum), x);
    assert_eq!(rr.rewrite(&rr.rewrite(&sum)), x);
}

#[test]
fn bv_full_constant_rewrites_match_integer_semantics() {
    use eikon::BitVector;
    use eikon::theory::bv::theory_bv_rewriter::TheoryBVRewriter;
    let nm = NodeManager::new();
    let builtin = Rc::new(TheoryBuiltinRewriter::new(&nm));
    let boolean = Rc::new(TheoryBoolRewriter::new(&nm));
    let bv = Rc::new(TheoryBVRewriter::new(&nm));
    let rr = Rewriter::new(&nm);
    register(&rr, &builtin, &boolean);
    rr.registerTheoryRewriter(THEORY_BV, Some(bv.clone()));
    for width in 1..=4 {
        let modulus = 1u64 << width;
        let mask = modulus - 1;
        let signed = |v: u64| {
            if v < modulus / 2 {
                v as i64
            } else {
                v as i64 - modulus as i64
            }
        };
        let min = -(modulus as i64) / 2;
        let max = modulus as i64 / 2 - 1;
        for x in 0..modulus {
            for y in 0..modulus {
                let a = nm.mkConst(&BitVector::new(width, x));
                let b = nm.mkConst(&BitVector::new(width, y));
                let sx = signed(x);
                let sy = signed(y);
                let sdiv = if sy == 0 {
                    if sx < 0 { 1 } else { -1 }
                } else {
                    sx / sy
                };
                let srem = if sy == 0 { sx } else { sx % sy };
                let smod = if srem != 0 && (srem < 0) != (sy < 0) && sy != 0 {
                    srem + sy
                } else {
                    srem
                };
                let ashr = if y >= width as u64 {
                    if sx < 0 { -1 } else { 0 }
                } else {
                    sx >> y
                };
                let values = [
                    (Kind::BITVECTOR_ADD, x + y),
                    (Kind::BITVECTOR_MULT, x * y),
                    (Kind::BITVECTOR_SUB, x.wrapping_sub(y)),
                    (Kind::BITVECTOR_AND, x & y),
                    (Kind::BITVECTOR_OR, x | y),
                    (Kind::BITVECTOR_XOR, x ^ y),
                    (Kind::BITVECTOR_XNOR, !(x ^ y)),
                    (Kind::BITVECTOR_NAND, !(x & y)),
                    (Kind::BITVECTOR_NOR, !(x | y)),
                    (Kind::BITVECTOR_UDIV, x.checked_div(y).unwrap_or(mask)),
                    (Kind::BITVECTOR_UREM, if y == 0 { x } else { x % y }),
                    (Kind::BITVECTOR_SDIV, sdiv as u64),
                    (Kind::BITVECTOR_SREM, srem as u64),
                    (Kind::BITVECTOR_SMOD, smod as u64),
                    (
                        Kind::BITVECTOR_SHL,
                        if y >= width as u64 { 0 } else { x << y },
                    ),
                    (
                        Kind::BITVECTOR_LSHR,
                        if y >= width as u64 { 0 } else { x >> y },
                    ),
                    (Kind::BITVECTOR_ASHR, ashr as u64),
                ];
                for (kind, expected) in values {
                    let n = nm.mkNode(kind, (&a, &b));
                    let r = rr.rewrite(&n);
                    assert_eq!(
                        r,
                        nm.mkConst(&BitVector::new(width, expected & mask)),
                        "{kind:?} at width {width}, {x}, {y}"
                    );
                }
                for (kind, expected) in [
                    (Kind::BITVECTOR_ULT, x < y),
                    (Kind::BITVECTOR_ULE, x <= y),
                    (Kind::BITVECTOR_UGT, x > y),
                    (Kind::BITVECTOR_UGE, x >= y),
                    (Kind::BITVECTOR_SLT, sx < sy),
                    (Kind::BITVECTOR_SLE, sx <= sy),
                    (Kind::BITVECTOR_SGT, sx > sy),
                    (Kind::BITVECTOR_SGE, sx >= sy),
                    (Kind::BITVECTOR_UADDO, x + y > mask),
                    (Kind::BITVECTOR_SADDO, sx + sy < min || sx + sy > max),
                    (Kind::BITVECTOR_UMULO, x * y > mask),
                    (Kind::BITVECTOR_SMULO, sx * sy < min || sx * sy > max),
                    (Kind::BITVECTOR_USUBO, x < y),
                    (Kind::BITVECTOR_SSUBO, sx - sy < min || sx - sy > max),
                    (Kind::BITVECTOR_SDIVO, sx == min && sy == -1),
                    (Kind::EQUAL, x == y),
                ] {
                    let n = nm.mkNode(kind, (&a, &b));
                    assert_eq!(
                        rr.rewrite(&n),
                        nm.mkConst(&expected),
                        "{kind:?} at width {width}, {x}, {y}"
                    );
                }
                for (kind, expected) in [
                    (Kind::BITVECTOR_COMP, x == y),
                    (Kind::BITVECTOR_ULTBV, x < y),
                    (Kind::BITVECTOR_SLTBV, sx < sy),
                ] {
                    assert_eq!(
                        rr.rewrite(&nm.mkNode(kind, (&a, &b))),
                        nm.mkConst(&BitVector::new(1, u32::from(expected)))
                    );
                }
            }
        }
    }
}

#[test]
fn bv_named_rule_contexts_and_polynomial_equality() {
    use eikon::theory::bv::theory_bv_rewriter::TheoryBVRewriter;
    use eikon::{BitVector, BitVectorRepeat, ProofRewriteRule};
    let nm = NodeManager::new();
    let builtin = Rc::new(TheoryBuiltinRewriter::new(&nm));
    let boolean = Rc::new(TheoryBoolRewriter::new(&nm));
    let bv = Rc::new(TheoryBVRewriter::new(&nm));
    let rr = Rewriter::new(&nm);
    register(&rr, &builtin, &boolean);
    rr.registerTheoryRewriter(THEORY_BV, Some(bv.clone()));
    let x = NodeManager::mkBoundVar("x", &nm.mkBitVectorType(8));
    let y = NodeManager::mkBoundVar("y", &nm.mkBitVectorType(8));
    let one = nm.mkConst(&BitVector::new(8, 1));
    let a = nm.mkNode(Kind::BITVECTOR_ADD, (&x, &y));
    let b = nm.mkNode(Kind::BITVECTOR_ADD, (&y, &x));
    let eq = a.eqNode(&b);
    let rule = ProofRewriteRule::MACRO_BV_EQ_SOLVE;
    let r = bv.rewriteViaRule(rule, &eq);
    assert_eq!(r, nm.mkConst(&true));
    assert_eq!(rr.rewriteViaRule(rule, &eq), r);
    assert_eq!(bv.findRule(&eq, &r, TheoryRewriteCtx::POST_DSL), rule);
    assert_eq!(
        rr.findRule(&eq, &r, TheoryRewriteCtx::PRE_DSL),
        ProofRewriteRule::NONE
    );
    assert_eq!(
        bv.findRule(&eq, &r, TheoryRewriteCtx::DSL_SUBCALL),
        ProofRewriteRule::NONE
    );
    let conflict = nm.mkNode(Kind::BITVECTOR_ADD, (&x, &one)).eqNode(&x);
    assert_eq!(bv.rewriteViaRule(rule, &conflict), nm.mkConst(&false));
    assert!(bv.rewriteViaRule(rule, &x.eqNode(&x)).isNull());
    assert!(bv.rewriteViaRule(rule, &x.eqNode(&y)).isNull());
    assert!(
        bv.rewriteViaRule(ProofRewriteRule::BETA_REDUCE, &x)
            .isNull()
    );
    let repeat = nm.mkNode(&nm.mkConst(&BitVectorRepeat::new(2)), &x);
    let repeated = nm.mkNode(Kind::BITVECTOR_CONCAT, (&x, &x));
    assert_eq!(
        bv.rewriteViaRule(ProofRewriteRule::BV_REPEAT_ELIM, &repeat),
        repeated
    );
    assert_eq!(
        rr.findRule(&repeat, &repeated, TheoryRewriteCtx::PRE_DSL),
        ProofRewriteRule::BV_REPEAT_ELIM
    );
    assert_eq!(
        rr.findRule(&repeat, &repeated, TheoryRewriteCtx::POST_DSL),
        ProofRewriteRule::NONE
    );
    assert_eq!(bv.expandDefinition(&x), x);
}

#[test]
fn bv_overflow_expansion_preserves_symbolic_and_constant_behavior() {
    use eikon::BitVector;
    use eikon::theory::bv::theory_bv_rewriter::TheoryBVRewriter;
    let nm = NodeManager::new();
    let builtin = Rc::new(TheoryBuiltinRewriter::new(&nm));
    let boolean = Rc::new(TheoryBoolRewriter::new(&nm));
    let bv = Rc::new(TheoryBVRewriter::new(&nm));
    let rr = Rewriter::new(&nm);
    register(&rr, &builtin, &boolean);
    rr.registerTheoryRewriter(THEORY_BV, Some(bv.clone()));
    let width = 4;
    let ty = nm.mkBitVectorType(width);
    let x = NodeManager::mkBoundVar("x", &ty);
    let y = NodeManager::mkBoundVar("y", &ty);
    let signed = |v: i64| if v < 8 { v } else { v - 16 };
    for kind in [
        Kind::BITVECTOR_UADDO,
        Kind::BITVECTOR_SADDO,
        Kind::BITVECTOR_UMULO,
        Kind::BITVECTOR_SMULO,
        Kind::BITVECTOR_USUBO,
        Kind::BITVECTOR_SSUBO,
    ] {
        let n = nm.mkNode(kind, (&x, &y));
        assert_eq!(rr.rewrite(&n), n);
        let expansion = bv.expandDefinition(&n);
        assert_ne!(expansion, n);
        assert_eq!(TheoryBVRewriter::eliminateOverflows(&n), expansion);
        let expanded = rr.rewrite(&expansion);
        for xv in 0..16 {
            for yv in 0..16 {
                let sx = signed(xv);
                let sy = signed(yv);
                let expected = match kind {
                    Kind::BITVECTOR_UADDO => xv + yv >= 16,
                    Kind::BITVECTOR_SADDO => !(-8..=7).contains(&(sx + sy)),
                    Kind::BITVECTOR_UMULO => xv * yv >= 16,
                    Kind::BITVECTOR_SMULO => !(-8..=7).contains(&(sx * sy)),
                    Kind::BITVECTOR_USUBO => xv < yv,
                    _ => !(-8..=7).contains(&(sx - sy)),
                };
                let vals = [
                    nm.mkConst(&BitVector::new(width, xv)),
                    nm.mkConst(&BitVector::new(width, yv)),
                ];
                let result = Evaluator::new(Some(&rr), None).eval(
                    &expanded,
                    &[x.clone(), y.clone()],
                    &vals,
                    None,
                );
                assert_eq!(result, nm.mkConst(&expected));
            }
        }
    }
}
