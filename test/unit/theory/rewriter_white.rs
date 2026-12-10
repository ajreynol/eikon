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
