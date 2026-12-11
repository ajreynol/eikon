//! Trust/eager proof construction regressions; no upstream test counterpart.
//! The shared callbacks check construction contracts, not SMT refutations.
use super::lazy_proofs::Setup;
use eikon::options::proof_options::ProofCheckMode;
use eikon::proof::eager_proof_generator::EagerProofGenerator;
use eikon::proof::lazy_proof::LazyCDProof;
use eikon::proof::proof::CDProof;
use eikon::proof::proof_generator::{CDPOverwrite as O, ProofGenerator};
use eikon::proof::proof_step_buffer::ProofStepBuffer;
use eikon::proof::trust_id::{TrustId, getTrustId, mkTrustId};
use eikon::proof::trust_node::{TrustNode, TrustNodeKind as K};
use eikon::proof::trust_proof_generator::TrustProofGenerator;
use eikon::rewriter::rewrites::{getRewriteRule, mkRewriteRuleNode};
use eikon::{Kind, Node, ProofRewriteRule, ProofRule, Rational};
use std::rc::Rc;

fn shared(g: &Rc<EagerProofGenerator>) -> Rc<dyn ProofGenerator> {
    g.clone()
}
fn eager(s: &Setup, bound: bool) -> Rc<EagerProofGenerator> {
    Rc::new(EagerProofGenerator::new(
        &s.pnm,
        if bound { Some(&s.ctx) } else { None },
        "test-eager",
    ))
}

#[test]
fn trust_and_rewrite_identifiers_roundtrip_and_refuse_invalid_numbers() {
    let s = Setup::new();
    for (index, id) in TrustId::ALL.iter().enumerate() {
        assert_eq!(*id as usize, index);
        let n = mkTrustId(&s.nm, *id);
        let mut decoded = TrustId::NONE;
        assert_eq!(n.getKind(), Kind::CONST_INTEGER);
        assert!(getTrustId(&n, &mut decoded));
        assert_eq!(decoded, *id);
    }
    for (index, id) in ProofRewriteRule::ALL.iter().enumerate() {
        assert_eq!(*id as usize, index);
        let n = mkRewriteRuleNode(&s.nm, *id);
        let mut decoded = ProofRewriteRule::NONE;
        assert!(getRewriteRule(&n, &mut decoded));
        assert_eq!(decoded, *id);
    }
    for bad in [
        Node::null(),
        s.nm.mkConst(&true),
        s.nm.mkConstReal(&Rational::from(2)),
        s.nm.mkConstInt(&Rational::from(-1)),
        s.nm.mkConstInt(&Rational::from(u32::MAX)),
        s.nm.mkConstInt(&Rational::from(1u64 << 32)),
    ] {
        let mut tid = TrustId::THEORY_LEMMA;
        let mut rid = ProofRewriteRule::MACRO_BOOL_NNF_NORM;
        assert!(!getTrustId(&bad, &mut tid));
        assert_eq!(tid, TrustId::THEORY_LEMMA);
        assert!(!getRewriteRule(&bad, &mut rid));
        assert_eq!(rid, ProofRewriteRule::MACRO_BOOL_NNF_NORM);
    }
    let mut tid = TrustId::NONE;
    let mut rid = ProofRewriteRule::NONE;
    assert!(!getTrustId(
        &s.nm.mkConstInt(&Rational::from(TrustId::ALL.len() as u32)),
        &mut tid
    ));
    assert!(!getRewriteRule(
        &s.nm
            .mkConstInt(&Rational::from(ProofRewriteRule::ALL.len() as u32)),
        &mut rid
    ));
}

#[test]
fn trust_node_keys_distinguish_explanations_conflicts_and_rewrites() {
    let s = Setup::new();
    let (p, q) = (s.fact("p"), s.fact("q"));
    let g = eager(&s, true);
    let pg = shared(&g);
    let cases = [
        (
            TrustNode::mkTrustConflict(&p, None),
            K::CONFLICT,
            p.notNode(),
            p.clone(),
        ),
        (
            TrustNode::mkTrustLemma(&p, None),
            K::LEMMA,
            p.clone(),
            p.clone(),
        ),
        (
            TrustNode::mkTrustPropExp(&p, &q, None),
            K::PROP_EXP,
            s.nm.mkNode(Kind::IMPLIES, (&q, &p)),
            q.clone(),
        ),
        (
            TrustNode::mkTrustRewrite(&p, &q, None),
            K::REWRITE,
            p.eqNode(&q),
            q.clone(),
        ),
    ];
    for (tn, kind, proven, node) in cases {
        assert_eq!(tn.getKind(), kind);
        assert_eq!(tn.getProven(), proven);
        assert_eq!(tn.getNode(), node);
        assert!(tn.toProofNode().is_none());
        assert_eq!(tn.identifyGenerator(), "null");
        let pf = s.proof(&proven, &[]);
        g.setProofFor(&proven, &pf);
        let replacement = TrustNode::mkReplaceGenTrustNode(&tn, Some(&pg));
        assert_eq!(replacement.getKind(), kind);
        assert_eq!(replacement.getProven(), proven);
        assert!(Rc::ptr_eq(&replacement.toProofNode().unwrap(), &pf));
        let direct = TrustNode::mkTrustNode(kind, &proven, Some(&pg));
        assert_eq!(direct.getNode(), node);
    }
    let n = TrustNode::default();
    assert!(n.isNull());
    assert_eq!(n.getKind(), K::INVALID);
    assert_eq!(K::INVALID.toString(), "?");
}

#[test]
fn eager_cache_overwrites_and_restores_context_without_retaining_generators() {
    for bound in [false, true] {
        let s = Setup::new();
        let (p, q) = (s.fact("p"), s.fact("q"));
        let g = eager(&s, bound);
        let first = s.proof(&p, &[]);
        g.setProofFor(&p, &first);
        let tn = g.mkTrustNode(&p, Some(&first), false);
        s.ctx.push();
        let second = s.proof(&p, &[]);
        g.setProofFor(&p, &second);
        g.setProofFor(&q, &s.proof(&q, &[]));
        assert!(Rc::ptr_eq(&tn.toProofNode().unwrap(), &second));
        s.ctx.pop();
        assert_eq!(g.hasProofFor(&q), !bound);
        assert!(Rc::ptr_eq(
            &g.getProofFor(&p).unwrap(),
            if bound { &first } else { &second }
        ));
        let weak = Rc::downgrade(&g);
        drop(g);
        assert!(weak.upgrade().is_none());
    }
}

#[test]
fn eager_wrappers_preserve_existing_proofs_and_null_failures() {
    let s = Setup::new();
    let (p, q) = (s.fact("p"), s.fact("q"));
    let g = eager(&s, true);
    let neg = p.notNode();
    let pf = s.proof(&neg, &[]);
    let conflict = g.mkTrustNode(&p, Some(&pf), true);
    assert_eq!(conflict.getNode(), p);
    assert_eq!(conflict.getProven(), neg);
    assert!(Rc::ptr_eq(&conflict.toProofNode().unwrap(), &pf));
    let eq = p.eqNode(&q);
    let pf = s.proof(&eq, &[]);
    assert!(Rc::ptr_eq(
        &g.mkTrustedRewrite(&p, &q, Some(&pf)).toProofNode().unwrap(),
        &pf
    ));
    let implication = s.nm.mkNode(Kind::IMPLIES, (&q, &p));
    let pf = s.proof(&implication, &[]);
    let exp = g.mkTrustedPropagation(&p, &q, Some(&pf));
    assert_eq!(exp.getNode(), q);
    assert_eq!(exp.getProven(), implication);
    assert!(g.mkTrustNode(&p, None, false).isNull());
    assert!(g.mkTrustedRewrite(&p, &q, None).isNull());
    assert!(g.mkTrustedPropagation(&p, &q, None).isNull());
}

#[test]
fn scoped_eager_conflicts_prove_their_cached_conclusion_in_every_check_mode() {
    for mode in [
        ProofCheckMode::NONE,
        ProofCheckMode::LAZY,
        ProofCheckMode::EAGER_SIMPLE,
        ProofCheckMode::EAGER,
    ] {
        let s = Setup::new();
        let (p, q, r) = (s.fact("p"), s.fact("q"), s.fact("r"));
        let g = eager(&s, true);
        s.opts.borrow_mut().write_proof().proofCheck = mode;
        s.pc.setProofCheckMode(mode);
        s.opts.borrow_mut().write_smt().produceProofs = true;
        for premises in [vec![q.clone()], vec![q.clone(), r.clone()]] {
            let tn = g.mkTrustNodeTrusted(&p, TrustId::THEORY_LEMMA, &premises, &[], true);
            let pf = tn.toProofNode().unwrap();
            let mut assumptions = premises.clone();
            assumptions.push(p.clone());
            let conf = s.nm.mkNode(Kind::AND, &assumptions);
            assert_eq!(tn.getKind(), K::CONFLICT);
            assert_eq!(tn.getNode(), conf);
            assert_eq!(tn.getProven(), conf.notNode());
            assert_eq!(pf.getResult(), tn.getProven());
            assert_eq!(pf.getRule(), ProofRule::SCOPE);
            assert!(pf.isClosed());
            assert_eq!(pf.getChildren()[0].getRule(), ProofRule::CONTRA);
            tn.debugCheckClosed(&s.opts.borrow(), "test", "test", true);
        }
    }
}

#[test]
fn eager_scoped_lemmas_splits_and_named_rewrites_keep_their_obligations() {
    let s = Setup::new();
    let (p, q, r) = (s.fact("p"), s.fact("q"), s.fact("r"));
    let g = eager(&s, true);
    let lemma = g.mkTrustNodeTrusted(
        &p,
        TrustId::THEORY_LEMMA,
        &[q.clone(), r.clone()],
        &[],
        false,
    );
    assert_eq!(
        lemma.getProven(),
        s.nm.mkNode(Kind::IMPLIES, (&s.nm.mkNode(Kind::AND, (&q, &r)), &p))
    );
    assert!(lemma.toProofNode().unwrap().isClosed());
    let split = g.mkTrustNodeSplit(&p);
    assert_eq!(split.getProven(), p.orNode(&p.notNode()));
    assert_eq!(split.toProofNode().unwrap().getRule(), ProofRule::SPLIT);
    let rewrite = g.mkTrustNodeRewrite(&p, &q, ProofRewriteRule::MACRO_BOOL_NNF_NORM);
    let pf = rewrite.toProofNode().unwrap();
    assert_eq!(pf.getRule(), ProofRule::THEORY_REWRITE);
    let mut id = ProofRewriteRule::NONE;
    assert!(getRewriteRule(&pf.getArguments()[0], &mut id));
    assert_eq!(id, ProofRewriteRule::MACRO_BOOL_NNF_NORM);
    assert_eq!(rewrite.getProven(), p.eqNode(&q));
}

#[test]
fn trusted_helpers_keep_argument_order_policies_and_child_requirements() {
    let s = Setup::new();
    let (p, q, r) = (s.fact("p"), s.fact("q"), s.fact("r"));
    let d = CDProof::new(&s.pnm, Some(&s.ctx), "test", true);
    assert!(!d.addTrustedStep(
        &p,
        TrustId::THEORY_LEMMA,
        std::slice::from_ref(&q),
        &[],
        true,
        O::ASSUME_ONLY
    ));
    assert!(!d.hasFact(&p));
    assert!(d.addTrustedStep(
        &p,
        TrustId::SUBS_MAP,
        std::slice::from_ref(&q),
        std::slice::from_ref(&r),
        false,
        O::ASSUME_ONLY
    ));
    let pf = d.getProofFor(&p);
    let args = pf.getArguments();
    assert_eq!(
        args,
        vec![mkTrustId(&s.nm, TrustId::SUBS_MAP), p.clone(), r.clone()]
    );
    assert_eq!(pf.getChildren()[0].getResult(), q);
    d.addTrustedStep(&p, TrustId::THEORY_LEMMA, &[], &[], false, O::NEVER);
    assert_eq!(pf.getArguments(), args);
    d.addTrustedStep(&p, TrustId::THEORY_LEMMA, &[], &[], false, O::ALWAYS);
    assert!(pf.isClosed());
    let b = ProofStepBuffer::new(None, true, true);
    assert!(b.addTrustedStep(
        TrustId::SUBS_MAP,
        std::slice::from_ref(&q),
        std::slice::from_ref(&r),
        &p
    ));
    let steps = b.getSteps();
    assert_eq!(steps[0].1.d_args, args);
    assert_eq!(steps[0].1.d_rule, ProofRule::TRUST);
    let pnm = s
        .pnm
        .mkTrustedNode(TrustId::SUBS_MAP, &[], std::slice::from_ref(&r), &p)
        .unwrap();
    assert_eq!(pnm.getArguments(), args);
    assert!(!d.addTheoryRewriteStep(&p, ProofRewriteRule::MACRO_BOOL_NNF_NORM, false, O::ALWAYS));
    let eq = p.eqNode(&q);
    assert!(d.addTheoryRewriteStep(
        &eq,
        ProofRewriteRule::MACRO_BOOL_NNF_NORM,
        false,
        O::ASSUME_ONLY
    ));
    assert_eq!(d.getProofFor(&eq).getRule(), ProofRule::THEORY_REWRITE);
}

#[test]
fn lazy_null_generator_steps_and_trust_generators_build_explicit_placeholders() {
    let s = Setup::new();
    let (p, q) = (s.fact("p"), s.fact("q"));
    let d = LazyCDProof::new(&s.pnm, None, Some(&s.ctx), "test", true, true);
    d.addLazyStep_trusted(&p, None, TrustId::THEORY_LEMMA, true, "test", false);
    assert!(!d.hasGenerators());
    assert_eq!(d.getProofFor(&p).getRule(), ProofRule::TRUST);
    let g = TrustProofGenerator::new(&s.pnm, TrustId::SUBS_MAP, std::slice::from_ref(&q));
    let a = g.getProofFor(&p).unwrap();
    let b = g.getProofFor(&p).unwrap();
    assert!(!Rc::ptr_eq(&a, &b));
    assert_eq!(a.getArguments(), b.getArguments());
    assert_eq!(
        a.getArguments(),
        vec![mkTrustId(&s.nm, TrustId::SUBS_MAP), p, q]
    );
}

#[test]
fn trust_constructor_failures_abort() {
    if let Ok(case) = std::env::var("EIKON_TRUST_PROOF_ABORT") {
        let s = Setup::new();
        let p = s.fact("p");
        let q = s.fact("q");
        let g = eager(&s, true);
        match case.as_str() {
            "missing" => {
                let d = LazyCDProof::new(&s.pnm, None, None, "test", true, false);
                d.addLazyStep_trusted(&p, None, TrustId::NONE, false, "test", false);
            }
            "unavailable" => {
                TrustNode::mkTrustLemma(&p, Some(&shared(&g)));
            }
            "mismatch" => g.setProofFor(&p, &s.proof(&q, &[])),
            _ => unreachable!(),
        }
        panic!("expected abort");
    }
    let cases: &[&str] = if cfg!(feature = "assertions") {
        &["missing", "unavailable", "mismatch"]
    } else {
        &["missing"]
    };
    for case in cases {
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "trust_proofs::trust_constructor_failures_abort",
                "--nocapture",
            ])
            .env("EIKON_TRUST_PROOF_ABORT", case)
            .output()
            .unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::process::ExitStatusExt;
            assert_eq!(
                out.status.signal(),
                Some(6),
                "{}",
                String::from_utf8_lossy(&out.stderr)
            );
        }
        #[cfg(not(unix))]
        assert!(!out.status.success());
    }
}
