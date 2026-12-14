use std::rc::Rc;

use eikon::options::proof_options::ProofCheckMode;
use eikon::proof::method_id::{MethodId, mkMethodId};
use eikon::proof::proof_checker::ProofChecker;
use eikon::proof::proof_node_algorithm::getFreeAssumptions;
use eikon::proof::proof_node_manager::ProofNodeManager;
use eikon::proof::proof_rule_checker::ProofRuleChecker;
use eikon::rewriter::rewrites::mkRewriteRuleNode;
use eikon::smt::env::Env;
use eikon::theory::THEORY_UF;
use eikon::theory::booleans::proof_checker::BoolProofRuleChecker;
use eikon::theory::builtin::proof_checker::BuiltinProofRuleChecker;
use eikon::theory::uf::theory_uf_rewriter::TheoryUfRewriter;
use eikon::{Kind, Node, NodeManager, ProofRewriteRule, ProofRule};

#[test]
fn boolean_refutation_checks_and_scopes_through_registered_rules() {
    use ProofRule::*;
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    let opts = env.getOptions();
    opts.borrow_mut().write_proof().proofCheck = ProofCheckMode::EAGER;
    let pc = Rc::new(ProofChecker::new(
        &env.getStatisticsRegistry(),
        ProofCheckMode::EAGER,
        None,
    ));
    Rc::new(BuiltinProofRuleChecker::new(&nm, &env.getRewriter(), &env)).registerTo(&pc);
    Rc::new(BoolProofRuleChecker::new(&nm)).registerTo(&pc);
    let pnm = Rc::new(ProofNodeManager::new(&nm, &opts, &env.getRewriter(), &pc));
    env.finishInit(Some(&pnm));

    let p = NodeManager::mkDummySkolem("p", &nm.booleanType(), None);
    let q = NodeManager::mkDummySkolem("q", &nm.booleanType(), None);
    let np = p.notNode();
    let nq = q.notNode();
    let mut clauses = [(&p, &q), (&np, &q), (&p, &nq), (&np, &nq)]
        .map(|(a, b)| nm.mkNode(Kind::OR, (a, b)))
        .to_vec();
    let assumptions: Vec<_> = clauses.iter().map(|clause| pnm.mkAssume(clause)).collect();
    let truth = nm.mkConst(&true);
    let falsity = nm.mkConst(&false);
    let derive_unit = |children, lit: &Node| {
        let resolution = pnm
            .mkNode(
                RESOLUTION,
                children,
                &[truth.clone(), p.clone()],
                &nm.mkNode(Kind::OR, (lit, lit)),
            )
            .unwrap();
        pnm.mkNode(FACTORING, &[resolution], &[], lit).unwrap()
    };
    let q_proof = derive_unit(&assumptions[..2], &q);
    let nq_proof = derive_unit(&assumptions[2..], &nq);
    let proof = pnm
        .mkNode(RESOLUTION, &[q_proof, nq_proof], &[truth, q], &falsity)
        .unwrap();
    assert_eq!(proof.getResult(), falsity);

    let mut free = Vec::new();
    getFreeAssumptions(&proof, &mut free);
    free.sort();
    assert_eq!(free, clauses);
    let scoped = pnm
        .mkScope(&proof, &mut clauses, true, true, &Node::null())
        .unwrap();
    assert_eq!(scoped.getRule(), SCOPE);
    assert_eq!(scoped.getResult(), nm.mkAnd(&clauses).notNode());
    assert!(scoped.isClosed());
}

#[test]
fn builtin_rewrite_rules_use_the_environment_and_reject_invalid_normalizations() {
    use ProofRule::*;
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    let pc = ProofChecker::new(&env.getStatisticsRegistry(), ProofCheckMode::EAGER, None);
    Rc::new(BuiltinProofRuleChecker::new(&nm, &env.getRewriter(), &env)).registerTo(&pc);
    let p = NodeManager::mkDummySkolem("p", &nm.booleanType(), None);
    let t = nm.mkConst(&true);
    let f = nm.mkConst(&false);
    let not_true = t.notNode();
    let evaluate = pc.checkDebug(
        EVALUATE,
        &[],
        std::slice::from_ref(&not_true),
        &Node::null(),
    );
    assert_eq!(evaluate, not_true.eqNode(&f));
    let args = [p.clone(), mkMethodId(&nm, MethodId::RW_IDENTITY)];
    assert_eq!(
        pc.checkDebug(MACRO_REWRITE, &[], &args, &Node::null()),
        p.eqNode(&p)
    );
    assert!(
        pc.checkDebug(
            MACRO_SR_PRED_INTRO,
            &[],
            std::slice::from_ref(&p),
            &Node::null()
        )
        .isNull()
    );
    assert!(
        pc.checkDebug(
            MACRO_SR_PRED_TRANSFORM,
            std::slice::from_ref(&p),
            std::slice::from_ref(&t),
            &Node::null()
        )
        .isNull()
    );
    assert_eq!(
        pc.checkDebug(DISTINCT_VALUES, &[], &[t.clone(), f], &Node::null()),
        t.eqNode(&nm.mkConst(&false)).notNode()
    );

    env.getRewriter()
        .registerTheoryRewriter(THEORY_UF, Some(Rc::new(TheoryUfRewriter::new(&nm))));
    let distinct = nm.mkNode(Kind::DISTINCT, (&p, &t));
    let eq = distinct.eqNode(&p.eqNode(&t).notNode());
    let rule = mkRewriteRuleNode(&nm, ProofRewriteRule::DISTINCT_ELIM);
    assert_eq!(
        pc.checkDebug(
            THEORY_REWRITE,
            &[],
            &[rule.clone(), eq.clone()],
            &Node::null()
        ),
        eq
    );
    assert!(
        pc.checkDebug(
            THEORY_REWRITE,
            &[],
            &[rule, distinct.eqNode(&t)],
            &Node::null()
        )
        .isNull()
    );

    let idempotent = nm.mkAnd(&[p.clone(), p.clone()]).eqNode(&p);
    let absorption = nm.mkOr(&[p.clone(), t.clone()]).eqNode(&t);
    for (id, eq) in [(ACI_NORM, idempotent), (ABSORB, absorption)] {
        assert_eq!(
            pc.checkDebug(id, &[], std::slice::from_ref(&eq), &Node::null()),
            eq
        );
        let invalid = p.eqNode(&t);
        assert!(pc.checkDebug(id, &[], &[invalid], &Node::null()).isNull());
    }
}
