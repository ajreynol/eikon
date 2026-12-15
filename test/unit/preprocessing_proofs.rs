use std::rc::Rc;

use eikon::options::proof_options::ProofCheckMode;
use eikon::preprocessing::assertion_pipeline::AssertionPipeline;
use eikon::proof::proof_checker::ProofChecker;
use eikon::proof::proof_generator::ProofGenerator;
use eikon::proof::proof_node_algorithm::getFreeAssumptions;
use eikon::proof::proof_node_manager::ProofNodeManager;
use eikon::proof::proof_rule_checker::ProofRuleChecker;
use eikon::proof::trust_id::TrustId;
use eikon::proof::trust_node::TrustNode;
use eikon::smt::env::Env;
use eikon::smt::preprocess_proof_generator::PreprocessProofGenerator;
use eikon::theory::booleans::proof_checker::BoolProofRuleChecker;
use eikon::theory::booleans::theory_bool_rewriter::TheoryBoolRewriter;
use eikon::theory::builtin::proof_checker::BuiltinProofRuleChecker;
use eikon::theory::builtin::theory_builtin_rewriter::TheoryBuiltinRewriter;
use eikon::theory::uf::proof_checker::UfProofRuleChecker;
use eikon::theory::uf::theory_uf_rewriter::TheoryUfRewriter;
use eikon::theory::{THEORY_BOOL, THEORY_BUILTIN, THEORY_UF};
use eikon::{Kind, NodeManager, ProofRule};

#[test]
fn assertion_pipeline_reconstructs_preprocessing_proofs_from_input() {
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    let opts = env.getOptions();
    opts.borrow_mut().write_proof().proofCheck = ProofCheckMode::EAGER;
    let rew = env.getRewriter();
    rew.registerTheoryRewriter(THEORY_BOOL, Some(Rc::new(TheoryBoolRewriter::new(&nm))));
    rew.registerTheoryRewriter(
        THEORY_BUILTIN,
        Some(Rc::new(TheoryBuiltinRewriter::new(&nm))),
    );
    rew.registerTheoryRewriter(THEORY_UF, Some(Rc::new(TheoryUfRewriter::new(&nm))));
    let pc = Rc::new(ProofChecker::new(
        &env.getStatisticsRegistry(),
        ProofCheckMode::EAGER,
        None,
    ));
    Rc::new(BuiltinProofRuleChecker::new(&nm, &rew, &env)).registerTo(&pc);
    Rc::new(BoolProofRuleChecker::new(&nm)).registerTo(&pc);
    Rc::new(UfProofRuleChecker::new(&nm)).registerTo(&pc);
    let pnm = Rc::new(ProofNodeManager::new(&nm, &opts, &rew, &pc));
    env.finishInit_pnm(Some(&pnm));
    let user = env.getUserContext();
    let pppg = Rc::new(PreprocessProofGenerator::new(&pnm, Some(&user), None));
    let mut pipeline = AssertionPipeline::new(&env);
    pipeline.enableProofs(&pppg);

    let [p, q, r] =
        ["p", "q", "r"].map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    let input = nm.mkAnd(&[nm.mkAnd(&[p.notNode().notNode(), q.clone()]), r.clone()]);
    pipeline.push_back(&input, true, None, None, true);
    assert_eq!(pipeline.r#ref(), &[p.clone(), q.clone(), r]);

    user.push();
    let replacement = nm.mkNode(Kind::ITE, (&q, &p, &p));
    let rewrite = TrustNode::mkTrustRewrite(&p, &replacement, None);
    pipeline.replaceTrusted(0, &rewrite, Some(TrustId::FLATTENING_REWRITE));
    assert_eq!(pipeline[0], replacement);

    let proof = pppg.getProofFor(&replacement).unwrap();
    assert_eq!(proof.getResult(), replacement);
    assert_eq!(proof.getRule(), ProofRule::EQ_RESOLVE);
    assert_eq!(proof.getChildren()[1].getRule(), ProofRule::TRANS);
    let mut assumptions = Vec::new();
    getFreeAssumptions(&proof, &mut assumptions);
    assert_eq!(assumptions, std::slice::from_ref(&input));

    let lemma = q.eqNode(&q);
    pipeline.pushBackTrusted(
        &TrustNode::mkTrustLemma(&lemma, None),
        Some(TrustId::THEORY_LEMMA),
        false,
    );
    let proof = pppg.getProofFor(&lemma).unwrap();
    assert_eq!(proof.getRule(), ProofRule::TRUST);
    assert!(proof.isClosed());

    let size = pipeline.size();
    pipeline.enableStoreSubstsInAsserts();
    pipeline.addSubstitutionNode(&lemma, None, Some(TrustId::SUBS_EQ));
    assert_eq!(pipeline[size + 1], nm.mkConst(&true));
    assert!(!pipeline.isSubstsIndex(size));
    assert!(pipeline.isSubstsIndex(size + 1));

    pipeline.clear();
    assert!(!pipeline.isSubstsIndex(size + 1));
    user.pop();
    assert!(pppg.getProofFor(&replacement).is_none());
    assert!(pppg.getProofFor(&lemma).is_none());
    assert_eq!(
        pppg.getProofFor(&input).unwrap().getRule(),
        ProofRule::ASSUME
    );
}

#[test]
fn assertion_pipeline_stops_at_false_without_proofs() {
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    let mut pipeline = AssertionPipeline::new(&env);
    let [p, q, k] =
        ["p", "q", "k"].map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    let falsity = nm.mkConst(&false);
    pipeline.push_back(&p, true, None, None, false);
    pipeline.getIteSkolemMap_mut().insert(0, k);
    let input = nm.mkAnd(&[p.clone(), nm.mkAnd(&[falsity.clone(), q.clone()])]);
    pipeline.push_back(&input, true, None, None, false);
    pipeline.push_back(&q, true, None, None, false);
    assert!(pipeline.isInConflict());
    assert_eq!(pipeline.r#ref(), &[falsity]);
    assert!(pipeline.getIteSkolemMap().is_empty());
    pipeline.clear();
    assert!(!pipeline.isInConflict());
    pipeline.push_back(&p, true, None, None, false);
    assert_eq!(pipeline.r#ref(), &[p]);
}
