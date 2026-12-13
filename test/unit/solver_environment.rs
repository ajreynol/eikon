use std::rc::Rc;

use eikon::expr::skolem_manager::SkolemManager;
use eikon::options::proof_options::ProofCheckMode;
use eikon::options::smt_options::ProofMode;
use eikon::proof::method_id::{MethodId, addMethodIds, getMethodIds};
use eikon::proof::proof_checker::ProofChecker;
use eikon::proof::proof_node_manager::ProofNodeManager;
use eikon::proof::proof_rule_checker::ProofRuleChecker;
use eikon::proof::trust_node::TrustNode;
use eikon::smt::env::Env;
use eikon::smt::env_obj::EnvObj;
use eikon::smt::term_formula_removal::RemoveTermFormulas;
use eikon::theory::booleans::proof_checker::BoolProofRuleChecker;
use eikon::theory::booleans::theory_bool_rewriter::TheoryBoolRewriter;
use eikon::theory::builtin::proof_checker::BuiltinProofRuleChecker;
use eikon::theory::builtin::theory_builtin_rewriter::TheoryBuiltinRewriter;
use eikon::theory::uf::proof_checker::UfProofRuleChecker;
use eikon::theory::uf::theory_uf_rewriter::TheoryUfRewriter;
use eikon::theory::{THEORY_ARRAYS, THEORY_BOOL, THEORY_BUILTIN, THEORY_UF};
use eikon::{Kind, LogicInfo, NodeManager, Options, ProofRule, Rational};

#[test]
fn boolean_term_skolems_follow_user_scope() {
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    env.setLogicInfo(LogicInfo::fromLogicString("QF_UF"));
    let obj = EnvObj::new(&env);
    let p = NodeManager::mkDummySkolem("p", &nm.booleanType(), None);
    assert_eq!(obj.logicInfo().getLogicString(), "QF_UF");
    assert_eq!(env.theoryOf_node(&p), THEORY_BOOL);

    let user = obj.userContext();
    let sat = obj.context();
    assert!(!Rc::ptr_eq(&user, &sat));
    user.push();
    sat.push();
    env.registerBooleanTermSkolem(&p);
    assert_eq!(env.theoryOf_node(&p), THEORY_UF);
    sat.pop();
    assert!(env.isBooleanTermSkolem(&p));
    user.pop();
    assert_eq!(env.theoryOf_node(&p), THEORY_BOOL);

    let sort = nm.mkSort();
    assert_eq!(env.theoryOf(&sort), THEORY_UF);
    env.setUninterpretedSortOwner(THEORY_ARRAYS);
    assert_eq!(env.theoryOf(&sort), THEORY_ARRAYS);
    assert!(!env.isFiniteType(&sort));
    obj.options()
        .borrow_mut()
        .write_quantifiers()
        .finiteModelFind = true;
    assert!(env.isFiniteType(&sort));
    assert!(!env.isFirstClassType(&nm.regExpType()));
}

#[test]
fn proof_mode_uses_the_shared_solver_options_and_a_nonowning_manager() {
    let nm = NodeManager::new();
    let mut opts = Options::default();
    opts.write_smt().proofMode = ProofMode::FULL;
    let env = Env::new(&nm, Some(&opts));
    assert!(!env.isProofProducing());
    let options = env.getOptions();
    let pc = Rc::new(ProofChecker::new(
        &env.getStatisticsRegistry(),
        options.borrow().proof().proofCheck,
    ));
    let pnm = Rc::new(ProofNodeManager::new(
        &nm,
        &options,
        &env.getRewriter(),
        &pc,
    ));
    env.finishInit(Some(&pnm));
    assert!(env.isProofProducing() && env.isSatProofProducing() && env.isTheoryProofProducing());

    options.borrow_mut().write_smt().proofMode = ProofMode::PP_ONLY;
    assert!(env.isProofProducing() && !env.isSatProofProducing() && !env.isTheoryProofProducing());
    assert_eq!(opts.smt().proofMode, ProofMode::FULL);
    drop(pnm);
    assert!(!env.isProofProducing());
}

#[test]
fn term_formula_removal_proves_rewrites_and_nested_skolem_lemmas() {
    let nm = NodeManager::new();
    let mut opts = Options::default();
    opts.write_smt().produceProofs = true;
    opts.write_smt().proofMode = ProofMode::FULL;
    opts.write_proof().proofCheck = ProofCheckMode::EAGER;
    let env = Env::new(&nm, Some(&opts));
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
    ));
    Rc::new(BuiltinProofRuleChecker::new(&nm, &rew, &env)).registerTo(&pc);
    Rc::new(BoolProofRuleChecker::new(&nm)).registerTo(&pc);
    Rc::new(UfProofRuleChecker::new(&nm)).registerTo(&pc);
    let pnm = Rc::new(ProofNodeManager::new(&nm, &env.getOptions(), &rew, &pc));
    env.finishInit(Some(&pnm));
    let rtf = RemoveTermFormulas::new(&env);

    let boolean = nm.booleanType();
    let p = NodeManager::mkDummySkolem("p", &boolean, None);
    let q = NodeManager::mkDummySkolem("q", &boolean, None);
    let f = NodeManager::mkDummySkolem("f", &nm.mkFunctionType(&boolean, &boolean), None);
    let sort = nm.mkSort();
    let a = NodeManager::mkDummySkolem("a", &sort, None);
    let b = NodeManager::mkDummySkolem("b", &sort, None);
    let boolean_term = nm.mkAnd(&[p, q]);
    let condition = nm.mkNode(Kind::APPLY_UF, (&f, &boolean_term));
    let ite = nm.mkNode(Kind::ITE, (&condition, &a, &b));
    let assertion = ite.eqNode(&a);

    let user = env.getUserContext();
    user.push();
    let mut lemmas = Vec::new();
    let rewrite = rtf.run(&assertion, &mut lemmas, Some(true));
    assert_eq!(lemmas.len(), 2);
    let ite_skolem = &lemmas[0].d_skolem;
    let bool_skolem = &lemmas[1].d_skolem;
    let expected = ite_skolem.eqNode(&a);
    assert_eq!(rewrite.getNode(), expected);
    assert_eq!(rewrite.getProven(), assertion.eqNode(&expected));
    assert!(rewrite.toProofNode().unwrap().isClosed());
    assert_eq!(SkolemManager::getOriginalForm(ite_skolem), ite);
    assert!(env.isBooleanTermSkolem(bool_skolem));
    assert_eq!(lemmas[1].getProven(), bool_skolem.eqNode(&boolean_term));
    let condition = nm.mkNode(Kind::APPLY_UF, (&f, bool_skolem));
    assert_eq!(
        lemmas[0].getProven(),
        nm.mkNode(Kind::ITE, (&condition, &expected, &ite_skolem.eqNode(&b)))
    );
    assert_eq!(
        lemmas[0].d_lemma.toProofNode().unwrap().getRule(),
        ProofRule::EQ_RESOLVE
    );
    for lemma in &lemmas {
        let proof = lemma.d_lemma.toProofNode().unwrap();
        assert_eq!(proof.getResult(), lemma.getProven());
        assert!(proof.isClosed());
    }

    let mut new_lemma = TrustNode::null();
    let current = rtf.runCurrent(&ite, false, &mut new_lemma);
    assert_eq!(current.getNode(), *ite_skolem);
    assert!(current.toProofNode().unwrap().isClosed());
    assert!(new_lemma.isNull());
    let mut repeated = Vec::new();
    assert_eq!(
        rtf.run(&assertion, &mut repeated, Some(true)).getNode(),
        expected
    );
    assert!(repeated.is_empty());
    user.pop();
    assert!(!env.isBooleanTermSkolem(bool_skolem));
    assert_eq!(
        rtf.run(&assertion, &mut repeated, Some(true)).getNode(),
        expected
    );
    assert_eq!(repeated.len(), 2);
}

#[test]
fn rewrite_method_ids_preserve_default_arguments_and_evaluate() {
    use MethodId::*;
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    let truth = nm.mkConst(&true);
    let formula = nm.mkNode(Kind::NOT, &[truth]);
    assert_eq!(env.rewriteViaMethod(&formula, RW_IDENTITY), formula);
    assert_eq!(
        env.rewriteViaMethod(&formula, RW_EVALUATE),
        nm.mkConst(&false)
    );
    let mut args = vec![formula];
    addMethodIds(&nm, &mut args, SB_DEFAULT, SBA_SEQUENTIAL, RW_REWRITE);
    assert_eq!(args.len(), 1);
    assert_eq!(
        getMethodIds(&args, 1),
        Some((SB_DEFAULT, SBA_SEQUENTIAL, RW_REWRITE))
    );
    addMethodIds(&nm, &mut args, SB_DEFAULT, SBA_SEQUENTIAL, RW_EVALUATE);
    assert_eq!(
        getMethodIds(&args, 1),
        Some((SB_DEFAULT, SBA_SEQUENTIAL, RW_EVALUATE))
    );
    args[3] = nm.mkConstInt(&Rational::from(14));
    assert_eq!(getMethodIds(&args, 1), None);
}
