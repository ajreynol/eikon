use std::rc::Rc;

use eikon::options::smt_options::ProofMode;
use eikon::proof::method_id::{MethodId, addMethodIds, getMethodIds};
use eikon::proof::proof_checker::ProofChecker;
use eikon::proof::proof_node_manager::ProofNodeManager;
use eikon::smt::env::Env;
use eikon::smt::env_obj::EnvObj;
use eikon::theory::{THEORY_ARRAYS, THEORY_BOOL, THEORY_UF};
use eikon::{Kind, LogicInfo, NodeManager, Options, Rational};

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
