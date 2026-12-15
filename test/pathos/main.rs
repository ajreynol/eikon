#![forbid(unsafe_code)]

mod adapter;

use std::rc::Rc;

use adapter::{RefutationError, check_refutation};
use eikon::options::proof_options::ProofCheckMode;
use eikon::proof::lazy_proof::LazyCDProof;
use eikon::proof::proof_checker::ProofChecker;
use eikon::proof::proof_generator::CDPOverwrite;
use eikon::proof::proof_node_manager::ProofNodeManager;
use eikon::proof::proof_rule_checker::ProofRuleChecker;
use eikon::prop::proof_post_processor::ProofPostprocess;
use eikon::smt::assertions::Assertions;
use eikon::smt::env::Env;
use eikon::theory::booleans::proof_checker::BoolProofRuleChecker;
use eikon::{LogicInfo, NodeManager, Options, ProofRule};
use pathos_compiled_checker::Verdict;

fn main() -> std::io::Result<()> {
    let nm = NodeManager::new();
    let mut opts = Options::default();
    opts.write_proof().proofCheck = ProofCheckMode::EAGER;
    let env = Env::new(&nm, Some(&opts));
    env.setLogicInfo(LogicInfo::fromLogicString("QF_UF"));
    let pc = Rc::new(ProofChecker::new(
        &env.getStatisticsRegistry(),
        ProofCheckMode::EAGER, None));
    Rc::new(BoolProofRuleChecker::new(&nm)).registerTo(&pc);
    let pnm = Rc::new(ProofNodeManager::new(
        &nm,
        &env.getOptions(),
        &env.getRewriter(),
        &pc,
    ));
    env.finishInit_pnm(Some(&pnm));

    let p = NodeManager::mkDummySkolem("p", &nm.booleanType(), None);
    let q = NodeManager::mkDummySkolem("q", &nm.booleanType(), None);
    let not_p = p.notNode();
    let not_q = q.notNode();
    let not_not_p = not_p.notNode();
    let falsity = nm.mkConst(&false);
    let user = env.getUserContext();
    let cnf = Rc::new(LazyCDProof::new(
        &pnm,
        None,
        Some(&user),
        "cnf",
        false,
        true,
    ));
    assert!(cnf.addStep(
        &p,
        ProofRule::NOT_NOT_ELIM,
        std::slice::from_ref(&not_not_p),
        &[],
        false,
        CDPOverwrite::ASSUME_ONLY,
    ));
    let p_proof = pnm.mkAssume(&p);
    let proof = pnm
        .mkNode(
            ProofRule::CONTRA,
            &[p_proof.clone(), pnm.mkAssume(&not_p)],
            &[],
            &falsity,
        )
        .unwrap();
    ProofPostprocess::new(&env, &cnf).process(&proof);

    let mut assertions = Assertions::new(&env);
    assertions.assertFormula(&not_not_p);
    user.push();
    assertions.assertFormula(&not_p);
    let cpc =
        check_refutation(&assertions, &proof).expect("Pathos accepts the active-input refutation");
    user.pop();
    assertions.assertFormula(&not_q);
    assert_eq!(
        check_refutation(&assertions, &proof),
        Err(RefutationError::MissingAssumption(not_p))
    );

    // An unchecked proof using only active assumptions must still pass Pathos.
    env.getOptions().borrow_mut().write_proof().proofCheck = ProofCheckMode::NONE;
    let wrong = pnm
        .mkNode(
            ProofRule::CONTRA,
            &[p_proof, pnm.mkAssume(&not_q)],
            &[],
            &falsity,
        )
        .unwrap();
    assert_eq!(
        check_refutation(&assertions, &wrong),
        Err(RefutationError::Rejected(Verdict::Incorrect))
    );

    let output = std::env::args_os().nth(1).expect("CPC output path");
    std::fs::write(output, cpc)?;
    println!(
        "Pathos accepted the structured refutation and rejected an invalid proof and a stale assumption."
    );
    Ok(())
}
