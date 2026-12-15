#![forbid(unsafe_code)]

//! eikon only: a smoke test of the gate that lets `unsat` stand, eikon's
//! adapter to pathos's checker (src/proof/eo/eo_pathos_channel.rs). It
//! checks a small refutation through the adapter, refuses a proof that
//! assumes what is not in the input and an invalid proof, and writes the
//! CPC text of the accepted proof, which scripts/check-pathos gives to
//! pathos's CLI as well.

use std::rc::Rc;

use eikon::base::ostream::stringstream;
use eikon::options::proof_options::ProofCheckMode;
use eikon::proof::eo::eo_node_converter::{BaseEoNodeConverter, EoNodeConverter};
use eikon::proof::eo::eo_pathos_channel::checkRefutation;
use eikon::proof::eo::eo_printer::EoPrinter;
use eikon::proof::lazy_proof::LazyCDProof;
use eikon::proof::proof_checker::ProofChecker;
use eikon::proof::proof_generator::CDPOverwrite;
use eikon::proof::proof_node_manager::ProofNodeManager;
use eikon::proof::proof_rule_checker::ProofRuleChecker;
use eikon::prop::proof_post_processor::ProofPostprocess;
use eikon::smt::env::Env;
use eikon::smt::proof_manager::ProofScopeMode;
use eikon::theory::booleans::proof_checker::BoolProofRuleChecker;
use eikon::theory::builtin::proof_checker::BuiltinProofRuleChecker;
use eikon::{LogicInfo, Node, NodeManager, Options, ProofRule};

fn main() -> std::io::Result<()> {
    let nm = NodeManager::new();
    let mut opts = Options::default();
    opts.write_proof().proofCheck = ProofCheckMode::EAGER;
    let env = Env::new(&nm, Some(&opts));
    env.setLogicInfo(LogicInfo::fromLogicString("QF_UF"));
    let pc = Rc::new(ProofChecker::new(
        &env.getStatisticsRegistry(),
        ProofCheckMode::EAGER,
        None,
    ));
    Rc::new(BoolProofRuleChecker::new(&nm)).registerTo(&pc);
    Rc::new(BuiltinProofRuleChecker::new(&nm, &env.getRewriter(), &env)).registerTo(&pc);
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
    let scope = |pf, input: &[Node]| {
        let mut assumps = input.to_vec();
        pnm.mkScope(pf, &mut assumps, false, false, &Node::null())
            .expect("a scope")
    };

    // the refutation of its input
    let input = [not_not_p.clone(), not_p.clone()];
    let refutation = scope(&proof, &input);
    checkRefutation(&env, None, &refutation, &input).expect("pathos accepts the refutation");

    // the same proof, when one of its assumptions is no longer in the input
    let stale = [not_not_p.clone(), not_q.clone()];
    let error = checkRefutation(&env, None, &refutation, &stale).unwrap_err();
    assert!(error.contains("not in the input"), "{error}");

    // a proof that eikon does not check, of the input (the postprocessor
    // updated the proof of p in place, which now assumes (not (not p))),
    // which pathos rejects
    env.getOptions().borrow_mut().write_proof().proofCheck = ProofCheckMode::NONE;
    let wrong = pnm
        .mkNode(
            ProofRule::CONTRA,
            &[p_proof, pnm.mkAssume(&not_q)],
            &[],
            &falsity,
        )
        .unwrap();
    let wrong = scope(&wrong, &stale);
    let error = checkRefutation(&env, None, &wrong, &stale).unwrap_err();
    assert_eq!(error, "pathos answered incorrect");

    // the CPC text of the refutation, for pathos's CLI
    let atp: Rc<dyn BaseEoNodeConverter> = Rc::new(EoNodeConverter::new(&nm));
    let mut eop = EoPrinter::new(&env, &atp, None, None);
    let mut out = stringstream::new();
    eop.print(&mut out, &refutation, Some(ProofScopeMode::UNIFIED));
    let output = std::env::args_os().nth(1).expect("CPC output path");
    std::fs::write(output, out.str())?;
    println!(
        "pathos accepted the refutation through eikon's adapter, which refused a stale assumption and an invalid proof."
    );
    Ok(())
}
