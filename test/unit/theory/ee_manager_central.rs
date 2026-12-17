//! eikon tests for central equality engine initialization and propagation.

use std::rc::Rc;

use eikon::include::cvc5::cvc5::{Solver, TermManager};
use eikon::include::cvc5::cvc5_kind::Kind;
use eikon::options;
use eikon::smt::env::Env;
use eikon::smt::proof_manager::PfManager;
use eikon::smt::set_defaults::SetDefaults;
use eikon::smt::smt_solver::SmtSolver;
use eikon::smt::solver_engine_stats::SolverEngineStatistics;
use eikon::theory::theory_id::{
    THEORY_ARITH, THEORY_ARRAYS, THEORY_BUILTIN, THEORY_BV, THEORY_DATATYPES, THEORY_QUANTIFIERS,
    THEORY_SAT_SOLVER, THEORY_SETS, THEORY_STRINGS, THEORY_UF,
};
use eikon::{LogicInfo, NodeManager, Options};

#[test]
fn theories_share_the_master_and_proof_engine() {
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    let mut logic = LogicInfo::fromLogicString("ALL");
    let mut opts = Options::default();
    options::set(&mut opts, "ee-mode", "central");
    options::set(&mut opts, "sat-solver", "minisat");
    SetDefaults::new(&env, false).setDefaults(&mut logic, &mut opts);
    assert!(opts.arith().arithEqSolver);
    env.getOptions().borrow_mut().copyValues(&opts);
    env.setLogicInfo(logic);
    let pm = PfManager::new(&env);
    env.finishInit(Some(&pm));
    let stats = Rc::new(SolverEngineStatistics::new(
        &env.getStatisticsRegistry(),
        None,
    ));
    let smt = SmtSolver::new(&env, &stats);
    smt.finishInit();
    let te = smt.getTheoryEngine();
    let ee = |id| te.theoryOf_id(id).unwrap().getEqualityEngine().unwrap();
    let central = ee(THEORY_UF);
    let proof = central.getProofEqualityEngine().unwrap();
    for id in [
        THEORY_UF,
        THEORY_ARITH,
        THEORY_ARRAYS,
        THEORY_BV,
        THEORY_DATATYPES,
        THEORY_SETS,
        THEORY_STRINGS,
        THEORY_QUANTIFIERS,
    ] {
        assert!(Rc::ptr_eq(&central, &ee(id)), "{id}");
        let im = te.theoryOf_id(id).unwrap().getInferenceManager().unwrap();
        assert!(Rc::ptr_eq(&proof, &im.getProofEqEngine().unwrap()), "{id}");
    }
    for id in [
        THEORY_UF,
        THEORY_BV,
        THEORY_DATATYPES,
        THEORY_SETS,
        THEORY_STRINGS,
    ] {
        assert_eq!(te.theoryExpPropagation(id), THEORY_BUILTIN);
    }
    for id in [
        THEORY_ARITH,
        THEORY_ARRAYS,
        THEORY_QUANTIFIERS,
        THEORY_SAT_SOLVER,
    ] {
        assert_eq!(te.theoryExpPropagation(id), id);
    }
}

#[test]
fn arithmetic_equality_causes_a_uf_conflict_until_pop() {
    let tm = TermManager::new();
    let slv = Solver::new(&tm);
    slv.setOption("ee-mode", "central");
    slv.setOption("sat-solver", "minisat");
    slv.setOption("incremental", "true");
    slv.setLogic("QF_UFLIA");
    let int = tm.getIntegerSort();
    let x = tm.mkConst(&int, Some("x"));
    let y = tm.mkConst(&int, Some("y"));
    let f = tm.mkConst(
        &tm.mkFunctionSort(std::slice::from_ref(&int), &int),
        Some("f"),
    );
    let fx = tm.mkTerm(Kind::APPLY_UF, &[f.clone(), x.clone()]);
    let fy = tm.mkTerm(Kind::APPLY_UF, &[f, y.clone()]);
    slv.assertFormula(&tm.mkTerm(Kind::DISTINCT, &[fx, fy]));
    slv.assertFormula(&tm.mkTerm(Kind::LEQ, &[x.clone(), y.clone()]));
    assert!(slv.checkSat().isSat());
    slv.push(None);
    slv.assertFormula(&tm.mkTerm(Kind::LEQ, &[y, x]));
    assert!(slv.checkSat().isUnsat());
    slv.pop(None);
    assert!(slv.checkSat().isSat());
}
