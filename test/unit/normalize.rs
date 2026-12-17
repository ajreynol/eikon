//! eikon regression for normalization in independent solver instances.

use std::rc::Rc;

use eikon::options;
use eikon::preprocessing::assertion_pipeline::AssertionPipeline;
use eikon::smt::env::Env;
use eikon::smt::proof_manager::PfManager;
use eikon::smt::set_defaults::SetDefaults;
use eikon::smt::smt_solver::SmtSolver;
use eikon::smt::solver_engine_stats::SolverEngineStatistics;
use eikon::{Kind, LogicInfo, NodeManager, Options};

#[test]
fn names_restart_and_preserve_sharing() {
    for _ in 0..2 {
        let nm = NodeManager::new();
        let mut opts = Options::default();
        options::set(&mut opts, "sat-solver", "minisat");
        options::set(&mut opts, "output", "normalize");
        let env = Env::new(&nm, Some(&opts));
        let mut logic = LogicInfo::fromLogicString("QF_UF");
        SetDefaults::new(&env, false).setDefaults(&mut logic, &mut opts);
        assert!(opts.base().preprocessOnly);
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
        let mut ap = AssertionPipeline::new(&env);
        let u = nm.mkSort_name("U", None);
        let p = NodeManager::mkDummySkolem("P", &nm.mkFunctionType(&u, &nm.booleanType()), None);
        let x = NodeManager::mkDummySkolem("x", &u, None);
        let px = nm.mkNode(Kind::APPLY_UF, (&p, &x));
        for a in [px.clone(), px.notNode(), x.eqNode(&x), nm.mkConst(&true)] {
            ap.push_back(&a, true, None, None, false);
        }
        smt.preprocess(&mut ap);
        assert_eq!(ap.size(), 2);
        assert_eq!(ap[0], ap[1].notNode());
        assert_eq!(ap[1].getOperator().getName(), "v00000000");
        assert_eq!(ap[1][0].getName(), "v00000001");
        assert_eq!(ap[1][0].getType(None).toString(), "S00000000");
        assert_eq!(
            ap[1].getOperator().getType(None).getArgTypes()[0],
            ap[1][0].getType(None)
        );
    }
}
