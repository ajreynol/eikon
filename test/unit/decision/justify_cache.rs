use std::rc::Rc;

use eikon::decision::decision_engine::{DecisionEngine, DecisionEngineEmpty};
use eikon::decision::justify_cache::JustifyCache;
use eikon::prop::cnf_stream::CnfStream;
use eikon::prop::minisat::minisat::MinisatSatSolver;
use eikon::prop::registrar::{NullRegistrar, Registrar};
use eikon::prop::sat_solver::SatSolver;
use eikon::prop::sat_solver_types::{
    SAT_VALUE_FALSE, SAT_VALUE_TRUE, SAT_VALUE_UNKNOWN, SatClause, undefSatLiteral,
};
use eikon::smt::env::Env;
use eikon::util::resource_manager::Resource;
use eikon::{Kind, NodeManager};

#[test]
fn justification_cache_reads_atoms_and_backtracks_justified_values() {
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    env.getOptions()
        .borrow_mut()
        .write_base()
        .incrementalSolving = true;
    let sat = Rc::new(MinisatSatSolver::newWithEnv(&env));
    let backend: Rc<dyn SatSolver> = sat.clone();
    let registrar: Rc<dyn Registrar> = Rc::new(NullRegistrar);
    let cnf = Rc::new(CnfStream::new(
        &env,
        &backend,
        &registrar,
        &env.getUserContext(),
        None,
        None,
    ));
    let ctx = env.getContext();
    let cache = JustifyCache::new(&ctx, &backend, &cnf);
    let [p, q] = ["p", "q"].map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    let either = nm.mkNode(Kind::OR, (&p, &q));
    cnf.ensureLiteral(&either);
    let p_lit = cnf.getLiteral(&p);
    let either_lit = cnf.getLiteral(&either);
    sat.addClause(&SatClause(vec![either_lit]), false);

    assert_eq!(sat.value(either_lit), SAT_VALUE_TRUE);
    assert_eq!(cache.lookupValue(&either), SAT_VALUE_UNKNOWN);
    assert_eq!(cache.lookupValue(&p), SAT_VALUE_UNKNOWN);

    sat.push();
    sat.addClause(&SatClause(vec![p_lit]), false);
    assert_eq!(cache.lookupValue(&p.notNode()), SAT_VALUE_FALSE);
    assert!(cache.hasValue(&p));
    cache.setValue(&either, SAT_VALUE_TRUE);
    assert_eq!(cache.lookupValue(&either.notNode()), SAT_VALUE_FALSE);

    sat.pop();
    assert!(!cache.hasValue(&p));
    assert_eq!(cache.lookupValue(&p), SAT_VALUE_UNKNOWN);
    assert_eq!(cache.lookupValue(&either), SAT_VALUE_UNKNOWN);
}

#[test]
fn empty_decision_engine_charges_the_decision_step_and_defers() {
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    let engine = DecisionEngineEmpty::new(&env);
    let mut stop = false;
    assert_eq!(engine.getNext(&mut stop), undefSatLiteral);
    assert!(!stop);
    assert!(!engine.isDone());
    assert_eq!(
        env.getResourceManager().getResource(Resource::DecisionStep),
        1
    );
}
