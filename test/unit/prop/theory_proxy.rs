use std::cell::RefCell;
use std::rc::Rc;

use eikon::expr::skolem_manager::SkolemManager;
use eikon::options::decision_options::DecisionMode;
use eikon::prop::cnf_stream::CnfStream;
use eikon::prop::minisat::minisat::MinisatSatSolver;
use eikon::prop::registrar::Registrar;
use eikon::prop::sat_solver::SatSolver;
use eikon::prop::sat_solver_types::{SAT_VALUE_TRUE, undefSatLiteral};
use eikon::prop::skolem_def_manager::SkolemDefManager;
use eikon::prop::theory_proxy::TheoryProxy;
use eikon::smt::env::Env;
use eikon::util::hash::HashMap;
use eikon::{Kind, Node, NodeManager};

#[derive(Default)]
struct TheoryRecorder {
    registered: RefCell<Vec<Node>>,
}

impl Registrar for TheoryRecorder {
    fn notifySatLiteral(&self, n: &Node) {
        self.registered.borrow_mut().push(n.clone());
    }
}

#[test]
fn theory_proxy_keeps_inactive_definitions_out_of_search() {
    let nm = NodeManager::new();
    for mode in [DecisionMode::JUSTIFICATION, DecisionMode::INTERNAL] {
        let env = Env::new(&nm, None);
        env.getOptions().borrow_mut().write_decision().decisionMode = mode;
        let sat = Rc::new(MinisatSatSolver::newWithEnv(&env));
        let backend: Rc<dyn SatSolver> = sat.clone();
        let engine: Rc<dyn Registrar> = Rc::new(TheoryRecorder::default());
        let satContext = env.getContext();
        let userContext = env.getUserContext();
        let skdm = Rc::new(SkolemDefManager::new(&satContext, &userContext));
        let proxy = TheoryProxy::new(&env, &engine, &skdm);
        let registrar: Rc<dyn Registrar> = proxy.clone();
        let cnf = Rc::new(CnfStream::new(
            &env,
            &backend,
            &registrar,
            &userContext,
            None,
            None,
        ));
        proxy.finishInit(&backend, &cnf);
        let decision = proxy.getDecisionEngine();
        sat.setDecisionEngine(Some(decision));

        let [p, q, r, s] = ["p", "q", "r", "s"]
            .map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
        let definition = nm.mkNode(Kind::OR, (&r, &s));
        let k = SkolemManager::mkPurifySkolem(&definition);
        let input = nm.mkNode(Kind::OR, (&p, &q));
        let assertions = [definition.clone(), nm.mkConst(&true), input.clone()];
        let skolemMap = HashMap::from_iter([(0, k.clone())]);
        proxy.notifyInputFormulas(&assertions, &skolemMap);
        cnf.convertAndAssert(&input, false, false);
        cnf.ensureLiteral(&definition);

        let (mut definitions, mut skolems) = (Vec::new(), Vec::new());
        proxy.getSkolems(&k, &mut definitions, &mut skolems);
        assert_eq!(definitions, [definition.clone()]);
        assert_eq!(skolems, [k.clone()]);

        satContext.push();
        proxy.notifyAssertion(&definition, Some(&k), true);
        let mut stop = false;
        let next = decision.getNext(&mut stop);
        assert!(!stop);
        if mode == DecisionMode::JUSTIFICATION {
            assert_eq!(next, cnf.getLiteral(&r));
        } else {
            assert_eq!(next, undefSatLiteral);
        }
        satContext.pop();

        assert_eq!(sat.solve(), SAT_VALUE_TRUE);
        let expected = if mode == DecisionMode::JUSTIFICATION {
            cnf.getLiteral(&p)
        } else {
            !cnf.getLiteral(&p)
        };
        assert_eq!(sat.modelValue(expected), SAT_VALUE_TRUE);
    }
}

#[test]
fn theory_proxy_forwards_eager_registration_and_backtracking() {
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    let ctx = env.getContext();
    let recorder = Rc::new(TheoryRecorder::default());
    let engine: Rc<dyn Registrar> = recorder.clone();
    let skdm = Rc::new(SkolemDefManager::new(&ctx, &env.getUserContext()));
    let proxy = TheoryProxy::new(&env, &engine, &skdm);
    let p = NodeManager::mkDummySkolem("p", &nm.booleanType(), None);

    ctx.push();
    proxy.notifySatLiteral(&p);
    assert_eq!(recorder.registered.take(), [p.clone()]);
    ctx.pop();
    proxy.notifyBacktrack();
    assert_eq!(recorder.registered.take(), [p]);
    proxy.notifyBacktrack();
    assert!(recorder.registered.borrow().is_empty());
}
