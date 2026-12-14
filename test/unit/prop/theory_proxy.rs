use std::cell::{Cell, RefCell};
use std::rc::Rc;
use std::slice::from_ref;

use eikon::expr::skolem_manager::SkolemManager;
use eikon::options::decision_options::DecisionMode;
use eikon::options::prop_options::PreRegisterMode;
use eikon::proof::trust_node::TrustNode;
use eikon::prop::cnf_stream::{CnfStream, FormulaLitPolicy};
use eikon::prop::minisat::minisat::MinisatSatSolver;
use eikon::prop::registrar::Registrar;
use eikon::prop::sat_solver::SatSolver;
use eikon::prop::sat_solver_types::{
    SAT_VALUE_FALSE, SAT_VALUE_TRUE, SAT_VALUE_UNKNOWN, SatClause, SatLiteral, undefSatLiteral,
};
use eikon::prop::skolem_def_manager::SkolemDefManager;
use eikon::prop::theory_proxy::TheoryProxy;
use eikon::smt::env::Env;
use eikon::theory::theory::Effort::{self, EFFORT_FULL, EFFORT_STANDARD};
use eikon::theory::theory_engine::TheoryEngine;
use eikon::util::hash::HashMap;
use eikon::util::resource_manager::Resource;
use eikon::{Kind, Node, NodeManager, TNode};

#[derive(Debug, PartialEq, Eq)]
enum TheoryEvent {
    Register(Node),
    Input(Vec<Node>),
    Assert(Node),
    Check(Effort),
    Explain(Node),
    Restart,
}

type CheckHook = Box<dyn FnMut(&TheoryRecorder, Effort)>;

#[derive(Default)]
struct TheoryRecorder {
    events: RefCell<Vec<TheoryEvent>>,
    propagated: RefCell<Vec<TNode>>,
    request: RefCell<Option<Box<dyn FnMut() -> TNode>>>,
    checkHook: RefCell<Option<CheckHook>>,
    registerHook: RefCell<Option<Box<dyn FnMut(&Node)>>>,
    needCheck: Cell<bool>,
    explanations: RefCell<HashMap<Node, Node>>,
}

impl Registrar for TheoryRecorder {
    fn notifySatLiteral(&self, n: &Node) {
        self.events
            .borrow_mut()
            .push(TheoryEvent::Register(n.clone()));
        if let Some(register) = self.registerHook.borrow_mut().as_mut() {
            register(n);
        }
    }
}

impl TheoryEngine for TheoryRecorder {
    fn notifyPreprocessedAssertions(&self, assertions: &[Node]) {
        self.events
            .borrow_mut()
            .push(TheoryEvent::Input(assertions.to_vec()));
    }

    fn assertFact(&self, literal: &TNode) {
        self.events
            .borrow_mut()
            .push(TheoryEvent::Assert(Node::from(literal)));
    }

    fn check(&self, effort: Effort) {
        self.events.borrow_mut().push(TheoryEvent::Check(effort));
        if let Some(check) = self.checkHook.borrow_mut().as_mut() {
            check(self, effort);
        }
    }

    fn getPropagatedLiterals(&self, output: &mut Vec<TNode>) {
        output.extend(self.propagated.take());
    }

    fn getExplanation(&self, literal: &TNode) -> TrustNode {
        let node = Node::from(literal);
        self.events
            .borrow_mut()
            .push(TheoryEvent::Explain(node.clone()));
        TrustNode::mkTrustPropExp(&node, &self.explanations.borrow()[&node], None)
    }

    fn getNextDecisionRequest(&self) -> TNode {
        self.request
            .borrow_mut()
            .as_mut()
            .map(|request| request())
            .unwrap_or_default()
    }

    fn needCheck(&self) -> bool {
        self.needCheck.get()
    }

    fn notifyRestart(&self) {
        self.events.borrow_mut().push(TheoryEvent::Restart);
    }
}

struct Fixture {
    proxy: Rc<TheoryProxy>,
    cnf: Rc<CnfStream>,
    sat: Rc<MinisatSatSolver>,
    _skdm: Rc<SkolemDefManager>,
    recorder: Rc<TheoryRecorder>,
    env: Rc<Env>,
}

impl Fixture {
    fn new(nm: &NodeManager, mode: DecisionMode, preregister: PreRegisterMode) -> Self {
        let env = Env::new(nm, None);
        let options = env.getOptions();
        options.borrow_mut().write_decision().decisionMode = mode;
        options.borrow_mut().write_prop().preRegisterMode = preregister;
        let sat = Rc::new(MinisatSatSolver::newWithEnv(&env));
        let backend: Rc<dyn SatSolver> = sat.clone();
        let recorder = Rc::new(TheoryRecorder::default());
        let engine: Rc<dyn TheoryEngine> = recorder.clone();
        let skdm = Rc::new(SkolemDefManager::new(
            &env.getContext(),
            &env.getUserContext(),
        ));
        let proxy = TheoryProxy::new(&env, &engine, &skdm);
        let registrar: Rc<dyn Registrar> = proxy.clone();
        let cnf = Rc::new(CnfStream::new(
            &env,
            &backend,
            &registrar,
            &env.getUserContext(),
            Some(FormulaLitPolicy::TRACK),
            None,
        ));
        proxy.finishInit(&backend, &cnf);
        sat.setTheoryProxy(&proxy);
        Self {
            proxy,
            cnf,
            sat,
            _skdm: skdm,
            recorder,
            env,
        }
    }

    fn next(&self) -> (SatLiteral, bool, bool) {
        let mut phase = true;
        let mut stop = true;
        let lit = self.proxy.getNextDecisionRequest(&mut phase, &mut stop);
        (lit, phase, stop)
    }

    fn propagateFrom(&self, a: &Node, b: &Node) -> (SatLiteral, SatLiteral) {
        for n in [a, b] {
            if n.isVar() {
                self.env.registerBooleanTermSkolem(n);
            }
            self.cnf.ensureLiteral(n);
        }
        let aLit = self.cnf.getLiteral(a);
        let bLit = self.cnf.getLiteral(b);
        self.recorder
            .explanations
            .borrow_mut()
            .insert(b.clone(), a.clone());
        let b = TNode::from(b);
        let sat = self.sat.clone();
        self.recorder
            .checkHook
            .replace(Some(Box::new(move |recorder, _| {
                if sat.value(aLit) == SAT_VALUE_TRUE && sat.value(bLit) != SAT_VALUE_TRUE {
                    recorder.propagated.borrow_mut().push(b.clone());
                }
            })));
        (aLit, bLit)
    }
}

#[test]
fn theory_proxy_keeps_inactive_definitions_out_of_search() {
    let nm = NodeManager::new();
    for mode in [DecisionMode::JUSTIFICATION, DecisionMode::INTERNAL] {
        let fixture = Fixture::new(&nm, mode, PreRegisterMode::EAGER);
        let [p, q, r, s] = ["p", "q", "r", "s"]
            .map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
        let definition = nm.mkNode(Kind::OR, (&r, &s));
        let k = SkolemManager::mkPurifySkolem(&definition);
        let input = nm.mkNode(Kind::OR, (&p, &q));
        let assertions = [definition.clone(), nm.mkConst(&true), input.clone()];
        let skolemMap = HashMap::from_iter([(0, k.clone())]);
        fixture.proxy.notifyInputFormulas(&assertions, &skolemMap);
        assert_eq!(
            fixture.recorder.events.take(),
            [TheoryEvent::Input(assertions.to_vec())]
        );
        fixture.cnf.convertAndAssert(&input, false, false);
        fixture.cnf.ensureLiteral(&definition);

        let (mut definitions, mut skolems) = (Vec::new(), Vec::new());
        fixture.proxy.getSkolems(&k, &mut definitions, &mut skolems);
        assert_eq!(definitions, from_ref(&definition));
        assert_eq!(skolems, from_ref(&k));

        let satContext = fixture.env.getContext();
        satContext.push();
        fixture.proxy.notifyAssertion(&definition, Some(&k), true);
        let expected = if mode == DecisionMode::JUSTIFICATION {
            fixture.cnf.getLiteral(&r)
        } else {
            undefSatLiteral
        };
        assert_eq!(fixture.next(), (expected, false, false));
        satContext.pop();

        assert_eq!(fixture.sat.solve(), SAT_VALUE_TRUE);
        let p = fixture.cnf.getLiteral(&p);
        let expected = if mode == DecisionMode::JUSTIFICATION {
            p
        } else {
            !p
        };
        assert_eq!(fixture.sat.modelValue(expected), SAT_VALUE_TRUE);
    }
}

#[test]
fn theory_proxy_forwards_eager_registration_and_backtracking() {
    let nm = NodeManager::new();
    let fixture = Fixture::new(&nm, DecisionMode::INTERNAL, PreRegisterMode::EAGER);
    let ctx = fixture.env.getContext();
    let p = NodeManager::mkDummySkolem("p", &nm.booleanType(), None);

    ctx.push();
    fixture.proxy.notifySatLiteral(&p);
    assert_eq!(
        fixture.recorder.events.take(),
        [TheoryEvent::Register(p.clone())]
    );
    ctx.pop();
    fixture.proxy.notifyBacktrack();
    assert_eq!(fixture.recorder.events.take(), [TheoryEvent::Register(p)]);
    fixture.proxy.notifyBacktrack();
    assert!(fixture.recorder.events.borrow().is_empty());
}

#[test]
fn theory_proxy_restores_pending_facts_and_rechecks_after_activating_a_definition() {
    let nm = NodeManager::new();
    let fixture = Fixture::new(&nm, DecisionMode::JUSTIFICATION, PreRegisterMode::LAZY);
    let ctx = fixture.env.getContext();
    let [p, q, r] =
        ["p", "q", "r"].map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    let definition = nm.mkNode(Kind::OR, (&p, &q));
    let k = SkolemManager::mkPurifySkolem(&definition);
    fixture
        .proxy
        .notifyInputFormulas(from_ref(&definition), &HashMap::from_iter([(0, k.clone())]));
    fixture.recorder.events.take();
    for n in [&definition, &k, &r] {
        fixture.cnf.ensureLiteral(n);
    }
    let rLit = fixture.cnf.getLiteral(&r);
    let kLit = fixture.cnf.getLiteral(&k);

    fixture.proxy.enqueueTheoryLiteral(&rLit);
    ctx.push();
    fixture.proxy.enqueueTheoryLiteral(&!kLit);
    fixture.proxy.theoryCheck(EFFORT_FULL);
    assert_eq!(
        fixture.recorder.events.take(),
        [
            TheoryEvent::Register(r.clone()),
            TheoryEvent::Assert(r.clone()),
            TheoryEvent::Register(k.clone()),
            TheoryEvent::Assert(k.notNode()),
            TheoryEvent::Check(EFFORT_STANDARD),
        ]
    );
    assert!(fixture.proxy.theoryNeedCheck());
    assert_eq!(fixture.next(), (fixture.cnf.getLiteral(&p), false, false));
    ctx.pop();

    fixture.proxy.theoryCheck(EFFORT_STANDARD);
    assert_eq!(
        fixture.recorder.events.take(),
        [
            TheoryEvent::Register(r.clone()),
            TheoryEvent::Assert(r),
            TheoryEvent::Check(EFFORT_STANDARD),
        ]
    );
    assert!(!fixture.proxy.theoryNeedCheck());
    assert_eq!(fixture.next(), (undefSatLiteral, false, true));
    ctx.push();
    fixture.proxy.enqueueTheoryLiteral(&kLit);
    fixture.proxy.theoryCheck(EFFORT_FULL);
    assert!(fixture.proxy.theoryNeedCheck());
    fixture.recorder.events.take();
    fixture.proxy.theoryCheck(EFFORT_FULL);
    assert_eq!(
        fixture.recorder.events.take(),
        [TheoryEvent::Check(EFFORT_FULL)]
    );
    assert!(!fixture.proxy.theoryNeedCheck());
    fixture.recorder.needCheck.set(true);
    assert!(fixture.proxy.theoryNeedCheck());
    ctx.pop();
}

#[test]
fn theory_proxy_preserves_the_sign_of_theory_decisions_and_propagations() {
    let nm = NodeManager::new();
    let fixture = Fixture::new(&nm, DecisionMode::JUSTIFICATION, PreRegisterMode::EAGER);
    let [p, q] = ["p", "q"].map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    let input = nm.mkNode(Kind::OR, (&p, &q));
    fixture
        .proxy
        .notifyInputFormulas(from_ref(&input), &HashMap::default());
    fixture.cnf.ensureLiteral(&input);
    let pLit = fixture.cnf.getLiteral(&p);
    let qLit = fixture.cnf.getLiteral(&q);

    let not_q = q.notNode();
    fixture
        .recorder
        .request
        .replace(Some(Box::new(move || TNode::from(&not_q))));
    assert_eq!(fixture.next(), (!qLit, true, false));
    fixture.recorder.request.take();
    assert_eq!(fixture.next(), (pLit, false, false));

    fixture
        .recorder
        .propagated
        .replace(vec![TNode::from(&p), TNode::from(&q.notNode())]);
    let mut propagated = vec![qLit];
    fixture.proxy.theoryPropagate(&mut propagated);
    assert_eq!(propagated, [qLit, pLit, !qLit]);
    fixture.proxy.theoryPropagate(&mut propagated);
    assert_eq!(propagated, [qLit, pLit, !qLit]);
}

#[test]
fn theory_proxy_negates_each_explanation_premise_and_preserves_the_trust_node() {
    let nm = NodeManager::new();
    let fixture = Fixture::new(&nm, DecisionMode::INTERNAL, PreRegisterMode::EAGER);
    let [a, b, c] =
        ["a", "b", "c"].map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    let not_b = b.notNode();
    let propagated = c.notNode();
    for node in [&a, &b, &c] {
        fixture.cnf.ensureLiteral(node);
    }
    let [aLit, bLit, cLit] = [&a, &b, &c].map(|n| fixture.cnf.getLiteral(n));
    let conjunction = nm.mkNode(Kind::AND, (&a, &not_b));
    for (premise, expected) in [
        (not_b, vec![!cLit, bLit]),
        (conjunction, vec![!cLit, !aLit, bLit]),
    ] {
        fixture
            .recorder
            .explanations
            .borrow_mut()
            .insert(propagated.clone(), premise.clone());
        let mut clause = SatClause::default();
        let trust = fixture.proxy.explainPropagation(!cLit, &mut clause);
        assert_eq!(*clause, expected);
        assert_eq!(
            trust.getProven(),
            nm.mkNode(Kind::IMPLIES, (&premise, &propagated))
        );
    }
}

#[test]
fn mini_sat_retries_assigned_requests_and_honors_the_theory_phase_of_a_new_literal() {
    let nm = NodeManager::new();
    let fixture = Fixture::new(&nm, DecisionMode::INTERNAL, PreRegisterMode::EAGER);
    let [p, q] = ["p", "q"].map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    fixture.cnf.ensureLiteral(&p);
    fixture.env.registerBooleanTermSkolem(&q);
    let pLit = fixture.cnf.getLiteral(&p);
    let sat = fixture.sat.clone();
    let cnf = fixture.cnf.clone();
    let pending = [p, q.clone()];
    let mut index = 0;
    fixture.recorder.request.replace(Some(Box::new(move || {
        let Some(n) = pending.get(index) else {
            return TNode::null();
        };
        index += 1;
        if index == 2 {
            cnf.ensureLiteral(n);
            sat.preferPhase(!cnf.getLiteral(n));
        }
        TNode::from(n)
    })));

    assert_eq!(fixture.sat.solveWithAssumptions(&[pLit]), SAT_VALUE_TRUE);
    let qLit = fixture.cnf.getLiteral(&q);
    assert_eq!(fixture.sat.modelValue(qLit), SAT_VALUE_TRUE);
    // As in cvc5, the trail stays where the search ended until it is reset.
    assert_eq!(fixture.env.getContext().getLevel(), 2);
    assert_eq!(fixture.sat.value(qLit), SAT_VALUE_TRUE);
    let registrations = |fixture: &Fixture| {
        fixture
            .recorder
            .events
            .borrow()
            .iter()
            .filter(|event| **event == TheoryEvent::Register(q.clone()))
            .count()
    };
    assert_eq!(registrations(&fixture), 1);
    fixture.sat.resetTrail();
    assert_eq!(registrations(&fixture), 2);
    assert_eq!(fixture.sat.value(qLit), SAT_VALUE_UNKNOWN);
    assert_eq!(fixture.env.getContext().getLevel(), 0);
}

#[test]
fn mini_sat_backtracks_a_lemma_to_its_propagation_level() {
    let nm = NodeManager::new();
    let fixture = Fixture::new(&nm, DecisionMode::INTERNAL, PreRegisterMode::EAGER);
    let [p, q] = ["p", "q"].map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    for n in [&p, &q] {
        fixture.cnf.ensureLiteral(n);
    }
    let [p, q] = [&p, &q].map(|n| fixture.cnf.getLiteral(n));
    let sat = fixture.sat.clone();
    let context = fixture.env.getContext();
    let mut lemma = Some(SatClause(vec![!p, !q]));
    fixture.recorder.request.replace(Some(Box::new(move || {
        if let Some(lemma) = lemma.take() {
            assert_eq!(context.getLevel(), 2);
            assert_eq!(sat.value(p), SAT_VALUE_TRUE);
            assert_eq!(sat.value(q), SAT_VALUE_TRUE);
            sat.addClause(&lemma, false);
        }
        TNode::null()
    })));

    assert_eq!(fixture.sat.solveWithAssumptions(&[p, q]), SAT_VALUE_FALSE);
    assert!(fixture.sat.ok());
    let assumptions = fixture.sat.getUnsatAssumptions();
    assert_eq!(assumptions.len(), 2);
    assert!(assumptions.contains(&p) && assumptions.contains(&q));
    fixture.sat.resetTrail();
    assert_eq!(fixture.sat.solveWithAssumptions(&[p]), SAT_VALUE_TRUE);
    assert_eq!(fixture.sat.modelValue(q), SAT_VALUE_FALSE);
    fixture.sat.resetTrail();
    assert_eq!(fixture.env.getContext().getLevel(), 0);
}

#[test]
fn mini_sat_processes_pending_units_before_stopping_and_recovers_on_user_pop() {
    let nm = NodeManager::new();
    let fixture = Fixture::new(&nm, DecisionMode::JUSTIFICATION, PreRegisterMode::EAGER);
    let p = NodeManager::mkDummySkolem("p", &nm.booleanType(), None);
    fixture.cnf.ensureLiteral(&p);
    let p = fixture.cnf.getLiteral(&p);
    let user = fixture.env.getUserContext();
    user.push();
    fixture.sat.push();

    let sat = fixture.sat.clone();
    let mut units = Some([p, !p]);
    fixture.recorder.request.replace(Some(Box::new(move || {
        if let Some(units) = units.take() {
            for p in units {
                sat.addClause(&SatClause(vec![p]), false);
            }
        }
        TNode::null()
    })));
    let mut budget = 1;
    assert_eq!(fixture.sat.solveWithBudget(&mut budget), SAT_VALUE_UNKNOWN);
    assert_eq!(budget, 1);
    assert!(!fixture.sat.ok());
    fixture.sat.resetTrail();
    assert_eq!(fixture.sat.solve(), SAT_VALUE_FALSE);

    fixture.sat.resetTrail();
    fixture.sat.pop();
    user.pop();
    assert!(fixture.sat.ok());
    assert_eq!(fixture.sat.solveWithAssumptions(&[!p]), SAT_VALUE_TRUE);
    assert_eq!(fixture.sat.modelValue(p), SAT_VALUE_FALSE);
}

#[test]
fn mini_sat_checks_theory_facts_and_explains_propagations_only_when_needed() {
    let nm = NodeManager::new();
    let fixture = Fixture::new(&nm, DecisionMode::INTERNAL, PreRegisterMode::LAZY);
    let u = nm.mkSort();
    let [x, y] = ["x", "y"].map(|name| NodeManager::mkDummySkolem(name, &u, None));
    let f = NodeManager::mkDummySkolem("f", &nm.mkFunctionType(&u, &u), None);
    let a = x.eqNode(&y);
    let b = nm
        .mkNode(Kind::APPLY_UF, (&f, &x))
        .eqNode(&nm.mkNode(Kind::APPLY_UF, (&f, &y)));
    let (aLit, bLit) = fixture.propagateFrom(&a, &b);

    assert_eq!(fixture.sat.solveWithAssumptions(&[aLit]), SAT_VALUE_TRUE);
    assert_eq!(fixture.sat.modelValue(bLit), SAT_VALUE_TRUE);
    let events = fixture.recorder.events.take();
    assert!(events.windows(2).any(|ev| ev
        == [
            TheoryEvent::Register(a.clone()),
            TheoryEvent::Assert(a.clone())
        ]));
    assert!(events.contains(&TheoryEvent::Assert(b.clone())));
    assert!(events.contains(&TheoryEvent::Check(EFFORT_FULL)));
    assert!(
        !events
            .iter()
            .any(|event| matches!(event, TheoryEvent::Explain(_)))
    );

    fixture.sat.resetTrail();
    assert_eq!(
        fixture.sat.solveWithAssumptions(&[aLit, !bLit]),
        SAT_VALUE_FALSE
    );
    assert!(fixture.sat.ok());
    assert_eq!(fixture.sat.getUnsatAssumptions(), [!bLit, aLit]);
    assert!(
        fixture
            .recorder
            .events
            .take()
            .contains(&TheoryEvent::Explain(b))
    );
    fixture.sat.resetTrail();
    assert_eq!(fixture.env.getContext().getLevel(), 0);
}

#[test]
fn mini_sat_treats_a_propagation_opposite_to_an_assignment_as_a_conflict() {
    let nm = NodeManager::new();
    let fixture = Fixture::new(&nm, DecisionMode::INTERNAL, PreRegisterMode::EAGER);
    let [a, b] = ["a", "b"].map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    let (aLit, bLit) = fixture.propagateFrom(&a, &b);

    assert_eq!(
        fixture.sat.solveWithAssumptions(&[!bLit, aLit]),
        SAT_VALUE_FALSE
    );
    assert_eq!(fixture.sat.getUnsatAssumptions(), [aLit, !bLit]);
    assert!(
        fixture
            .recorder
            .events
            .take()
            .contains(&TheoryEvent::Explain(b))
    );
    fixture.sat.resetTrail();
    assert_eq!(fixture.sat.solveWithAssumptions(&[aLit]), SAT_VALUE_TRUE);
    assert_eq!(fixture.sat.modelValue(bLit), SAT_VALUE_TRUE);
}

#[test]
fn mini_sat_resolves_a_lazy_theory_reason_during_conflict_learning() {
    let nm = NodeManager::new();
    let fixture = Fixture::new(&nm, DecisionMode::INTERNAL, PreRegisterMode::EAGER);
    let [a, b, c] =
        ["a", "b", "c"].map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    let (aLit, bLit) = fixture.propagateFrom(&a, &b);
    fixture.cnf.ensureLiteral(&c);
    let cLit = fixture.cnf.getLiteral(&c);
    fixture.sat.preferPhase(aLit);
    fixture
        .sat
        .addClause(&SatClause(vec![!aLit, !bLit, cLit]), false);
    fixture.sat.addClause(&SatClause(vec![!bLit, !cLit]), false);

    assert_eq!(fixture.sat.solve(), SAT_VALUE_TRUE);
    assert_eq!(fixture.sat.value(aLit), SAT_VALUE_FALSE);
    assert!(
        fixture
            .recorder
            .events
            .take()
            .contains(&TheoryEvent::Explain(b))
    );
}

#[test]
fn mini_sat_explains_a_theory_propagation_that_is_the_unique_implication_point() {
    // cvc5 resolves the reason of the first unique implication point before
    // it stops resolving, so the theory explains `b` while the first
    // conflict is analyzed. The explanation `(or b (not a))` then refutes `a`
    // at level 0, and `a` is not decided again.
    let nm = NodeManager::new();
    let fixture = Fixture::new(&nm, DecisionMode::INTERNAL, PreRegisterMode::EAGER);
    let [a, b, c] =
        ["a", "b", "c"].map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    let (aLit, bLit) = fixture.propagateFrom(&a, &b);
    fixture.cnf.ensureLiteral(&c);
    let cLit = fixture.cnf.getLiteral(&c);
    fixture.sat.preferPhase(aLit);
    fixture.sat.addClause(&SatClause(vec![!bLit, cLit]), false);
    fixture.sat.addClause(&SatClause(vec![!bLit, !cLit]), false);

    assert_eq!(fixture.sat.solve(), SAT_VALUE_TRUE);
    assert_eq!(fixture.sat.value(aLit), SAT_VALUE_FALSE);
    assert_eq!(fixture.sat.value(bLit), SAT_VALUE_FALSE);
    let events = fixture.recorder.events.take();
    let decided = events
        .iter()
        .position(|event| *event == TheoryEvent::Assert(a.clone()));
    assert_eq!(
        events[decided.unwrap() + 1..decided.unwrap() + 5],
        [
            TheoryEvent::Check(EFFORT_STANDARD),
            TheoryEvent::Explain(b.clone()),
            TheoryEvent::Assert(b.notNode()),
            TheoryEvent::Assert(a.notNode()),
        ]
    );
    assert_eq!(
        events
            .iter()
            .filter(|event| **event == TheoryEvent::Assert(a.clone()))
            .count(),
        1
    );
}

#[test]
fn mini_sat_rechecks_after_a_full_theory_check_adds_a_literal_and_lemma() {
    let nm = NodeManager::new();
    let fixture = Fixture::new(&nm, DecisionMode::JUSTIFICATION, PreRegisterMode::EAGER);
    let p = NodeManager::mkDummySkolem("p", &nm.booleanType(), None);
    fixture.env.registerBooleanTermSkolem(&p);
    let mut pending = Some(p.clone());
    let mut full_checks = 0;
    let sat = fixture.sat.clone();
    let cnf = fixture.cnf.clone();
    fixture
        .recorder
        .checkHook
        .replace(Some(Box::new(move |recorder, effort| {
            if effort == EFFORT_FULL {
                full_checks += 1;
                recorder.needCheck.set(full_checks == 2);
                if let Some(node) = pending.take() {
                    cnf.ensureLiteral(&node);
                    sat.addClause(&SatClause(vec![cnf.getLiteral(&node)]), false);
                }
            }
        })));

    assert_eq!(fixture.sat.solve(), SAT_VALUE_TRUE);
    assert_eq!(
        fixture.sat.modelValue(fixture.cnf.getLiteral(&p)),
        SAT_VALUE_TRUE
    );
    let events = fixture.recorder.events.take();
    assert_eq!(
        events
            .iter()
            .filter(|ev| **ev == TheoryEvent::Check(EFFORT_FULL))
            .count(),
        3
    );
    assert!(events.contains(&TheoryEvent::Assert(p)));
}

#[test]
fn mini_sat_adds_the_lemmas_of_a_reregistration_in_the_same_update() {
    let nm = NodeManager::new();
    let fixture = Fixture::new(&nm, DecisionMode::INTERNAL, PreRegisterMode::EAGER);
    let [p, q, r, s, t] = ["p", "q", "r", "s", "t"]
        .map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    for n in [&p, &q, &s, &t] {
        fixture.cnf.ensureLiteral(n);
    }
    let [pLit, qLit, sLit, tLit] = [&p, &q, &s, &t].map(|n| fixture.cnf.getLiteral(n));
    fixture.env.registerBooleanTermSkolem(&r);
    // At decision level 2, r gets a literal and (s or not p) is added. The
    // lemma backtracks to level 1, which reregisters r and adds the unit t.
    let sat = fixture.sat.clone();
    let cnf = fixture.cnf.clone();
    let mut pending = Some(r.clone());
    fixture.recorder.request.replace(Some(Box::new(move || {
        if let Some(r) = pending.take() {
            cnf.ensureLiteral(&r);
            sat.addClause(&SatClause(vec![sLit, !pLit]), false);
        }
        TNode::null()
    })));
    let sat = fixture.sat.clone();
    let mut registrations = 0;
    fixture
        .recorder
        .registerHook
        .replace(Some(Box::new(move |n| {
            if *n == r {
                registrations += 1;
                if registrations == 2 {
                    sat.addClause(&SatClause(vec![tLit]), false);
                }
            }
        })));
    let resources = fixture.env.getResourceManager();

    assert_eq!(
        fixture.sat.solveWithAssumptions(&[pLit, qLit]),
        SAT_VALUE_TRUE
    );
    // cvc5 backtracks to level 0 for t before it attaches either lemma, in
    // one call of updateLemmas.
    assert_eq!(resources.getResource(Resource::LemmaStep), 1);
    assert_eq!(fixture.sat.modelValue(sLit), SAT_VALUE_TRUE);
    assert!(fixture.sat.isFixed(tLit.getSatVariable()));
}

#[test]
fn mini_sat_notifies_the_theories_of_a_restart() {
    let nm = NodeManager::new();
    let fixture = Fixture::new(&nm, DecisionMode::INTERNAL, PreRegisterMode::EAGER);
    let [a, b] = ["a", "b"].map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    for n in [&a, &b] {
        fixture.cnf.ensureLiteral(n);
    }
    let [a, b] = [&a, &b].map(|n| fixture.cnf.getLiteral(n));
    for clause in [[!a, b], [!a, !b]] {
        fixture.sat.addClause(&SatClause(clause.to_vec()), false);
    }
    fixture.sat.preferPhase(a);
    fixture.recorder.events.take();
    let resources = fixture.env.getResourceManager();

    let mut budget = 1;
    assert_eq!(fixture.sat.solveWithBudget(&mut budget), SAT_VALUE_UNKNOWN);
    assert_eq!(budget, 1);
    assert!(
        fixture
            .recorder
            .events
            .take()
            .contains(&TheoryEvent::Restart)
    );
    assert_eq!(resources.getResource(Resource::RestartStep), 1);
    fixture.sat.resetTrail();
    assert_eq!(fixture.sat.solve(), SAT_VALUE_TRUE);
    assert_eq!(fixture.sat.modelValue(a), SAT_VALUE_FALSE);
}
