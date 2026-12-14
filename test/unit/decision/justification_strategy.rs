use std::rc::Rc;

use eikon::decision::decision_engine::DecisionEngine;
use eikon::decision::justification_strategy::JustificationStrategy;
use eikon::options::decision_options::DecisionMode;
use eikon::prop::cnf_stream::CnfStream;
use eikon::prop::minisat::minisat::MinisatSatSolver;
use eikon::prop::registrar::{NullRegistrar, Registrar};
use eikon::prop::sat_solver::{CDCLTSatSolver, SatSolver};
use eikon::prop::sat_solver_types::{
    SAT_VALUE_FALSE, SAT_VALUE_TRUE, SAT_VALUE_UNKNOWN, SatClause, SatLiteral, undefSatLiteral,
};
use eikon::smt::env::Env;
use eikon::{Kind, Node, NodeManager, TNode};

struct Fixture {
    strategy: Rc<JustificationStrategy>,
    cnf: Rc<CnfStream>,
    sat: Rc<MinisatSatSolver>,
    env: Rc<Env>,
    _registrar: Rc<dyn Registrar>,
}

impl Fixture {
    fn new(nm: &NodeManager, mode: DecisionMode) -> Self {
        let env = Env::new(nm, None);
        env.getOptions().borrow_mut().write_decision().decisionMode = mode;
        let sat = Rc::new(MinisatSatSolver::new(&env));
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
        let strategy = Rc::new(JustificationStrategy::new(&env, &backend, &cnf));
        Self {
            strategy,
            cnf,
            sat,
            env,
            _registrar: registrar,
        }
    }

    fn add(&self, n: &Node, local: bool) {
        self.cnf.ensureLiteral(n);
        let nodes = [TNode::from(n)];
        if local {
            self.strategy.addLocalAssertions(&nodes);
        } else {
            self.strategy.addAssertions(&nodes);
        }
    }

    fn assign(&self, n: &TNode, positive: bool) {
        let lit = self.cnf.getLiteral(n);
        self.sat
            .addClause(&SatClause(vec![if positive { lit } else { !lit }]), false);
        assert!(self.sat.ok());
    }

    fn next(&self) -> (SatLiteral, bool) {
        let mut stop = false;
        let lit = self.strategy.getNext(&mut stop);
        (lit, stop)
    }

    fn enableSearch(&self) {
        let engine: Rc<dyn DecisionEngine> = self.strategy.clone();
        self.sat.setDecisionEngine(Some(&engine));
    }

    fn push(&self) {
        self.sat.push();
    }

    fn pop(&self) {
        self.sat.pop();
    }
}

#[test]
fn justification_revisits_the_last_decision_after_sat_backtracking() {
    let nm = NodeManager::new();
    let fixture = Fixture::new(&nm, DecisionMode::JUSTIFICATION);
    let [a, b, c, d] =
        ["a", "b", "c", "d"].map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    let ab = nm.mkNode(Kind::AND, (&a, &b));
    fixture.add(&nm.mkNode(Kind::OR, (&ab, &c, &d)), false);
    fixture.assign(&a, false);
    let c_lit = fixture.cnf.getLiteral(&c);
    let d_lit = fixture.cnf.getLiteral(&d);
    assert_eq!(fixture.next(), (c_lit, false));

    fixture.push();
    fixture.assign(&c, false);
    assert_eq!(fixture.next(), (d_lit, false));
    fixture.pop();
    assert_eq!(fixture.next(), (c_lit, false));

    fixture.push();
    fixture.assign(&c, true);
    assert_eq!(fixture.next(), (undefSatLiteral, true));
    assert!(fixture.strategy.isDone());
    fixture.pop();
    assert!(!fixture.strategy.isDone());
}

#[test]
fn justification_follows_the_polarity_rules_for_binary_connectives_and_ite() {
    let nm = NodeManager::new();
    let [p, q, r] =
        ["p", "q", "r"].map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    let implies = nm.mkNode(Kind::IMPLIES, (&p, &q));
    let ite = nm.mkNode(Kind::ITE, (&p, &q, &r));
    let xor = nm.mkNode(Kind::XOR, (&p, &q));
    let equal = p.eqNode(&q);
    for (formula, q_value, needs_r) in [
        (implies, None, false),
        (ite, Some(false), true),
        (xor, Some(true), false),
        (equal, Some(false), false),
    ] {
        let fixture = Fixture::new(&nm, DecisionMode::JUSTIFICATION);
        fixture.add(&formula, false);
        if let Some(q_value) = q_value {
            fixture.assign(&q, q_value);
        }
        assert_eq!(fixture.next(), (!fixture.cnf.getLiteral(&p), false));
        fixture.push();
        fixture.assign(&p, false);
        if needs_r {
            assert_eq!(fixture.next(), (fixture.cnf.getLiteral(&r), false));
            fixture.push();
            fixture.assign(&r, true);
        }
        assert_eq!(fixture.next(), (undefSatLiteral, true));
    }
}

#[test]
fn active_definitions_take_priority_and_a_false_assertion_defers_to_sat() {
    let nm = NodeManager::new();
    let fixture = Fixture::new(&nm, DecisionMode::JUSTIFICATION);
    let [p, q, r, s] =
        ["p", "q", "r", "s"].map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    let global = nm.mkNode(Kind::OR, (&p, &q));
    let local = nm.mkNode(Kind::OR, (&r, &s));
    fixture.add(&global, false);
    fixture.cnf.ensureLiteral(&local);
    fixture.push();
    fixture.add(&local, true);
    assert_eq!(fixture.next(), (fixture.cnf.getLiteral(&r), false));
    fixture.assign(&r, false);
    fixture.assign(&s, false);
    assert_eq!(fixture.next(), (undefSatLiteral, false));
    assert_eq!(fixture.next(), (undefSatLiteral, false));
    assert!(!fixture.strategy.isDone());
    fixture.pop();
    assert_eq!(fixture.next(), (fixture.cnf.getLiteral(&p), false));
}

#[test]
fn stop_only_waits_for_sat_and_miniscopes_negated_disjunctions() {
    let nm = NodeManager::new();
    let fixture = Fixture::new(&nm, DecisionMode::STOPONLY);
    let [p, q, r] =
        ["p", "q", "r"].map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    let both = nm.mkNode(Kind::AND, (&p, &q));
    fixture.add(&nm.mkNode(Kind::OR, (&both, &r)).notNode(), false);
    fixture.assign(&r, false);
    assert_eq!(fixture.next(), (undefSatLiteral, false));
    fixture.push();
    fixture.assign(&q, false);
    assert_eq!(fixture.next(), (undefSatLiteral, true));
}

#[test]
fn mini_sat_uses_justification_and_frozen_phases_during_search() {
    let nm = NodeManager::new();
    for (mode, expected_phase) in [
        (DecisionMode::JUSTIFICATION, SAT_VALUE_TRUE),
        (DecisionMode::STOPONLY, SAT_VALUE_FALSE),
    ] {
        let fixture = Fixture::new(&nm, mode);
        fixture.enableSearch();
        let [p, q, unused] = ["p", "q", "unused"]
            .map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
        let either = nm.mkNode(Kind::OR, (&p, &q));
        fixture.cnf.convertAndAssert(&either, false, false);
        fixture.add(&either, false);
        fixture.cnf.ensureLiteral(&unused);
        let p = fixture.cnf.getLiteral(&p);
        let q = fixture.cnf.getLiteral(&q);
        let unused = fixture.cnf.getLiteral(&unused);

        assert_eq!(fixture.sat.solve(), SAT_VALUE_TRUE);
        assert_eq!(fixture.sat.modelValue(p), expected_phase);
        assert_eq!(fixture.sat.modelValue(unused), SAT_VALUE_UNKNOWN);

        fixture.sat.preferPhase(!p);
        assert_eq!(fixture.sat.solve(), SAT_VALUE_TRUE);
        assert_eq!(fixture.sat.modelValue(p), SAT_VALUE_FALSE);
        assert_eq!(fixture.sat.modelValue(q), SAT_VALUE_TRUE);
    }
}

#[test]
fn mini_sat_backtracks_justification_and_satisfies_untracked_clauses() {
    let nm = NodeManager::new();
    let fixture = Fixture::new(&nm, DecisionMode::JUSTIFICATION);
    fixture.enableSearch();
    let [p, q, r, s, t] = ["p", "q", "r", "s", "t"]
        .map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    let either = nm.mkNode(Kind::OR, (&p, &q));
    fixture.cnf.convertAndAssert(&either, false, false);
    fixture.add(&either, false);
    for n in [&r, &s, &t] {
        fixture.cnf.ensureLiteral(n);
    }
    let [p, q, r, s, t] = [&p, &q, &r, &s, &t].map(|n| fixture.cnf.getLiteral(n));
    for lits in [[!p, r], [!p, !r], [s, t]] {
        fixture.sat.addClause(&SatClause(lits.to_vec()), false);
    }
    let base = fixture.env.getContext().getLevel();

    assert_eq!(fixture.sat.solve(), SAT_VALUE_TRUE);
    assert_eq!(fixture.sat.value(p), SAT_VALUE_FALSE);
    assert_eq!(fixture.sat.modelValue(q), SAT_VALUE_TRUE);
    assert!(
        [s, t]
            .iter()
            .any(|&lit| fixture.sat.modelValue(lit) == SAT_VALUE_TRUE)
    );
    assert_eq!(fixture.env.getContext().getLevel(), base);

    assert_eq!(fixture.sat.solve_assumptions(&[!q]), SAT_VALUE_FALSE);
    assert_eq!(fixture.sat.solve(), SAT_VALUE_TRUE);
    assert_eq!(fixture.env.getContext().getLevel(), base);
}
