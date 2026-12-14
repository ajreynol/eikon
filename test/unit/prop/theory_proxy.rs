use std::cell::{Cell, RefCell};
use std::rc::Rc;
use std::slice::from_ref;

use eikon::expr::node_algorithm::hasSubterm;
use eikon::expr::skolem_manager::SkolemManager;
use eikon::include::cvc5::cvc5_types::UnknownExplanation;
use eikon::include::cvc5::cvc5_types::modes::LearnedLitType::{
    self, CONSTANT_PROP, INPUT, INTERNAL, PREPROCESS, SOLVABLE,
};
use eikon::include::cvc5::cvc5_types::modes::ProofComponent;
use eikon::options::base_options::OutputTag;
use eikon::options::decision_options::DecisionMode;
use eikon::options::proof_options::ProofCheckMode;
use eikon::options::prop_options::{PreRegisterMode, SatSolverMode};
use eikon::options::smt_options::UnsatCoresMode;
use eikon::proof::proof_checker::ProofChecker;
use eikon::proof::proof_node::Pf;
use eikon::proof::proof_node_algorithm::getFreeAssumptions;
use eikon::proof::proof_node_manager::ProofNodeManager;
use eikon::proof::proof_rule_checker::ProofRuleChecker;
use eikon::proof::trust_node::TrustNode;
use eikon::prop::cnf_stream::CnfStream;
use eikon::prop::prop_engine::PropEngine;
use eikon::prop::prop_proof_manager::PropPfManager;
use eikon::prop::registrar::Registrar;
use eikon::prop::sat_solver::{CDCLTSatSolver, SatSolver};
use eikon::prop::sat_solver_types::{
    SAT_VALUE_FALSE, SAT_VALUE_TRUE, SAT_VALUE_UNKNOWN, SatClause, SatLiteral, SatValue,
    undefSatLiteral,
};
use eikon::prop::theory_proxy::TheoryProxy;
use eikon::smt::env::Env;
use eikon::theory::arith::arith_rewriter::ArithRewriter;
use eikon::theory::booleans::proof_checker::BoolProofRuleChecker;
use eikon::theory::booleans::theory_bool_rewriter::TheoryBoolRewriter;
use eikon::theory::builtin::proof_checker::BuiltinProofRuleChecker;
use eikon::theory::builtin::theory_builtin_rewriter::TheoryBuiltinRewriter;
use eikon::theory::incomplete_id::IncompleteId;
use eikon::theory::inference_id::InferenceId;
use eikon::theory::lemma_property::LemmaProperty;
use eikon::theory::skolem_lemma::SkolemLemma;
use eikon::theory::theory::Effort::{self, EFFORT_FULL, EFFORT_STANDARD};
use eikon::theory::theory_engine::TheoryEngine;
use eikon::theory::theory_id::{THEORY_ARITH, THEORY_BOOL, THEORY_BUILTIN, THEORY_UF};
use eikon::theory::trust_substitutions::TrustSubstitutionMap;
use eikon::theory::uf::proof_checker::UfProofRuleChecker;
use eikon::theory::uf::theory_uf_rewriter::TheoryUfRewriter;
use eikon::util::hash::{HashMap, HashSet};
use eikon::util::rational::Rational;
use eikon::util::resource_manager::Resource;
use eikon::util::result::Status;
use eikon::{Kind, Node, NodeManager, ProofRule, TNode};

#[derive(Debug, PartialEq, Eq)]
enum TheoryEvent {
    Register(Node),
    Input(Vec<Node>),
    Assert(Node),
    Check(Effort),
    Explain(Node),
    Restart,
    Presolve,
    Postsolve(SatValue),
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
    /// Why the model, or the refutation, is unsound, or NONE.
    modelUnsound: Cell<IncompleteId>,
    refutationUnsound: Cell<IncompleteId>,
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
    fn ppRewrite(&self, _term: &TNode, _lems: &mut Vec<SkolemLemma>) -> TrustNode {
        TrustNode::null()
    }

    fn notifyPreprocessedAssertions(&self, assertions: &[Node]) {
        self.events
            .borrow_mut()
            .push(TheoryEvent::Input(assertions.to_vec()));
    }

    /// Solve an equality for a variable that the other side does not
    /// contain, as `TheoryUF::ppAssert` does.
    fn solve(&self, tliteral: &TrustNode, substitutionOut: &TrustSubstitutionMap) -> bool {
        let literal = tliteral.getNode();
        if literal.getKind() != Kind::EQUAL {
            return false;
        }
        for i in 0..2 {
            if literal[i].isVar() && !hasSubterm(&literal[1 - i], &literal[i], None) {
                substitutionOut.addSubstitution(&literal[i], &literal[1 - i], None);
                return true;
            }
        }
        false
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

    fn presolve(&self) -> bool {
        self.events.borrow_mut().push(TheoryEvent::Presolve);
        false
    }

    fn postsolve(&self, result: SatValue) {
        self.events
            .borrow_mut()
            .push(TheoryEvent::Postsolve(result));
    }

    fn isModelUnsound(&self) -> bool {
        self.modelUnsound.get() != IncompleteId::NONE
    }

    fn isRefutationUnsound(&self) -> bool {
        self.refutationUnsound.get() != IncompleteId::NONE
    }

    fn getModelUnsoundId(&self) -> IncompleteId {
        self.modelUnsound.get()
    }

    fn getRefutationUnsoundId(&self) -> IncompleteId {
        self.refutationUnsound.get()
    }
    fn spendResource(&self, _r: eikon::util::resource_manager::Resource) {
        unimplemented!()
    }
    fn getPropEngine(&self) -> Rc<eikon::prop::prop_engine::PropEngine> {
        unimplemented!()
    }
    fn getModel(&self) -> Option<Rc<dyn eikon::theory::theory_model::TheoryModel>> {
        unimplemented!()
    }
    fn theoryOf_id(
        &self,
        _theoryId: eikon::theory::theory_id::TheoryId,
    ) -> Option<Rc<dyn eikon::theory::theory::Theory>> {
        unimplemented!()
    }
    fn isTheoryEnabled(&self, _theoryId: eikon::theory::theory_id::TheoryId) -> bool {
        unimplemented!()
    }
    fn assertToTheory(
        &self,
        _assertion: &TNode,
        _originalAssertion: &TNode,
        _toTheoryId: eikon::theory::theory_id::TheoryId,
        _fromTheoryId: eikon::theory::theory_id::TheoryId,
    ) {
        unimplemented!()
    }
    fn isRelevant(&self, _lit: &Node) -> bool {
        unimplemented!()
    }
    fn isLegalElimination(&self, _x: &TNode, _val: &TNode) -> bool {
        unimplemented!()
    }
    fn hasSatValue(&self, _n: &TNode, _value: Option<&mut bool>) -> bool {
        unimplemented!()
    }
    fn getEqualityStatus(
        &self,
        _a: &TNode,
        _b: &TNode,
    ) -> eikon::theory::valuation::EqualityStatus {
        unimplemented!()
    }
    fn getCandidateModelValue(&self, _var: &TNode) -> Node {
        unimplemented!()
    }
    fn entailmentCheck(&self, _mode: eikon::options::TheoryOfMode, _lit: &TNode) -> (bool, Node) {
        unimplemented!()
    }
    fn conflict(
        &self,
        _conflict: &TrustNode,
        _id: eikon::theory::inference_id::InferenceId,
        _theoryId: eikon::theory::TheoryId,
    ) {
        unimplemented!()
    }
    fn setModelUnsound_theory(&self, _theory: eikon::theory::TheoryId, _id: IncompleteId) {
        unimplemented!()
    }
    fn setRefutationUnsound_theory(&self, _theory: eikon::theory::TheoryId, _id: IncompleteId) {
        unimplemented!()
    }
    fn propagate(&self, _literal: &TNode, _theory: eikon::theory::TheoryId) -> bool {
        unimplemented!()
    }
    fn lemma(
        &self,
        _node: &TrustNode,
        _id: eikon::theory::inference_id::InferenceId,
        _p: eikon::theory::lemma_property::LemmaProperty,
        _from: Option<eikon::theory::TheoryId>,
    ) {
        unimplemented!()
    }
    fn ensureLemmaAtoms(&self, _n: &TNode, _atomsTo: eikon::theory::TheoryId) {
        unimplemented!()
    }
    fn d_interrupted(&self) -> bool {
        unimplemented!()
    }
    fn set_d_outputChannelUsed(&self, _used: bool) {
        unimplemented!()
    }
}

struct Fixture {
    proxy: Rc<TheoryProxy>,
    cnf: Rc<CnfStream>,
    sat: Rc<dyn CDCLTSatSolver>,
    propEngine: Rc<PropEngine>,
    recorder: Rc<TheoryRecorder>,
    env: Rc<Env>,
    /// With proofs: the prop proof manager, which clausifies with proofs,
    /// and the proof node manager.
    proofs: Option<(Rc<PropPfManager>, Rc<ProofNodeManager>)>,
}

impl Fixture {
    fn new(nm: &NodeManager, mode: DecisionMode, preregister: PreRegisterMode) -> Self {
        Self::newWith(nm, mode, preregister, false, false)
    }

    /// With `--produce-learned-literals`, which makes the zero-level learner.
    fn newLearning(nm: &NodeManager, mode: DecisionMode) -> Self {
        Self::newWith(nm, mode, PreRegisterMode::EAGER, true, false)
    }

    /// With `--produce-proofs`, which makes MiniSat's proof manager, and
    /// with eager proof checking.
    fn newProving(nm: &NodeManager, mode: DecisionMode) -> Self {
        Self::newWith(nm, mode, PreRegisterMode::EAGER, false, true)
    }

    fn newWith(
        nm: &NodeManager,
        mode: DecisionMode,
        preregister: PreRegisterMode,
        produceLearnedLiterals: bool,
        produceProofs: bool,
    ) -> Self {
        let env = Env::new(nm, None);
        let options = env.getOptions();
        options.borrow_mut().write_decision().decisionMode = mode;
        options.borrow_mut().write_prop().preRegisterMode = preregister;
        options.borrow_mut().write_smt().produceLearnedLiterals = produceLearnedLiterals;
        options.borrow_mut().write_smt().produceProofs = produceProofs;
        // With proofs, the prop proof manager tracks the lemmas' inference
        // ids for `-o unsat-core-lemmas`.
        options.borrow_mut().write_base().outputTagHolder[OutputTag::UNSAT_CORE_LEMMAS as usize] =
            produceProofs;
        {
            // The prop engine rewrites the lemmas it preprocesses, the
            // learner the literals it learns, and clausification with proofs
            // normalizes the clauses.
            let rew = env.getRewriter();
            rew.registerTheoryRewriter(
                THEORY_BUILTIN,
                Some(Rc::new(TheoryBuiltinRewriter::new(nm))),
            );
            rew.registerTheoryRewriter(THEORY_BOOL, Some(Rc::new(TheoryBoolRewriter::new(nm))));
            rew.registerTheoryRewriter(THEORY_UF, Some(Rc::new(TheoryUfRewriter::new(nm))));
            rew.registerTheoryRewriter(THEORY_ARITH, Some(Rc::new(ArithRewriter::new(nm))));
        }
        let pnm = produceProofs.then(|| {
            options.borrow_mut().write_proof().proofCheck = ProofCheckMode::EAGER;
            let rew = env.getRewriter();
            let pc = Rc::new(ProofChecker::new(
                &env.getStatisticsRegistry(),
                ProofCheckMode::EAGER,
            ));
            Rc::new(BuiltinProofRuleChecker::new(nm, &rew, &env)).registerTo(&pc);
            Rc::new(BoolProofRuleChecker::new(nm)).registerTo(&pc);
            Rc::new(UfProofRuleChecker::new(nm)).registerTo(&pc);
            let pnm = Rc::new(ProofNodeManager::new(nm, &options, &rew, &pc));
            env.finishInit(Some(&pnm));
            pnm
        });
        let recorder = Rc::new(TheoryRecorder::default());
        let engine: Rc<dyn TheoryEngine> = recorder.clone();
        // The prop engine makes the theory proxy, the CNF stream, MiniSat and,
        // when producing SAT proofs, the prop proof manager.
        options.borrow_mut().write_prop().satSolver = SatSolverMode::MINISAT;
        let propEngine = PropEngine::new(&env, &engine);
        propEngine.finishInit();
        let proxy = propEngine.getTheoryProxy().clone();
        let cnf = propEngine.getCnfStream().clone();
        let sat = propEngine.getSatSolver().clone();
        let proofs = pnm.map(|pnm| (propEngine.getPropPfManager().unwrap().clone(), pnm));
        Self {
            proxy,
            cnf,
            sat,
            propEngine,
            recorder,
            env,
            proofs,
        }
    }

    fn next(&self) -> (SatLiteral, bool, bool) {
        let mut phase = true;
        let mut stop = true;
        let lit = self.proxy.getNextDecisionRequest(&mut phase, &mut stop);
        (lit, phase, stop)
    }

    /// Enqueue a literal for the theories, as the SAT solver does when it
    /// assigns it, at the current level of the SAT context.
    fn enqueue(&self, atom: &Node, negated: bool) {
        self.cnf.ensureLiteral(atom);
        let lit = self.cnf.getLiteral(atom);
        self.proxy
            .enqueueTheoryLiteral(&if negated { !lit } else { lit });
    }

    fn learned(&self, ltype: LearnedLitType) -> HashSet<Node> {
        HashSet::from_iter(self.proxy.getLearnedZeroLevelLiterals(ltype))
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

    assert_eq!(fixture.sat.solve_assumptions(&[pLit]), SAT_VALUE_TRUE);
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

    assert_eq!(fixture.sat.solve_assumptions(&[p, q]), SAT_VALUE_FALSE);
    assert!(fixture.sat.ok());
    let assumptions = unsatAssumptions(&*fixture.sat);
    assert_eq!(assumptions.len(), 2);
    assert!(assumptions.contains(&p) && assumptions.contains(&q));
    fixture.sat.resetTrail();
    assert_eq!(fixture.sat.solve_assumptions(&[p]), SAT_VALUE_TRUE);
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
    assert_eq!(fixture.sat.solve_resource(&mut budget), SAT_VALUE_UNKNOWN);
    assert_eq!(budget, 1);
    assert!(!fixture.sat.ok());
    fixture.sat.resetTrail();
    assert_eq!(fixture.sat.solve(), SAT_VALUE_FALSE);

    fixture.sat.resetTrail();
    fixture.sat.pop();
    user.pop();
    assert!(fixture.sat.ok());
    assert_eq!(fixture.sat.solve_assumptions(&[!p]), SAT_VALUE_TRUE);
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

    assert_eq!(fixture.sat.solve_assumptions(&[aLit]), SAT_VALUE_TRUE);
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
        fixture.sat.solve_assumptions(&[aLit, !bLit]),
        SAT_VALUE_FALSE
    );
    assert!(fixture.sat.ok());
    assert_eq!(unsatAssumptions(&*fixture.sat), [!bLit, aLit]);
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
        fixture.sat.solve_assumptions(&[!bLit, aLit]),
        SAT_VALUE_FALSE
    );
    assert_eq!(unsatAssumptions(&*fixture.sat), [aLit, !bLit]);
    assert!(
        fixture
            .recorder
            .events
            .take()
            .contains(&TheoryEvent::Explain(b))
    );
    fixture.sat.resetTrail();
    assert_eq!(fixture.sat.solve_assumptions(&[aLit]), SAT_VALUE_TRUE);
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

    assert_eq!(fixture.sat.solve_assumptions(&[pLit, qLit]), SAT_VALUE_TRUE);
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
    assert_eq!(fixture.sat.solve_resource(&mut budget), SAT_VALUE_UNKNOWN);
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

#[test]
fn theory_proxy_learns_and_types_the_literals_asserted_at_level_zero() {
    let nm = NodeManager::new();
    let fixture = Fixture::newLearning(&nm, DecisionMode::JUSTIFICATION);
    let ctx = fixture.env.getContext();
    let u = nm.mkSort();
    let [x, y, z, v] = ["x", "y", "z", "v"].map(|name| NodeManager::mkDummySkolem(name, &u, None));
    let f = NodeManager::mkDummySkolem("f", &nm.mkFunctionType(&u, &nm.integerType()), None);
    let [p, q, r, w, t] = ["p", "q", "r", "w", "t"]
        .map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    let fv = nm.mkNode(Kind::APPLY_UF, (&f, &v));
    let xy = x.eqNode(&y);
    let yz = y.eqNode(&z);
    let fv3 = fv.eqNode(&nm.mkConstInt(&Rational::from(3)));
    let assertions = [
        nm.mkNode(Kind::OR, (&xy, &p)),
        q.clone(),
        nm.mkNode(Kind::AND, (&r.notNode(), &nm.mkNode(Kind::OR, (&yz, &fv3)))),
    ];
    fixture
        .proxy
        .notifyInputFormulas(&assertions, &HashMap::default());
    // The top-level literals, including the conjuncts of a top-level AND,
    // are learned from preprocessing.
    assert_eq!(
        fixture.learned(PREPROCESS),
        HashSet::from_iter([q.clone(), r.notNode()])
    );

    // An input atom is learned as such; solving it substitutes y for x.
    fixture.enqueue(&xy, false);
    // An internal atom that is solved for an input symbol, once x is y.
    let xz = x.eqNode(&z);
    fixture.enqueue(&xz, false);
    // An internal atom that gives a constant to a term of the input.
    let fv5 = fv.eqNode(&nm.mkConstInt(&Rational::from(5)));
    fixture.enqueue(&fv5, false);
    // Any other internal literal.
    fixture.enqueue(&w, true);
    // A literal that preprocessing learned is not learned again.
    fixture.enqueue(&q, false);
    fixture.proxy.theoryCheck(EFFORT_STANDARD);
    assert_eq!(fixture.learned(INPUT), HashSet::from_iter([xy.clone()]));
    assert_eq!(fixture.learned(SOLVABLE), HashSet::from_iter([xz]));
    assert_eq!(fixture.learned(CONSTANT_PROP), HashSet::from_iter([fv5]));
    assert_eq!(fixture.learned(INTERNAL), HashSet::from_iter([w.notNode()]));
    assert_eq!(
        fixture.learned(PREPROCESS),
        HashSet::from_iter([q.clone(), r.notNode()])
    );

    // Nothing asserted after a decision is learned, until the search
    // backtracks to level zero.
    ctx.push();
    fixture.enqueue(&p, false);
    ctx.push();
    fixture.enqueue(&t, false);
    fixture.proxy.theoryCheck(EFFORT_STANDARD);
    ctx.pop();
    ctx.pop();
    fixture.enqueue(&t, true);
    fixture.proxy.theoryCheck(EFFORT_STANDARD);
    assert_eq!(fixture.learned(INPUT), HashSet::from_iter([xy]));
    assert_eq!(
        fixture.learned(INTERNAL),
        HashSet::from_iter([w.notNode(), t.notNode()])
    );

    assert_eq!(fixture.proxy.getLiteralType(&yz), INPUT);
    let fresh = NodeManager::mkDummySkolem("s", &nm.booleanType(), None);
    assert_eq!(fixture.proxy.getLiteralType(&fresh), INTERNAL);

    let quiet = Fixture::new(&nm, DecisionMode::JUSTIFICATION, PreRegisterMode::EAGER);
    quiet
        .proxy
        .notifyInputFormulas(&assertions, &HashMap::default());
    assert!(quiet.learned(PREPROCESS).is_empty());
    assert_eq!(quiet.proxy.getLiteralType(&yz), LearnedLitType::UNKNOWN);
}

#[test]
fn mini_sat_learns_literals_propagated_at_level_zero_after_a_user_push() {
    // cvc5 passes the SAT context level minus 1 as the decision level, and
    // after a user push learns nothing ("The zero-level learner learns
    // nothing after a user push", docs/cvc5-changes.md).
    let nm = NodeManager::new();
    let fixture = Fixture::newLearning(&nm, DecisionMode::JUSTIFICATION);
    let user = fixture.env.getUserContext();
    let ctx = fixture.env.getContext();
    // The global push of `ContextManager::setup`, then a user push.
    user.push();
    ctx.push();
    user.push();
    fixture.sat.push();

    let u = nm.mkSort();
    let [x, y] = ["x", "y"].map(|name| NodeManager::mkDummySkolem(name, &u, None));
    let [p, q] = ["p", "q"].map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    let xy = x.eqNode(&y);
    let assertions = [
        q.clone(),
        nm.mkNode(Kind::OR, (&q.notNode(), &xy)),
        nm.mkNode(Kind::OR, (&xy, &p)),
    ];
    fixture
        .proxy
        .notifyInputFormulas(&assertions, &HashMap::default());
    for assertion in &assertions {
        fixture.cnf.convertAndAssert(assertion, false, false);
    }
    assert_eq!(fixture.sat.solve(), SAT_VALUE_TRUE);
    assert_eq!(fixture.learned(PREPROCESS), HashSet::from_iter([q]));
    assert_eq!(fixture.learned(INPUT), HashSet::from_iter([xy]));

    // What was learned in the user scope goes with it.
    fixture.sat.resetTrail();
    fixture.sat.pop();
    user.pop();
    assert!(fixture.learned(PREPROCESS).is_empty());
    assert!(fixture.learned(INPUT).is_empty());
    ctx.pop();
    user.pop();
}

/// Clauses saying that three pigeons sit in two holes, one to a hole.
fn pigeonhole(nm: &NodeManager) -> Vec<Node> {
    let p: Vec<Vec<Node>> = (0..3)
        .map(|i| {
            (0..2)
                .map(|j| NodeManager::mkDummySkolem(&format!("p{i}{j}"), &nm.booleanType(), None))
                .collect()
        })
        .collect();
    let mut clauses: Vec<Node> = p
        .iter()
        .map(|holes| nm.mkNode(Kind::OR, (&holes[0], &holes[1])))
        .collect();
    for j in 0..2 {
        for i in 0..3 {
            for k in i + 1..3 {
                clauses.push(nm.mkNode(Kind::OR, (&p[i][j].notNode(), &p[k][j].notNode())));
            }
        }
    }
    clauses
}

/// Check every step of `pf` again, and that what it assumes is among
/// `clauses`.
fn checkClosedBy(fixture: &Fixture, pf: &Pf, clauses: &[Node]) {
    let (_, pnm) = fixture.proofs.as_ref().unwrap();
    let pc = pnm.getChecker();
    let mut visit: Vec<Pf> = vec![pf.clone()];
    let mut seen = HashSet::default();
    while let Some(cur) = visit.pop() {
        if !seen.insert(Rc::as_ptr(&cur)) {
            continue;
        }
        let result = cur.getResult();
        assert_eq!(pc.check(&cur, &result), result, "{:?}", cur.getRule());
        visit.extend(cur.getChildren());
    }
    let mut free = Vec::new();
    getFreeAssumptions(pf, &mut free);
    assert!(!free.is_empty());
    for assumption in free {
        assert!(clauses.contains(&assumption), "{assumption:?}");
    }
}

#[test]
fn mini_sat_proves_false_from_its_input_clauses() {
    let nm = NodeManager::new();
    let fixture = Fixture::newProving(&nm, DecisionMode::INTERNAL);
    let (ppm, _) = fixture.proofs.as_ref().unwrap();
    let clauses = pigeonhole(&nm);
    for clause in &clauses {
        ppm.convertAndAssert(InferenceId::INPUT, clause, false, false, true, None);
    }
    assert_eq!(fixture.sat.solve(), SAT_VALUE_FALSE);
    let pf = fixture.sat.getProof().unwrap();
    assert_eq!(pf.getResult(), nm.mkConst(&false));
    assert_eq!(pf.getRule(), ProofRule::CHAIN_M_RESOLUTION);
    // Some clauses were learned and resolved.
    assert!(
        pf.getChildren()
            .iter()
            .any(|child| child.getRule() == ProofRule::CHAIN_M_RESOLUTION)
    );
    checkClosedBy(&fixture, &pf, &ppm.getInputClauses());
}

#[test]
fn the_prop_proof_connects_the_cnf_and_finds_the_lemmas_used() {
    let nm = NodeManager::new();
    let fixture = Fixture::newProving(&nm, DecisionMode::INTERNAL);
    let (ppm, _) = fixture.proofs.as_ref().unwrap();
    let clauses = pigeonhole(&nm);
    // The pigeons' clauses are input, the holes' are lemmas (without proofs
    // of their own).
    let (inputs, lemmas) = clauses.split_at(3);
    for clause in inputs {
        ppm.convertAndAssert(InferenceId::INPUT, clause, false, false, true, None);
    }
    for clause in lemmas {
        ppm.convertAndAssert(
            InferenceId::EQ_CONSTANT_MERGE,
            clause,
            false,
            false,
            false,
            None,
        );
    }
    assert_eq!(fixture.sat.solve(), SAT_VALUE_FALSE);
    // Each proof is computed once in a user context.
    let satPf = ppm.getProof(false);
    assert!(Rc::ptr_eq(&satPf, &ppm.getProof(false)));
    let connected = ppm.getProof(true);
    assert!(Rc::ptr_eq(&connected, &ppm.getProof(true)));
    assert!(!Rc::ptr_eq(&satPf, &connected));
    checkClosedBy(&fixture, &connected, &clauses);
    // The proof is closed by the input and, given them, the lemmas.
    ppm.checkProof(lemmas);
    // The pigeonhole clauses are minimally unsatisfiable, so all are used.
    let used = ppm.getUnsatCoreLemmas();
    assert_eq!(used.len(), lemmas.len());
    for lemma in &used {
        let mut timestamp = u64::MAX;
        assert_eq!(
            ppm.getInferenceIdFor(lemma, &mut timestamp),
            InferenceId::EQ_CONSTANT_MERGE
        );
        assert_eq!(timestamp, 0);
    }
    let mut timestamp = u64::MAX;
    assert_eq!(
        ppm.getInferenceIdFor(&inputs[0], &mut timestamp),
        InferenceId::NONE
    );
    assert_eq!(timestamp, u64::MAX);
    let lemmaLeaves = ppm.getProofLeaves(ProofComponent::THEORY_LEMMAS);
    assert_eq!(lemmaLeaves.len(), lemmas.len());
    let inputLeaves = ppm.getProofLeaves(ProofComponent::PREPROCESS);
    assert_eq!(inputLeaves.len(), inputs.len());
}

#[test]
fn mini_sat_proves_false_again_after_a_user_pop() {
    let nm = NodeManager::new();
    let fixture = Fixture::newProving(&nm, DecisionMode::JUSTIFICATION);
    let (ppm, _) = fixture.proofs.as_ref().unwrap();
    let user = fixture.env.getUserContext();
    let ctx = fixture.env.getContext();
    // The global push of `ContextManager::setup`.
    user.push();
    ctx.push();
    let clauses = pigeonhole(&nm);
    // Each pigeon sits somewhere, at the outer level. As
    // PropEngine::assertInputFormulas, tell the decision engine too.
    fixture
        .proxy
        .notifyInputFormulas(&clauses[..3], &HashMap::default());
    for clause in &clauses[..3] {
        ppm.convertAndAssert(InferenceId::INPUT, clause, false, false, true, None);
    }
    for _ in 0..2 {
        user.push();
        fixture.sat.push();
        fixture
            .proxy
            .notifyInputFormulas(&clauses[3..], &HashMap::default());
        for clause in &clauses[3..] {
            ppm.convertAndAssert(InferenceId::INPUT, clause, false, false, true, None);
        }
        assert_eq!(fixture.sat.solve(), SAT_VALUE_FALSE);
        let pf = fixture.sat.getProof().unwrap();
        assert_eq!(pf.getResult(), nm.mkConst(&false));
        // With true and not false, which PropEngine::finishInit asserts.
        let inputs = ppm.getInputClauses();
        assert_eq!(inputs.len(), clauses.len() + 2);
        checkClosedBy(&fixture, &pf, &inputs);
        fixture.sat.resetTrail();
        fixture.sat.pop();
        user.pop();
        assert_eq!(ppm.getInputClauses().len(), 3 + 2);
    }
    assert_eq!(fixture.sat.solve(), SAT_VALUE_TRUE);
    ctx.pop();
    user.pop();
}

/// The unsat assumptions of the last check, as cvc5's out parameter gives
/// them.
fn unsatAssumptions(sat: &dyn SatSolver) -> Vec<SatLiteral> {
    let mut assumptions = Vec::new();
    sat.getUnsatAssumptions(&mut assumptions);
    assumptions
}

/// PropEngine::checkSat over MiniSat: presolve and postsolve around the
/// search, lemmas and assumptions in user scopes, the unsat core of the
/// assumptions, and "unknown" when a theory marks the model or the
/// refutation unsound, or with `--preprocess-only`.
#[test]
fn the_prop_engine_checks_satisfiability() {
    let nm = NodeManager::new();
    let fixture = Fixture::new(&nm, DecisionMode::JUSTIFICATION, PreRegisterMode::EAGER);
    let pe = &fixture.propEngine;
    let user = fixture.env.getUserContext();
    let ctx = fixture.env.getContext();
    let options = fixture.env.getOptions();
    // The global push of `ContextManager::setup`.
    user.push();
    ctx.push();
    let [p, q] = ["p", "q"].map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    let tt = nm.mkConst(&true);
    let ff = nm.mkConst(&false);
    let assertions = [nm.mkNode(Kind::OR, (&p, &q)), p.notNode()];
    pe.assertInputFormulas(&assertions, &mut HashMap::default(), None);
    fixture.recorder.events.take();

    let result = pe.checkSat();
    assert_eq!(result.getStatus(), Status::SAT);
    assert!(!pe.isRunning());
    let events = fixture.recorder.events.take();
    assert_eq!(events.first(), Some(&TheoryEvent::Presolve));
    assert_eq!(events.last(), Some(&TheoryEvent::Postsolve(SAT_VALUE_TRUE)));
    assert_eq!(pe.getValue(&p), ff);
    assert_eq!(pe.getValue(&q), tt);
    let mut value = false;
    assert!(pe.hasValue(&q, &mut value) && value);
    assert!(pe.isSatLiteral(&p) && !pe.isSatLiteral(&nm.mkNode(Kind::AND, (&p, &q))));
    pe.resetTrail();

    // A lemma in a user scope refutes the assertions until it is popped.
    user.push();
    pe.push();
    let lemma = TrustNode::mkTrustLemma(&q.notNode(), None);
    pe.assertLemma(
        InferenceId::EQ_CONSTANT_MERGE,
        &lemma,
        LemmaProperty::NONE,
        THEORY_UF,
    );
    assert_eq!(pe.checkSat().getStatus(), Status::UNSAT);
    assert_eq!(
        fixture.recorder.events.take().last(),
        Some(&TheoryEvent::Postsolve(SAT_VALUE_FALSE))
    );
    // ... unless a theory marks the refutation unsound.
    fixture
        .recorder
        .refutationUnsound
        .set(IncompleteId::QUANTIFIERS);
    let result = pe.checkSat();
    assert_eq!(result.getStatus(), Status::UNKNOWN);
    assert_eq!(
        result.getUnknownExplanation(),
        UnknownExplanation::INCOMPLETE
    );
    fixture.recorder.refutationUnsound.set(IncompleteId::NONE);
    pe.resetTrail();
    pe.pop();
    user.pop();

    // A model that a theory marks unsound is "unknown".
    fixture.recorder.modelUnsound.set(IncompleteId::ARITH_NL);
    let result = pe.checkSat();
    assert_eq!(result.getStatus(), Status::UNKNOWN);
    assert_eq!(
        result.getUnknownExplanation(),
        UnknownExplanation::INCOMPLETE
    );
    fixture.recorder.modelUnsound.set(IncompleteId::NONE);
    assert_eq!(pe.checkSat().getStatus(), Status::SAT);
    pe.resetTrail();

    // The assumptions of a check-sat-assuming call are passed to MiniSat as
    // assumptions, and the core is those it used.
    options.borrow_mut().write_smt().unsatCoresMode = UnsatCoresMode::ASSUMPTIONS;
    user.push();
    pe.push();
    let assumption = q.notNode();
    pe.assertInputFormulas(from_ref(&assumption), &mut HashMap::default(), Some(true));
    assert_eq!(pe.checkSat().getStatus(), Status::UNSAT);
    let mut core = Vec::new();
    pe.getUnsatCore(&mut core);
    assert_eq!(core, [assumption]);
    pe.resetTrail();
    pe.pop();
    user.pop();
    assert_eq!(pe.checkSat().getStatus(), Status::SAT);
    pe.resetTrail();

    // With --preprocess-only, nothing is solved.
    options.borrow_mut().write_base().preprocessOnly = true;
    fixture.recorder.events.take();
    let result = pe.checkSat();
    assert_eq!(result.getStatus(), Status::UNKNOWN);
    assert_eq!(
        result.getUnknownExplanation(),
        UnknownExplanation::REQUIRES_FULL_CHECK
    );
    assert!(fixture.recorder.events.take().is_empty());
    ctx.pop();
    user.pop();
}

/// PropEngine::getPreprocessedTerm removes term formulas, asserts the
/// skolems' definitions as lemmas, and gives the skolems and their
/// preprocessed definitions recursively.
#[test]
fn the_prop_engine_preprocesses_terms_and_asserts_skolem_definitions() {
    let nm = NodeManager::new();
    let fixture = Fixture::newLearning(&nm, DecisionMode::JUSTIFICATION);
    let pe = &fixture.propEngine;
    let user = fixture.env.getUserContext();
    let ctx = fixture.env.getContext();
    user.push();
    ctx.push();
    let [c, d] = ["c", "d"].map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    let [a, b] = ["a", "b"].map(|name| NodeManager::mkDummySkolem(name, &nm.integerType(), None));
    // (= (ite c (ite d a b) b) a)
    let inner = nm.mkNode(Kind::ITE, (&d, &a, &b));
    let outer = nm.mkNode(Kind::ITE, (&c, &inner, &b));
    let atom = nm.mkNode(Kind::EQUAL, (&outer, &a));
    let (mut skAsserts, mut sks) = (Vec::new(), Vec::new());
    let pre = pe.getPreprocessedTerm(&atom, Some(&mut skAsserts), Some(&mut sks));
    assert!(!hasSubterm(&pre, &outer, None));
    assert_eq!(sks.len(), 2);
    assert_eq!(skAsserts.len(), 2);
    for (k, def) in sks.iter().zip(&skAsserts) {
        assert!(hasSubterm(def, k, None));
    }
    // The same term again gives the same form.
    assert_eq!(pe.getPreprocessedTerm(&atom, None, None), pre);
    // ensureLiteral gives a literal to the preprocessed form.
    let lit = pe.ensureLiteral(&atom);
    assert_eq!(lit, pre);
    assert!(pe.isSatLiteral(&lit));
    ctx.pop();
    user.pop();
}
