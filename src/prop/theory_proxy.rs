//! Partial port of src/prop/theory_proxy.{h,cpp}. Connects the CNF stream,
//! decision engine and theory callbacks. Proof registration for propagation
//! explanations, the `-o lemmas` output of an explained propagation,
//! zero-level learning and preprocessing await their ports.

use std::cell::{Cell, OnceCell};
use std::rc::{Rc, Weak};

use crate::context::cdqueue::CDQueue;
use crate::decision::decision_engine::{DecisionEngine, DecisionEngineEmpty};
use crate::decision::justification_strategy::JustificationStrategy;
use crate::options::decision_options::DecisionMode;
use crate::proof::trust_node::{TrustNode, TrustNodeKind};
use crate::prop::cnf_stream::CnfStream;
use crate::prop::registrar::Registrar;
use crate::prop::sat_solver::SatSolver;
use crate::prop::sat_solver_types::{SatClause, SatLiteral};
use crate::prop::skolem_def_manager::SkolemDefManager;
use crate::prop::theory_preregistrar::TheoryPreregistrar;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::theory::Effort;
use crate::theory::theory_engine::TheoryEngine;
use crate::util::hash::{HashMap, HashSet};
use crate::util::resource_manager::Resource;
use crate::{Assert, Kind, Node, TNode};

pub struct TheoryProxy {
    base: EnvObj,
    d_cnfStream: OnceCell<Weak<CnfStream>>,
    d_decisionEngine: OnceCell<Rc<dyn DecisionEngine>>,
    d_dmTrackActiveSkDefs: Cell<bool>,
    d_theoryEngine: Weak<dyn TheoryEngine>,
    d_queue: CDQueue<Node>,
    d_skdm: Weak<SkolemDefManager>,
    d_prr: Rc<TheoryPreregistrar>,
    d_activatedSkDefs: Cell<bool>,
}

impl TheoryProxy {
    pub fn new(
        env: &Rc<Env>,
        theoryEngine: &Rc<dyn TheoryEngine>,
        skdm: &Rc<SkolemDefManager>,
    ) -> Rc<Self> {
        let registrar: Rc<dyn Registrar> = theoryEngine.clone();
        Rc::new(Self {
            base: EnvObj::new(env),
            d_cnfStream: OnceCell::new(),
            d_decisionEngine: OnceCell::new(),
            d_dmTrackActiveSkDefs: Cell::new(false),
            d_theoryEngine: Rc::downgrade(theoryEngine),
            d_queue: CDQueue::new(&env.getContext(), None, None),
            d_skdm: Rc::downgrade(skdm),
            d_prr: TheoryPreregistrar::new(env, &registrar),
            d_activatedSkDefs: Cell::new(false),
        })
    }

    pub fn finishInit(&self, ss: &Rc<dyn SatSolver>, cs: &Rc<CnfStream>) {
        let env = self.base.env();
        let mode = env.getOptions().borrow().decision().decisionMode;
        let engine: Rc<dyn DecisionEngine> = match mode {
            DecisionMode::INTERNAL => Rc::new(DecisionEngineEmpty::new(&env)),
            DecisionMode::JUSTIFICATION | DecisionMode::STOPONLY => {
                Rc::new(JustificationStrategy::new(&env, ss, cs))
            }
        };
        assert!(self.d_decisionEngine.set(engine).is_ok());
        // Safe mode uses jh-skolem-rlv=assert. Its decision strategies
        // consider a definition only after the skolem becomes active.
        self.d_dmTrackActiveSkDefs
            .set(mode != DecisionMode::INTERNAL);
        assert!(self.d_cnfStream.set(Rc::downgrade(cs)).is_ok());
    }

    /// Notify the proxy before clausification can trigger preregistration lemmas.
    pub fn notifyInputFormulas(&self, assertions: &[Node], skolemMap: &HashMap<usize, Node>) {
        self.theoryEngine().notifyPreprocessedAssertions(assertions);
        for (i, assertion) in assertions.iter().enumerate() {
            let skolem = skolemMap.get(&i).filter(|s| !s.isNull()).map(|s| &**s);
            if let Some(skolem) = skolem {
                self.notifySkolemDefinition(assertion, skolem);
            }
            self.notifyAssertion(assertion, skolem, false);
        }
    }

    pub fn notifySkolemDefinition(&self, assertion: &Node, skolem: &TNode) {
        Assert!(!skolem.isNull());
        self.skolemDefManager()
            .notifySkolemDefinition(skolem, assertion);
    }

    pub fn notifyAssertion(&self, assertion: &TNode, skolem: Option<&TNode>, local: bool) {
        if assertion.isConst() {
            return;
        }
        let lemma = std::slice::from_ref(assertion);
        if local {
            self.getDecisionEngine().addLocalAssertions(lemma);
        } else if skolem.is_none() || !self.d_dmTrackActiveSkDefs.get() {
            self.getDecisionEngine().addAssertions(lemma);
        }
    }

    pub fn theoryCheck(&self, mut effort: Effort) {
        self.d_activatedSkDefs.set(false);
        let theoryEngine = self.theoryEngine();
        while !self.d_queue.empty() {
            let assertion = self.d_queue.front().clone();
            self.d_queue.pop();
            self.d_prr.notifyAsserted(&assertion);
            theoryEngine.assertFact(&assertion);
            if self.d_dmTrackActiveSkDefs.get() {
                let mut activeSkolemDefs = Vec::new();
                self.skolemDefManager()
                    .notifyAsserted(&assertion, &mut activeSkolemDefs);
                if !activeSkolemDefs.is_empty() {
                    self.getDecisionEngine()
                        .addLocalAssertions(&activeSkolemDefs);
                    effort = Effort::EFFORT_STANDARD;
                    self.d_activatedSkDefs.set(true);
                }
            }
        }
        theoryEngine.check(effort);
    }

    pub fn theoryPropagate(&self, output: &mut Vec<SatLiteral>) {
        let mut literals = Vec::new();
        self.theoryEngine().getPropagatedLiterals(&mut literals);
        let cnf = self.getCnfStream();
        output.extend(literals.iter().map(|n| cnf.getLiteral(n)));
    }

    /// Append the propagated literal and the negation of each explanation
    /// premise. Return the trust node for the proof consumer.
    pub fn explainPropagation(&self, lit: SatLiteral, explanation: &mut SatClause) -> TrustNode {
        let cnf = self.getCnfStream();
        let literal = cnf.getNode(&lit);
        let trust = self.theoryEngine().getExplanation(&literal);
        Assert!(trust.getKind() == TrustNodeKind::PROP_EXP && trust.getProven()[1] == literal);
        Assert!(!self.base.env().isTheoryProofProducing() || trust.getGenerator().is_some());
        let premises = trust.getNode();
        explanation.push(lit);
        if premises.getKind() == Kind::AND {
            explanation.extend(premises.begin().map(|n| !cnf.getLiteral(n)));
        } else {
            explanation.push(!cnf.getLiteral(&premises));
        }
        trust
    }

    pub fn enqueueTheoryLiteral(&self, lit: &SatLiteral) {
        // Only the zero-level learner consumes the additional level in cvc5's queue.
        let literal = self.getCnfStream().getNode(lit);
        self.d_queue.push(&Node::from(&literal));
    }

    pub fn getNextDecisionRequest(
        &self,
        requirePhase: &mut bool,
        stopSearch: &mut bool,
    ) -> SatLiteral {
        *stopSearch = false;
        let requested = self.theoryEngine().getNextDecisionRequest();
        *requirePhase = !requested.isNull();
        if *requirePhase {
            self.getCnfStream().getLiteral(&requested)
        } else {
            self.getDecisionEngine().getNext(stopSearch)
        }
    }

    pub fn theoryNeedCheck(&self) -> bool {
        self.d_activatedSkDefs.get() || self.theoryEngine().needCheck()
    }

    pub fn notifyRestart(&self) {
        // PropEngine::spendResource
        self.base
            .env()
            .getResourceManager()
            .spendResource(Resource::RestartStep);
        self.theoryEngine().notifyRestart();
    }

    /// cvc5 also stops when the zero-level learner, not yet ported, finds
    /// that the search should stop.
    pub fn isDecisionEngineDone(&self) -> bool {
        self.getDecisionEngine().isDone()
    }

    pub fn getCnfStream(&self) -> Rc<CnfStream> {
        self.d_cnfStream
            .get()
            .and_then(Weak::upgrade)
            .expect("TheoryProxy requires its initialized CNF stream")
    }

    pub fn getSkolems(&self, node: &TNode, skAsserts: &mut Vec<Node>, sks: &mut Vec<Node>) {
        let skdm = self.skolemDefManager();
        let mut skolems = HashSet::default();
        skdm.getSkolems(node, &mut skolems, false);
        for skolem in skolems {
            skAsserts.push(Node::from(&skdm.getDefinitionForSkolem(&skolem)));
            sks.push(skolem);
        }
    }

    pub fn notifyBacktrack(&self) {
        self.d_prr.notifyBacktrack();
    }

    pub fn getDecisionEngine(&self) -> &Rc<dyn DecisionEngine> {
        self.d_decisionEngine
            .get()
            .expect("TheoryProxy::finishInit must set the decision engine")
    }

    fn theoryEngine(&self) -> Rc<dyn TheoryEngine> {
        self.d_theoryEngine
            .upgrade()
            .expect("the theory engine must outlive the theory proxy")
    }

    fn skolemDefManager(&self) -> Rc<SkolemDefManager> {
        self.d_skdm
            .upgrade()
            .expect("the skolem definition manager must outlive the theory proxy")
    }
}

impl Registrar for TheoryProxy {
    fn notifySatLiteral(&self, n: &Node) {
        self.d_prr.notifySatLiteral(n);
    }
}
