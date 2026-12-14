//! Port of src/prop/theory_proxy.{h,cpp}. Connects the CNF stream, decision
//! engine and theory callbacks.
//!
//! eikon: safe mode leaves out the deep restart (`--deep-restart`), the
//! partition generator (`--compute-partitions`) and lemma inprocessing
//! (`--lemma-inprocess`), whose options are expert. So the zero-level
//! learner is made only for `-o learned-lits` and
//! `--produce-learned-literals`, and it never asks the search to stop:
//! `d_stopSearch`, which only the learner sets, and
//! `getLearnedZeroLevelLiteralsForRestart` are not ported, nor are
//! `inprocessLemma` and `d_lemip`. The notification of SAT clauses to
//! plugins (`notifySatClause`, with `d_inSolve`) is not ported yet. MiniSat
//! calls `getNode` only in traces, and spends its resources through the
//! resource manager itself, as `TheoryEngine::spendResource` does, so
//! neither is ported. The proxy points at the PropEngine that owns it with a
//! `Weak` (docs/porting.md, "Where Rust forces a difference").

use std::cell::{Cell, OnceCell};
use std::rc::{Rc, Weak};

use crate::base::ostream::endl;
use crate::context::cdqueue::CDQueue;
use crate::decision::decision_engine::{DecisionEngine, DecisionEngineEmpty};
use crate::decision::justification_strategy::JustificationStrategy;
use crate::expr::skolem_manager::SkolemManager;
use crate::include::cvc5::cvc5_types::modes::LearnedLitType;
use crate::options::base_options::OutputTag;
use crate::options::decision_options::DecisionMode;
use crate::proof::trust_node::{TrustNode, TrustNodeKind};
use crate::prop::cnf_stream::CnfStream;
use crate::prop::prop_engine::PropEngine;
use crate::prop::registrar::Registrar;
use crate::prop::sat_solver::{CDCLTSatSolver, SatSolver};
use crate::prop::sat_solver_types::{SatClause, SatLiteral, SatValue};
use crate::prop::skolem_def_manager::SkolemDefManager;
use crate::prop::theory_preregistrar::TheoryPreregistrar;
use crate::prop::zero_level_learner::ZeroLevelLearner;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::incomplete_id::IncompleteId;
use crate::theory::inference_id::InferenceId;
use crate::theory::skolem_lemma::SkolemLemma;
use crate::theory::theory::Effort;
use crate::theory::theory_engine::TheoryEngine;
use crate::theory::theory_preprocessor::TheoryPreprocessor;
use crate::util::hash::{HashMap, HashSet};
use crate::util::resource_manager::Resource;
use crate::{Assert, Kind, Node, TNode, stream};

pub struct TheoryProxy {
    base: EnvObj,
    /// The prop engine we are using.
    d_propEngine: Weak<PropEngine>,
    d_cnfStream: OnceCell<Weak<CnfStream>>,
    d_decisionEngine: OnceCell<Rc<dyn DecisionEngine>>,
    d_dmTrackActiveSkDefs: Cell<bool>,
    d_theoryEngine: Weak<dyn TheoryEngine>,
    /// Queue of asserted facts and their decision level.
    d_queue: CDQueue<(Node, i32)>,
    /// The theory preprocessor
    d_tpp: TheoryPreprocessor,
    d_skdm: Weak<SkolemDefManager>,
    /// The zero level learner
    d_zll: Option<ZeroLevelLearner>,
    d_prr: Rc<TheoryPreregistrar>,
    d_activatedSkDefs: Cell<bool>,
}

impl TheoryProxy {
    pub fn new(
        env: &Rc<Env>,
        propEngine: &Weak<PropEngine>,
        theoryEngine: &Rc<dyn TheoryEngine>,
        skdm: &Rc<SkolemDefManager>,
    ) -> Rc<Self> {
        let registrar: Rc<dyn Registrar> = theoryEngine.clone();
        let base = EnvObj::new(env);
        // The deep restart, partitions and lemma inprocessing, which also
        // track the zero level, are expert.
        let trackZeroLevel = base.isOutputOn(OutputTag::LEARNED_LITS)
            || base.options().borrow().smt().produceLearnedLiterals;
        let d_theoryEngine = Rc::downgrade(theoryEngine);
        let d_zll = trackZeroLevel.then(|| ZeroLevelLearner::new(env, &d_theoryEngine));
        Rc::new(Self {
            base,
            d_propEngine: propEngine.clone(),
            d_cnfStream: OnceCell::new(),
            d_decisionEngine: OnceCell::new(),
            d_dmTrackActiveSkDefs: Cell::new(false),
            d_queue: CDQueue::new(&env.getContext(), None, None),
            d_tpp: TheoryPreprocessor::new(env, &d_theoryEngine),
            d_theoryEngine,
            d_skdm: Rc::downgrade(skdm),
            d_zll,
            d_prr: TheoryPreregistrar::new(env, &registrar),
            d_activatedSkDefs: Cell::new(false),
        })
    }

    pub fn finishInit(&self, ss: &Rc<dyn CDCLTSatSolver>, cs: &Rc<CnfStream>) {
        let env = self.base.env();
        let mode = env.getOptions().borrow().decision().decisionMode;
        let engine: Rc<dyn DecisionEngine> = match mode {
            DecisionMode::INTERNAL => Rc::new(DecisionEngineEmpty::new(&env)),
            DecisionMode::JUSTIFICATION | DecisionMode::STOPONLY => {
                let ss: Rc<dyn SatSolver> = ss.clone();
                Rc::new(JustificationStrategy::new(&env, &ss, cs))
            }
        };
        assert!(self.d_decisionEngine.set(engine).is_ok());
        // Safe mode uses jh-skolem-rlv=assert. Its decision strategies
        // consider a definition only after the skolem becomes active.
        self.d_dmTrackActiveSkDefs
            .set(mode != DecisionMode::INTERNAL);
        assert!(self.d_cnfStream.set(Rc::downgrade(cs)).is_ok());
    }

    /// Presolve, which calls presolve for the modules managed by this class.
    pub fn presolve(&self) {
        self.getDecisionEngine().presolve();
        self.theoryEngine().presolve();
    }

    /// Postsolve, which calls postsolve for the modules managed by this
    /// class.
    pub fn postsolve(&self, result: SatValue) {
        self.theoryEngine().postsolve(result);
    }

    pub fn notifyTopLevelSubstitution(&self, lhs: &Node, rhs: &Node) {
        if let Some(zll) = &self.d_zll {
            zll.notifyTopLevelSubstitution(lhs, rhs);
        }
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
        // the zero-level learner needs to be notified of the input
        // assertions, to determine what is learnable
        if let Some(zll) = &self.d_zll {
            zll.notifyInputFormulas(assertions);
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
            let (assertion, alevel) = self.d_queue.front().clone();
            self.d_queue.pop();
            if let Some(zll) = &self.d_zll {
                zll.notifyAsserted(&assertion, alevel);
            }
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
        if self.base.isOutputOn(OutputTag::LEMMAS) {
            let out = self.base.output(OutputTag::LEMMAS);
            let out = &mut *out.borrow_mut();
            // use original form of the lemma here
            stream!(
                out,
                "(lemma ",
                SkolemManager::getOriginalForm(&trust.getProven()),
                " :source ",
                InferenceId::EXPLAINED_PROPAGATION,
                ")",
                endl
            );
        }
        // notify the prop engine of the explanation, which is only relevant
        // if we are proof producing for the purposes of storing the CNF of
        // the explanation.
        self.propEngine().notifyExplainedPropagation(&trust);
        let premises = trust.getNode();
        explanation.push(lit);
        if premises.getKind() == Kind::AND {
            explanation.extend(premises.begin().map(|n| !cnf.getLiteral(n)));
        } else {
            explanation.push(!cnf.getLiteral(&premises));
        }
        trust
    }

    /// Notify that the SAT solver inserted a clause below the current
    /// assertion level. Only CaDiCaL calls this.
    pub fn notifyClauseInsertedAtLevel(&self, clauseNode: &Node, assertionLevel: u32) {
        self.propEngine()
            .notifyClauseInsertedAtLevel(clauseNode, assertionLevel);
    }

    pub fn enqueueTheoryLiteral(&self, lit: &SatLiteral) {
        let literalNode = self.getCnfStream().getNode(lit);
        Assert!(!literalNode.isNull());
        // cvc5 takes the SAT context level minus 1 for the global push. A
        // user push pushes the SAT context too, and each push of the user
        // context comes with one of the SAT context, so the difference is
        // the decision level ("The zero-level learner learns nothing after a
        // user push", docs/cvc5-changes.md).
        let alevel =
            self.base.context().getLevel() as i32 - self.base.userContext().getLevel() as i32;
        self.d_queue.push(&(Node::from(&literalNode), alevel));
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

    /// Is the model unsound?
    pub fn isModelUnsound(&self) -> bool {
        self.theoryEngine().isModelUnsound()
    }

    /// Is the refutation unsound?
    pub fn isRefutationUnsound(&self) -> bool {
        self.theoryEngine().isRefutationUnsound()
    }

    /// Get model unsound identifier
    pub fn getModelUnsoundId(&self) -> IncompleteId {
        self.theoryEngine().getModelUnsoundId()
    }

    /// Get refutation unsound identifier
    pub fn getRefutationUnsoundId(&self) -> IncompleteId {
        self.theoryEngine().getRefutationUnsoundId()
    }

    pub fn notifyRestart(&self) {
        self.propEngine().spendResource(Resource::RestartStep);
        self.theoryEngine().notifyRestart();
    }

    /// cvc5 also stops when the zero-level learner requests a deep restart,
    /// which safe mode never does.
    pub fn isDecisionEngineDone(&self) -> bool {
        self.getDecisionEngine().isDone()
    }

    pub fn getCnfStream(&self) -> Rc<CnfStream> {
        self.d_cnfStream
            .get()
            .and_then(Weak::upgrade)
            .expect("TheoryProxy requires its initialized CNF stream")
    }

    /// Call the preprocessor on node, return trust node corresponding to the
    /// rewrite.
    pub fn preprocessLemma(&self, trn: &TrustNode, newLemmas: &mut Vec<SkolemLemma>) -> TrustNode {
        self.d_tpp.preprocessLemma(trn, newLemmas)
    }

    /// Call the preprocessor on node, return trust node corresponding to the
    /// rewrite.
    pub fn preprocess(&self, node: &TNode, newLemmas: &mut Vec<SkolemLemma>) -> TrustNode {
        self.d_tpp.preprocess(node, newLemmas)
    }

    /// Remove ITEs from the node.
    pub fn removeItes(&self, node: &TNode, newLemmas: &mut Vec<SkolemLemma>) -> TrustNode {
        let rtf = self.d_tpp.getRemoveTermFormulas();
        rtf.run(node, newLemmas, Some(true))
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

    pub fn getLearnedZeroLevelLiterals(&self, ltype: LearnedLitType) -> Vec<Node> {
        if let Some(zll) = &self.d_zll {
            return zll.getLearnedZeroLevelLiterals(ltype);
        }
        Vec::new()
    }

    pub fn getLiteralType(&self, lit: &Node) -> LearnedLitType {
        if let Some(zll) = &self.d_zll {
            return zll.computeLearnedLiteralType(lit);
        }
        LearnedLitType::UNKNOWN
    }

    pub fn getDecisionEngine(&self) -> &Rc<dyn DecisionEngine> {
        self.d_decisionEngine
            .get()
            .expect("TheoryProxy::finishInit must set the decision engine")
    }

    fn propEngine(&self) -> Rc<PropEngine> {
        self.d_propEngine
            .upgrade()
            .expect("the prop engine must outlive its theory proxy")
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
