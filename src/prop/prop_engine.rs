//! Port of src/prop/prop_engine.{h,cpp}, the propositional engine: it
//! clausifies assertions and lemmas into the SAT solver and runs the CDCL(T)
//! search.
//!
//! eikon: left out with what safe mode excludes are the annotation of
//! theory lemmas (`--proof-annotate-theory-lemmas`, expert, with
//! `d_annotTheoryLemmaPg`), lemma inprocessing (`--lemma-inprocess`), the
//! proof logger (`--proof-log`; PropEngine makes the proof manager only for
//! SAT proofs), `getPropDecisions`, `getPropOrderHeap` and
//! `getLearnedZeroLevelLiteralsForRestart`, which only the partition
//! generator and the deep restart call (both expert). `d_assertionList`,
//! which nothing reads, is not ported; `printSatisfyingAssignment` only
//! traces. The engine is made in an `Rc`, which its theory proxy points back
//! at with a `Weak` (docs/porting.md, "Where Rust forces a difference").
//! Its members are dropped in declaration order: the prop layer has not
//! been audited for libc++'s order of destruction yet (docs/porting.md,
//! "Order of destruction"), which cvc5's destructor makes the CNF stream,
//! the SAT solver and the theory proxy, then the members in reverse.

use std::cell::Cell;
use std::rc::{Rc, Weak};

use crate::base::ostream::endl;
use crate::context::cdhashset::CDHashSet;
use crate::context::cdlist::CDList;
use crate::expr::skolem_manager::SkolemManager;
use crate::include::cvc5::cvc5_types::UnknownExplanation;
use crate::include::cvc5::cvc5_types::modes::{LearnedLitType, ProofComponent};
use crate::options::base_options::OutputTag;
use crate::options::proof_options::ProofCheckMode;
use crate::options::smt_options::UnsatCoresMode;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::Pf;
use crate::proof::proof_node_algorithm::getFreeAssumptions;
use crate::proof::trust_id::TrustId;
use crate::proof::trust_node::{TrustNode, TrustNodeKind};
use crate::prop::cnf_stream::{CnfStream, FormulaLitPolicy};
use crate::prop::prop_proof_manager::PropPfManager;
use crate::prop::registrar::Registrar;
use crate::prop::sat_solver::{CDCLTSatSolver, SatSolver};
use crate::prop::sat_solver_factory::SatSolverFactory;
use crate::prop::sat_solver_types::{
    SAT_VALUE_FALSE, SAT_VALUE_TRUE, SAT_VALUE_UNKNOWN, SatLiteral, SatValue,
};
use crate::prop::skolem_def_manager::SkolemDefManager;
use crate::prop::theory_proxy::TheoryProxy;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::incomplete_id::IncompleteId;
use crate::theory::inference_id::InferenceId;
use crate::theory::lemma_property::{
    LemmaProperty, isLemmaPropertyLocal, isLemmaPropertyRemovable,
};
use crate::theory::skolem_lemma::SkolemLemma;
use crate::theory::theory_engine::TheoryEngine;
use crate::theory::theory_id::{THEORY_BUILTIN, TheoryId};
use crate::util::hash::HashMap;
use crate::util::resource_manager::Resource;
use crate::util::result::{Result, Status};
use crate::util::statistics_stats::IntStat;
use crate::{Assert, AssertEqual, Kind, Node, TNode, stream};

/// PropEngine is the abstraction of a Sat Solver, providing methods for
/// solving the SAT problem and conversion to CNF (via the CnfStream).
pub struct PropEngine {
    base: EnvObj,
    /// Indicates that the SAT solver is currently solving something and we
    /// should not mess with it's internal state.
    d_inCheckSat: Cell<bool>,
    /// The theory engine we will be using. cvc5 reads it only to make the
    /// theory proxy.
    #[allow(dead_code)]
    d_theoryEngine: Weak<dyn TheoryEngine>,
    /// The skolem definition manager. Owned here; the theory proxy points at
    /// it with a `Weak`.
    #[allow(dead_code)]
    d_skdm: Rc<SkolemDefManager>,
    /// The connection to the theory engine
    d_theoryProxy: Rc<TheoryProxy>,
    /// The SAT solver proxy
    d_satSolver: Rc<dyn CDCLTSatSolver>,
    /// The CNF converter in use
    d_cnfStream: Rc<CnfStream>,
    /// A default proof generator for theory lemmas, which exists when proofs
    /// do.
    d_theoryLemmaPg: Option<Rc<CDProof>>,
    /// The proof manager for prop engine
    d_ppm: Option<Rc<PropPfManager>>,
    /// Whether we were just interrupted (or not)
    d_interrupted: Cell<bool>,
    /// Stores assumptions added via assertInternal() if assumption-based
    /// unsat cores are enabled.
    d_assumptions: CDList<Node>,
    /// Local lemmas, which are filtered as they are asserted
    d_localLemmas: CDHashSet<Node>,
    d_stats: Statistics,
}

/// Keeps a boolean flag scoped
struct ScopedBool<'a> {
    d_original: bool,
    d_reference: &'a Cell<bool>,
}

impl<'a> ScopedBool<'a> {
    fn new(reference: &'a Cell<bool>) -> Self {
        ScopedBool {
            d_original: reference.get(),
            d_reference: reference,
        }
    }
}

impl Drop for ScopedBool<'_> {
    fn drop(&mut self) {
        self.d_reference.set(self.d_original);
    }
}

impl PropEngine {
    /// Create a PropEngine with a particular decision and theory engine.
    pub fn new(env: &Rc<Env>, te: &Rc<dyn TheoryEngine>) -> Rc<PropEngine> {
        Rc::new_cyclic(|this: &Weak<PropEngine>| {
            let base = EnvObj::new(env);
            let userContext = base.userContext();
            let d_skdm = Rc::new(SkolemDefManager::new(&base.context(), &userContext));
            let d_theoryLemmaPg = env.getProofNodeManager().map(|pnm| {
                Rc::new(CDProof::new(
                    &pnm,
                    Some(&userContext),
                    "PropEngine::ThLemmaPg",
                    true,
                ))
            });
            let d_assumptions = CDList::new(&userContext, None, None);
            let d_localLemmas = CDHashSet::new(&userContext);
            let d_stats = Statistics::new(&base);
            // CNF stream, SAT solver and theory proxy required pointers to
            // each other, make the theory proxy first
            let d_theoryProxy = TheoryProxy::new(env, this, te, &d_skdm);
            let factory = SatSolverFactory::getFactory(base.options().borrow().prop().satSolver);
            let d_satSolver = factory(env, &env.getResourceManager(), &d_theoryProxy);
            // create CnfStream with new SAT solver
            let satSolver: Rc<dyn SatSolver> = d_satSolver.clone();
            let registrar: Rc<dyn Registrar> = d_theoryProxy.clone();
            let d_cnfStream = Rc::new(CnfStream::new(
                env,
                &satSolver,
                &registrar,
                &userContext,
                Some(FormulaLitPolicy::TRACK),
                Some("prop"),
            ));
            // connect theory proxy
            d_theoryProxy.finishInit(&d_satSolver, &d_cnfStream);
            // if producing SAT proofs. Note that the proof manager is not
            // needed if we are only producing preprocessing proofs.
            let d_ppm = env.isSatProofProducing().then(|| {
                let ppm = PropPfManager::new(env, &d_satSolver, &d_cnfStream);
                d_satSolver.attachProofManager(&ppm);
                ppm
            });
            PropEngine {
                d_inCheckSat: Cell::new(false),
                d_theoryEngine: Rc::downgrade(te),
                d_skdm,
                d_theoryProxy,
                d_satSolver,
                d_cnfStream,
                d_theoryLemmaPg,
                d_ppm,
                d_interrupted: Cell::new(false),
                d_assumptions,
                d_localLemmas,
                d_stats,
                base,
            }
        })
    }

    /// Finish initialize. Call this after construction just before we are
    /// ready to use this class. Should be called after
    /// TheoryEngine::finishInit. This method converts and asserts true and
    /// false into the CNF stream.
    pub fn finishInit(&self) {
        // Make sure that true/false are not free assumptions in the proof.
        if let Some(ppm) = &self.d_ppm {
            let nm = self.base.nodeManager();
            ppm.convertAndAssert(
                InferenceId::INPUT,
                &nm.mkConst(&true),
                false,
                false,
                true,
                None,
            );
            ppm.convertAndAssert(
                InferenceId::INPUT,
                &nm.mkConst(&false).notNode(),
                false,
                false,
                true,
                None,
            );
        }
    }

    /// Preprocess the given node. Return the REWRITE trust node corresponding
    /// to rewriting node. New lemmas and skolems are added to ppLemmas.
    ///
    /// @param node The assertion to preprocess,
    /// @param ppLemmas The lemmas to add to the set of assertions, which
    /// tracks their corresponding skolems,
    /// @return The (REWRITE) trust node corresponding to rewritten node via
    /// preprocessing.
    pub fn preprocess(&self, node: &TNode, ppLemmas: &mut Vec<SkolemLemma>) -> TrustNode {
        self.d_theoryProxy.preprocess(node, ppLemmas)
    }

    /// Remove term ITEs (and more generally, term formulas) from the given
    /// node. Return the REWRITE trust node corresponding to rewriting node.
    /// New lemmas and skolems are added to ppLemmas. This is equivalent to
    /// calling the method above, but where the theory-specific preprocessing
    /// of the node is not applied.
    pub fn removeItes(&self, node: &TNode, ppLemmas: &mut Vec<SkolemLemma>) -> TrustNode {
        self.d_theoryProxy.removeItes(node, ppLemmas)
    }

    /// Notify that lhs was substituted by rhs during preprocessing. This
    /// impacts the tracked learned literals and output traces.
    /// @param lhs The left-hand side of the substitution
    /// @param rhs The right-hand side of the substitution
    pub fn notifyTopLevelSubstitution(&self, lhs: &Node, rhs: &Node) {
        self.d_theoryProxy.notifyTopLevelSubstitution(lhs, rhs);
        if self.base.isOutputOn(OutputTag::SUBS) {
            let eq = SkolemManager::getOriginalForm(&lhs.eqNode(rhs));
            let out = self.base.output(OutputTag::SUBS);
            let out = &mut *out.borrow_mut();
            stream!(out, "(substitution ", eq, ")", endl);
        }
        AssertEqual!(lhs.getType(None), rhs.getType(None));
    }

    /// Converts the given formulas to CNF and assert the CNF to the SAT
    /// solver. These formulas are asserted permanently for the current
    /// context. Information about which assertions correspond to skolem
    /// definitions is contained in skolemMap.
    ///
    /// @param assertions the formulas to assert
    /// @param skolemMap a map which says which skolem (if any) each assertion
    /// corresponds to. For example, if (ite C (= k a) (= k b)) is the i^th
    /// assertion, then skolemMap may contain the entry { i -> k }.
    /// @param isAssumptions whether the formulas are assumptions of a
    /// check-sat-assuming call.
    pub fn assertInputFormulas(
        &self,
        assertions: &[Node],
        skolemMap: &mut HashMap<usize, Node>,
        isAssumptions: Option<bool>,
    ) {
        let isAssumptions = isAssumptions.unwrap_or(false);
        Assert!(!self.d_inCheckSat.get(), "Sat solver in solve()!");
        // cvc5 presolves the prop proof manager here, which only fetches the
        // proof logger.
        self.d_theoryProxy
            .notifyInputFormulas(assertions, skolemMap);
        let natomsPre = self.d_cnfStream.d_stats.d_numAtoms.get();
        for node in assertions {
            self.assertInternal(
                InferenceId::INPUT,
                &TNode::from(node),
                false,
                false,
                true,
                None,
                Some(isAssumptions),
            );
        }
        let natomsPost = self.d_cnfStream.d_stats.d_numAtoms.get();
        Assert!(natomsPost >= natomsPre);
        self.d_stats.d_numInputAtoms.add(natomsPost - natomsPre);
    }

    /// Converts the given formula to CNF and assert the CNF to the SAT
    /// solver. The formula can be removed by the SAT solver after
    /// backtracking lower than the (SAT and SMT) level at which it was
    /// asserted.
    ///
    /// @param id the inference id for the lemma
    /// @param trn the trust node storing the formula to assert
    /// @param p the properties of the lemma
    /// @param tid the theory id of the lemma
    pub fn assertLemma(
        &self,
        id: InferenceId,
        tlemma: &TrustNode,
        p: LemmaProperty,
        tid: TheoryId,
    ) {
        let removable = isLemmaPropertyRemovable(p);
        let local = isLemmaPropertyLocal(p);
        // Lemma inprocessing (expert) is off, so INPROCESS does nothing.

        // call preprocessor
        let mut ppLemmas: Vec<SkolemLemma> = Vec::new();
        let tplemma = self.d_theoryProxy.preprocessLemma(tlemma, &mut ppLemmas);

        // do final checks on the lemmas we are about to send
        if self.base.env().isTheoryProofProducing()
            && self.base.options().borrow().proof().proofCheck == ProofCheckMode::EAGER
        {
            Assert!(tplemma.getGenerator().is_some());
            // ensure closed, make the proof node eagerly here to debug
            tplemma.debugCheckClosed(
                &self.base.options().borrow(),
                "te-proof-debug",
                "TheoryEngine::lemma",
                true,
            );
            for lem in &ppLemmas {
                Assert!(lem.d_lemma.getGenerator().is_some());
                lem.d_lemma.debugCheckClosed(
                    &self.base.options().borrow(),
                    "te-proof-debug",
                    "TheoryEngine::lemma_new",
                    true,
                );
            }
        }

        // now, assert the lemmas
        self.assertLemmasInternal(id, &tplemma, &ppLemmas, removable, local, tid);
    }

    /// Assert a trusted lemma: clausify it and pass it to the SAT solver,
    /// with a default proof generator if the SAT solver produces proofs but
    /// the theories do not.
    fn assertTrustedLemmaInternal(
        &self,
        id: InferenceId,
        trn: &TrustNode,
        removable: bool,
        local: bool,
        _tid: TheoryId,
    ) {
        let node = trn.getNode();
        if local {
            // if local, filter here
            if self.d_localLemmas.contains(&node) {
                return;
            }
            self.d_localLemmas.insert(&node);
        }
        if self.base.isOutputOn(OutputTag::LEMMAS) {
            let out = self.base.output(OutputTag::LEMMAS);
            let out = &mut *out.borrow_mut();
            // use original form of the lemma here
            stream!(
                out,
                "(lemma ",
                SkolemManager::getOriginalForm(&node),
                " :source ",
                id,
                ")",
                endl
            );
        }
        let negated = trn.getKind() == TrustNodeKind::CONFLICT;
        // should have a proof generator if the theory engine is proof
        // producing
        Assert!(!self.base.env().isTheoryProofProducing() || trn.getGenerator().is_some());
        let mut trn = trn.clone();
        if self.isProofEnabled() {
            let actualNode = if negated {
                node.notNode()
            } else {
                node.clone()
            };
            // if we are producing proofs for the SAT solver but not for
            // theory engine, then we need to prevent the lemma of being added
            // as an assumption (since the generator will be null). We use
            // the default proof generator for lemmas.
            let env = self.base.env();
            if env.isSatProofProducing()
                && !env.isTheoryProofProducing()
                && trn.getGenerator().is_none()
            {
                let pg = self
                    .d_theoryLemmaPg
                    .as_ref()
                    .expect("proofs come with a proof node manager");
                pg.addTrustedStep(
                    &actualNode,
                    TrustId::THEORY_LEMMA,
                    &[],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                let pg: Rc<dyn ProofGenerator> = pg.clone();
                trn = TrustNode::mkReplaceGenTrustNode(&trn, Some(&pg));
            }
        }
        self.assertInternal(
            id,
            &TNode::from(&node),
            negated,
            removable,
            false,
            trn.getGenerator().as_ref(),
            None,
        );
    }

    /// Assert node as a formula to the CNF stream
    /// @param id The inference id of the lemma, or INPUT
    /// @param node The formula to assert
    /// @param negated Whether to assert the negation of node
    /// @param removable Whether the formula is removable
    /// @param input Whether the formula came from the input
    /// @param pg Pointer to a proof generator that can provide a proof of
    /// node (or its negation if negated is true).
    /// @param isAssumption Whether the formula is an assumption of a
    /// check-sat-assuming call.
    #[allow(clippy::too_many_arguments)]
    fn assertInternal(
        &self,
        id: InferenceId,
        node: &TNode,
        negated: bool,
        removable: bool,
        input: bool,
        pg: Option<&Rc<dyn ProofGenerator>>,
        isAssumption: Option<bool>,
    ) {
        let isAssumption = isAssumption.unwrap_or(false);
        // Whether to pass the formula as an assumption to the SAT solver,
        // which is the case for input formulas when unsat cores are
        // assumption-based. If we only require unsat assumptions (i.e.,
        // unsat cores are not produced), this is restricted to the
        // assumptions of the current check-sat-assuming call; all other
        // input formulas are asserted as ordinary clauses.
        let useAssumption = {
            let options = self.base.options();
            let options = options.borrow();
            input
                && options.smt().unsatCoresMode == UnsatCoresMode::ASSUMPTIONS
                && (isAssumption || options.smt().produceUnsatCores)
        };
        let mut addAssumption = false;
        if let Some(ppm) = &self.d_ppm {
            if useAssumption {
                // use the proof CNF stream to ensure the literal
                ppm.ensureLiteral(node, input);
                addAssumption = true;
            } else {
                ppm.convertAndAssert(id, node, negated, removable, input, pg);
            }
        } else if useAssumption {
            self.d_cnfStream.ensureLiteral(node);
            addAssumption = true;
        } else {
            self.d_cnfStream.convertAndAssert(node, removable, negated);
        }
        if addAssumption {
            if negated {
                self.d_assumptions.push_back(&node.notNode());
            } else {
                self.d_assumptions.push_back(&Node::from(node));
            }
        }
    }

    /// Assert lemmas internal, where trn is a trust node corresponding to a
    /// formula to assert to the CNF stream, ppLemmas are the skolem
    /// definitions obtained from preprocessing it, and removable is whether
    /// the lemma is removable.
    fn assertLemmasInternal(
        &self,
        id: InferenceId,
        trn: &TrustNode,
        ppLemmas: &[SkolemLemma],
        removable: bool,
        local: bool,
        tid: TheoryId,
    ) {
        // notify skolem definitions first to ensure that the computation of
        // when a literal contains a skolem is accurate in the calls below.
        for lem in ppLemmas {
            self.d_theoryProxy
                .notifySkolemDefinition(&lem.getProven(), &TNode::from(&lem.d_skolem));
        }
        // Assert to the SAT solver first
        if !trn.isNull() {
            // cvc5 inprocesses the lemma here under --lemma-inprocess
            // (expert).
            self.assertTrustedLemmaInternal(id, trn, removable, local, tid);
        }
        for lem in ppLemmas {
            self.assertTrustedLemmaInternal(
                InferenceId::THEORY_PP_SKOLEM_LEM,
                &lem.d_lemma,
                removable,
                local,
                tid,
            );
        }
        // Note that this order is important for theories that send lemmas
        // during preregistration, as it impacts the order in which lemmas are
        // processed by default by the decision engine. In particular, sending
        // to the SAT solver first means that lemmas sent during
        // preregistration in response to the current lemma are processed
        // after that lemma. This makes a difference e.g. for string reduction
        // lemmas, where preregistration lemmas are introduced for skolems
        // that appear in reductions. Moving the above block after the one
        // below has mixed performance on SMT-LIB strings logics.

        // also add to the decision engine, where notice we don't need proofs
        if !trn.isNull() {
            // notify the theory proxy of the lemma
            self.d_theoryProxy
                .notifyAssertion(&TNode::from(&trn.getProven()), None, local);
        }
        for lem in ppLemmas {
            self.d_theoryProxy.notifyAssertion(
                &TNode::from(&lem.getProven()),
                Some(&TNode::from(&lem.d_skolem)),
                local,
            );
        }
    }

    /// This is called when a theory propagation was explained. It is used
    /// to track the proof of the explanation.
    pub fn notifyExplainedPropagation(&self, texp: &TrustNode) {
        if let Some(ppm) = &self.d_ppm {
            ppm.notifyExplainedPropagation(texp);
        }
    }

    /// Notify that the SAT solver inserted a clause below the current
    /// assertion level. Only CaDiCaL calls this.
    pub fn notifyClauseInsertedAtLevel(&self, clauseNode: &Node, assertionLevel: u32) {
        if let Some(ppm) = &self.d_ppm {
            ppm.notifyClauseInsertedAtLevel(clauseNode, assertionLevel);
        }
    }

    /// If ever n is decided upon, it must be in the given phase.  This
    /// occurs *globally*, i.e., even if the literal is untranslated by user
    /// pop and retranslated, it keeps this phase.  The associated variable
    /// will _always_ be phase-locked.
    ///
    /// @param n the node in question; must have an associated SAT literal
    /// @param phase the phase to use
    pub fn preferPhase(&self, n: &TNode, phase: bool) {
        Assert!(n.getType(None).isBoolean());
        let lit = self.d_cnfStream.getLiteral(n);
        self.d_satSolver.preferPhase(if phase { lit } else { !lit });
    }

    /// Return whether lit has been decided on. A decision is a literal
    /// assigned by the SAT solver because of its decision heuristic, not by
    /// propagation.
    pub fn isDecision(&self, lit: &Node) -> bool {
        Assert!(self.isSatLiteral(&TNode::from(lit)));
        self.d_satSolver.isDecision(
            self.d_cnfStream
                .getLiteral(&TNode::from(lit))
                .getSatVariable(),
        )
    }

    /// Return whether lit has a fixed SAT assignment (i.e., implied by
    /// input assertions).
    pub fn isFixed(&self, lit: &TNode) -> bool {
        if self.isSatLiteral(lit) {
            return self
                .d_satSolver
                .isFixed(self.d_cnfStream.getLiteral(lit).getSatVariable());
        }
        false
    }

    /// Output the reason of incompleteness under `-o incomplete`.
    fn outputIncompleteReason(&self, uexp: UnknownExplanation, iid: Option<IncompleteId>) {
        let iid = iid.unwrap_or(IncompleteId::UNKNOWN);
        if self.base.isOutputOn(OutputTag::INCOMPLETE) {
            let out = self.base.output(OutputTag::INCOMPLETE);
            let out = &mut *out.borrow_mut();
            stream!(out, "(incomplete ", uexp);
            if iid != IncompleteId::UNKNOWN {
                stream!(out, " ", iid);
            }
            stream!(out, ")", endl);
        }
    }

    /// Checks the current context for satisfiability.
    pub fn checkSat(&self) -> Result {
        Assert!(!self.d_inCheckSat.get(), "Sat solver in solve()!");

        // Mark that we are in the checkSat
        let _scopedBool = ScopedBool::new(&self.d_inCheckSat);
        self.d_inCheckSat.set(true);

        if self.base.options().borrow().base().preprocessOnly {
            self.outputIncompleteReason(UnknownExplanation::REQUIRES_FULL_CHECK, None);
            return Result::new_unknown(
                Status::UNKNOWN,
                UnknownExplanation::REQUIRES_FULL_CHECK,
                None,
            );
        }

        // Note this currently ignores conflicts (a dangerous practice).
        self.d_theoryProxy.presolve();

        // add the assumptions
        let assumptions: Vec<SatLiteral> = self
            .d_assumptions
            .begin()
            .map(|node| self.d_cnfStream.getLiteral(&TNode::from(&*node)))
            .collect();

        // cvc5 logs the preprocessing here for the proof logger.

        // Reset the interrupted flag
        self.d_interrupted.set(false);

        // Check the problem
        let mut result = if assumptions.is_empty() {
            self.d_satSolver.solve()
        } else {
            self.d_satSolver.solve_assumptions(&assumptions)
        };

        let rm = self.base.resourceManager();
        let mut wasInterrupted = result == SAT_VALUE_UNKNOWN;
        // If a resource limit expires during a full theory check, the SAT
        // solver may still return SAT before observing its termination
        // callback. In that case, the candidate model may not have been fully
        // checked by the theories.
        if result == SAT_VALUE_TRUE && (self.d_interrupted.get() || rm.out()) {
            wasInterrupted = true;
            result = SAT_VALUE_UNKNOWN;
        }

        self.d_theoryProxy.postsolve(result);

        if wasInterrupted {
            let mut why = UnknownExplanation::INTERRUPTED;
            if rm.outOfTime() {
                why = UnknownExplanation::TIMEOUT;
            }
            if rm.outOfResources() {
                why = UnknownExplanation::RESOURCEOUT;
            }
            self.outputIncompleteReason(why, None);
            return Result::new_unknown(Status::UNKNOWN, why, None);
        }

        if result == SAT_VALUE_TRUE {
            if self.d_theoryProxy.isModelUnsound() {
                self.outputIncompleteReason(
                    UnknownExplanation::INCOMPLETE,
                    Some(self.d_theoryProxy.getModelUnsoundId()),
                );
                return Result::new_unknown(Status::UNKNOWN, UnknownExplanation::INCOMPLETE, None);
            }
        } else if self.d_theoryProxy.isRefutationUnsound() {
            self.outputIncompleteReason(
                UnknownExplanation::INCOMPLETE,
                Some(self.d_theoryProxy.getRefutationUnsoundId()),
            );
            return Result::new_unknown(Status::UNKNOWN, UnknownExplanation::INCOMPLETE, None);
        }

        // cvc5 hands the proof to the proof logger here.

        Result::new(
            if result == SAT_VALUE_TRUE {
                Status::SAT
            } else {
                Status::UNSAT
            },
            None,
        )
    }

    /// Get the value of a boolean variable.
    ///
    /// @return mkConst<true>, mkConst<false>, or Node::null() if
    /// unassigned.
    pub fn getValue(&self, node: &TNode) -> Node {
        Assert!(node.getType(None).isBoolean());
        Assert!(self.d_cnfStream.hasLiteral(node));

        let lit = self.d_cnfStream.getLiteral(node);

        let v = self.d_satSolver.value(lit);
        if v == SAT_VALUE_TRUE {
            self.base.nodeManager().mkConst(&true)
        } else if v == SAT_VALUE_FALSE {
            self.base.nodeManager().mkConst(&false)
        } else {
            Assert!(v == SAT_VALUE_UNKNOWN);
            Node::null()
        }
    }

    /// Return true if node has an associated SAT literal.
    pub fn isSatLiteral(&self, node: &TNode) -> bool {
        self.d_cnfStream.hasLiteral(node)
    }

    /// Check if the node has a value and return it if yes.
    pub fn hasValue(&self, node: &TNode, value: &mut bool) -> bool {
        Assert!(node.getType(None).isBoolean());
        Assert!(self.d_cnfStream.hasLiteral(node), "{:?}", node);

        let lit = self.d_cnfStream.getLiteral(node);

        let v = self.d_satSolver.value(lit);
        if v == SAT_VALUE_TRUE {
            *value = true;
            true
        } else if v == SAT_VALUE_FALSE {
            *value = false;
            true
        } else {
            Assert!(v == SAT_VALUE_UNKNOWN);
            false
        }
    }

    /// Returns the Boolean variables known to the SAT solver.
    pub fn getBooleanVariables(&self, outputVariables: &mut Vec<TNode>) {
        self.d_cnfStream.getBooleanVariables(outputVariables);
    }

    /// Ensure that the given node will have a designated SAT literal that is
    /// definitionally equal to it.  Note that theory preprocessing is applied
    /// to n. The node returned by this method can be subsequently queried
    /// via getSatValue().
    pub fn ensureLiteral(&self, n: &TNode) -> Node {
        // must preprocess
        let preprocessed = self.getPreprocessedTerm(n, None, None);
        if let Some(ppm) = &self.d_ppm {
            ppm.ensureLiteral(&TNode::from(&preprocessed), false);
        } else {
            self.d_cnfStream.ensureLiteral(&TNode::from(&preprocessed));
        }
        preprocessed
    }

    /// This returns the theory-preprocessed form of term n. The theory
    /// preprocessed form of a term t is one returned by
    /// TheoryPreprocess::preprocess (see theory/theory_preprocess.h). In
    /// particular, the returned term has syntax sugar symbols eliminated
    /// (e.g. div, mod, partial datatype selectors), has term formulas (e.g.
    /// term ITEs) replaced by Skolems, and has theory-specific preprocessing
    /// steps applied to it.
    ///
    /// With skAsserts and sks, this also returns the skolems introduced by
    /// preprocessing n, and recursively by preprocessing the definitions of
    /// those skolems, in sks, and their (preprocessed) definitions in
    /// skAsserts.
    pub fn getPreprocessedTerm(
        &self,
        n: &TNode,
        skAsserts: Option<&mut Vec<Node>>,
        sks: Option<&mut Vec<Node>>,
    ) -> Node {
        let (Some(skAsserts), Some(sks)) = (skAsserts, sks) else {
            // must preprocess
            let mut newLemmas: Vec<SkolemLemma> = Vec::new();
            let tpn = self.d_theoryProxy.preprocess(n, &mut newLemmas);
            // send lemmas corresponding to the skolems introduced by
            // preprocessing n
            let trnNull = TrustNode::null();
            self.assertLemmasInternal(
                InferenceId::THEORY_PP_SKOLEM_LEM,
                &trnNull,
                &newLemmas,
                false,
                false,
                THEORY_BUILTIN,
            );
            return if tpn.isNull() {
                Node::from(n)
            } else {
                tpn.getNode()
            };
        };
        // get the preprocessed form of the term
        let pn = self.getPreprocessedTerm(n, None, None);
        // initialize the set of skolems and assertions to process
        let mut toProcessAsserts: Vec<Node> = Vec::new();
        let mut toProcess: Vec<Node> = Vec::new();
        self.d_theoryProxy
            .getSkolems(&TNode::from(&pn), &mut toProcessAsserts, &mut toProcess);
        let mut index = 0;
        // until fixed point is reached
        while index < toProcess.len() {
            let ka = toProcessAsserts[index].clone();
            let k = toProcess[index].clone();
            index += 1;
            if sks.contains(&k) {
                // already added the skolem to the list
                continue;
            }
            // must preprocess lemmas as well
            let kap = self.getPreprocessedTerm(&TNode::from(&ka), None, None);
            skAsserts.push(kap.clone());
            sks.push(k);
            // get the skolems in the preprocessed form of the lemma ka
            self.d_theoryProxy.getSkolems(
                &TNode::from(&kap),
                &mut toProcessAsserts,
                &mut toProcess,
            );
        }
        // return the preprocessed term
        pn
    }

    /// Push the context level.
    pub fn push(&self) {
        Assert!(!self.d_inCheckSat.get(), "Sat solver in solve()!");
        self.d_satSolver.push();
    }

    /// Pop the context level.
    pub fn pop(&self) {
        Assert!(!self.d_inCheckSat.get(), "Sat solver in solve()!");
        self.d_satSolver.pop();
    }

    /// Reset the SAT solver's trail: return it to the root level, as MiniSat
    /// leaves the trail of the last search until then.
    pub fn resetTrail(&self) {
        self.d_satSolver.resetTrail();
    }

    /// Get the assertion level of the SAT solver.
    pub fn getAssertionLevel(&self) -> u32 {
        self.d_satSolver.getAssertionLevel()
    }

    /// Return true if we are currently searching (either in this or another
    /// thread).
    pub fn isRunning(&self) -> bool {
        self.d_inCheckSat.get()
    }

    /// Interrupt a running solver (cause a timeout).
    ///
    /// Can potentially throw a ModalException.
    pub fn interrupt(&self) {
        if !self.d_inCheckSat.get() {
            return;
        }

        self.d_interrupted.set(true);
        self.d_satSolver.interrupt();
    }

    /// Informs the ResourceManager that a resource has been spent.  If out of
    /// resources, can throw an UnsafeInterruptException exception.
    pub fn spendResource(&self, r: Resource) {
        self.base.env().getResourceManager().spendResource(r);
    }

    /// For debugging.  Return true if "expl" is a well-formed explanation
    /// for "node," meaning:
    ///
    /// 1. expl is either a SAT literal or an AND of SAT literals
    ///    currently assigned true;
    /// 2. node is assigned true;
    /// 3. node does not appear in expl; and
    /// 4. node was assigned after all of the literals in expl
    pub fn properExplanation(&self, node: &TNode, expl: &TNode) -> bool {
        if !self.d_cnfStream.hasLiteral(node) {
            return false;
        }

        let nodeLit = self.d_cnfStream.getLiteral(node);

        for i in expl.begin_kind(Kind::AND) {
            if !self.d_cnfStream.hasLiteral(i) {
                return false;
            }

            let iLit = self.d_cnfStream.getLiteral(i);

            if iLit == nodeLit {
                return false;
            }
        }

        true
    }

    /// Checks that the proof is closed w.r.t. asserted formulas to this
    /// engine as well as to the given assertions.
    pub fn checkProof(&self, assertions: &[Node]) {
        if !self.base.env().isSatProofProducing() {
            return;
        }
        self.ppm().checkProof(assertions);
    }

    /// Return the prop engine proof. This should be called only when proofs
    /// are enabled. Returns a proof of false whose free assumptions are the
    /// preprocessed assertions.
    ///
    /// @param connectCnf If this flag is false, then all clausified
    /// preprocessed assertion and theory lemmas are free assumptions in the
    /// returned proof instead of being connected to their proofs.
    pub fn getProof(&self, connectCnf: Option<bool>) -> Option<Pf> {
        if !self.base.env().isSatProofProducing() {
            return None;
        }
        Some(self.ppm().getProof(connectCnf.unwrap_or(true)))
    }

    /// Get the proof leaves of the given component.
    pub fn getProofLeaves(&self, pc: ProofComponent) -> Vec<Pf> {
        self.ppm().getProofLeaves(pc)
    }

    /// Is proof enabled?
    pub fn isProofEnabled(&self) -> bool {
        self.d_ppm.is_some()
    }

    /// Retrieve unsat core from SAT solver for assumption-based unsat cores.
    pub fn getUnsatCore(&self, core: &mut Vec<Node>) {
        let mode = self.base.options().borrow().smt().unsatCoresMode;
        if mode == UnsatCoresMode::ASSUMPTIONS {
            let mut unsat_assumptions: Vec<SatLiteral> = Vec::new();
            self.d_satSolver.getUnsatAssumptions(&mut unsat_assumptions);
            for lit in &unsat_assumptions {
                core.push(Node::from(&self.d_cnfStream.getNode(lit)));
            }
        } else {
            // otherwise, it is just the free assumptions of the proof. Note
            // that we need to connect the SAT proof to the CNF proof becuase
            // we need the preprocessed input as leaves, not the clauses
            // derived from them.
            let pfn = self
                .getProof(None)
                .expect("an unsat core from the proof needs SAT proofs");
            getFreeAssumptions(&pfn, core);
        }
    }

    /// Return the lemmas used in the refutation of the last check-sat call.
    pub fn getUnsatCoreLemmas(&self) -> Vec<Node> {
        Assert!(self.base.env().isSatProofProducing());
        let ppm = self.ppm();
        let lems = ppm.getUnsatCoreLemmas();
        if self.base.isOutputOn(OutputTag::UNSAT_CORE_LEMMAS) {
            let out = self.base.output(OutputTag::UNSAT_CORE_LEMMAS);
            let out = &mut *out.borrow_mut();
            stream!(out, ";; unsat core lemmas start", endl);
            for lem in &lems {
                stream!(
                    out,
                    "(unsat-core-lemma ",
                    SkolemManager::getOriginalForm(lem)
                );
                let mut timestamp = 0;
                let id = ppm.getInferenceIdFor(lem, &mut timestamp);
                if id != InferenceId::NONE {
                    stream!(out, " :source ", id);
                }
                stream!(out, " :timestamp ", timestamp);
                stream!(out, ")", endl);
            }
            stream!(out, ";; unsat core lemmas end", endl);
        }
        lems
    }

    /// Get the zero-level assertions of the given type.
    pub fn getLearnedZeroLevelLiterals(&self, ltype: LearnedLitType) -> Vec<Node> {
        self.d_theoryProxy.getLearnedZeroLevelLiterals(ltype)
    }

    /// Get the learned literal type of lit.
    pub fn getLiteralType(&self, lit: &Node) -> LearnedLitType {
        self.d_theoryProxy.getLiteralType(lit)
    }

    fn ppm(&self) -> &Rc<PropPfManager> {
        self.d_ppm
            .as_ref()
            .expect("the prop proof manager exists with SAT proofs")
    }
}

struct Statistics {
    /// Number of atoms in the input formulas
    d_numInputAtoms: IntStat,
}

impl Statistics {
    fn new(base: &EnvObj) -> Self {
        Statistics {
            d_numInputAtoms: base
                .statisticsRegistry()
                .registerInt("prop::PropEngine::numInputAtoms", None),
        }
    }
}

/// The SAT value of a literal, for the white-box tests: what the SAT solver
/// assigns it now.
impl PropEngine {
    pub fn getSatValue(&self, lit: SatLiteral) -> SatValue {
        self.d_satSolver.value(lit)
    }

    /// The theory proxy, for white-box tests.
    pub fn getTheoryProxy(&self) -> &Rc<TheoryProxy> {
        &self.d_theoryProxy
    }

    /// The CNF stream, for white-box tests.
    pub fn getCnfStream(&self) -> &Rc<CnfStream> {
        &self.d_cnfStream
    }

    /// The SAT solver, for white-box tests.
    pub fn getSatSolver(&self) -> &Rc<dyn CDCLTSatSolver> {
        &self.d_satSolver
    }

    /// The prop proof manager, for white-box tests.
    pub fn getPropPfManager(&self) -> Option<&Rc<PropPfManager>> {
        self.d_ppm.as_ref()
    }
}
