//! Port of src/prop/prop_proof_manager.{h,cpp}.
//!
//! eikon: the proof logger is left out, as its option (`--proof-log`) is
//! expert. So are `presolve`, `logPreprocessing` and `postsolve`, which only
//! hand it proofs, and the PropEngine's assumptions, which only
//! `logPreprocessing` reads (so the constructor does not take them).
//! `d_cnfStream`, which cvc5 only passes to the proof CNF stream, is not
//! kept. The manager points at members of the PropEngine and
//! at its SAT solver with `Weak`s, and the proof CNF stream, which it owns,
//! points back at it (docs/porting.md, "Where Rust forces a difference").
//! Traces are not ported.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::ops::Deref;
use std::rc::{Rc, Weak};

use crate::context::cdhashmap::CDHashMap;
use crate::context::cdhashset::CDHashSet;
use crate::context::cdlist::CDList;
use crate::include::cvc5::cvc5_types::modes::ProofComponent;
use crate::options::base_options::OutputTag;
use crate::proof::lazy_proof::LazyCDProof;
use crate::proof::proof::CDProof;
use crate::proof::proof_ensure_closed::pfnEnsureClosedWrt;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::{Pf, ProofNode};
use crate::proof::proof_node_algorithm::getFreeAssumptions;
use crate::proof::theory_proof_step_buffer::TheoryProofStepBuffer;
use crate::proof::trust_id::TrustId;
use crate::proof::trust_node::TrustNode;
use crate::prop::cnf_stream::CnfStream;
use crate::prop::minisat::sat_proof_manager::SatProofManager;
use crate::prop::opt_clauses_manager::OptimizedClausesManager;
use crate::prop::proof_cnf_stream::ProofCnfStream;
use crate::prop::proof_post_processor::ProofPostprocess;
use crate::prop::sat_solver::CDCLTSatSolver;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::logic_exception::LogicException;
use crate::theory::inference_id::InferenceId;
use crate::util::resource_manager::Resource;
use crate::util::statistics_stats::{HistogramStat, IntStat};
use crate::{AlwaysAssert, Assert, Kind, Node, ProofRule, TNode, throw};

/// This class is responsible for managing the proof output of PropEngine,
/// both building and checking it.
///
/// The expected proof to be built is a refutation proof with preprocessed
/// assertions as free assumptions.
pub struct PropPfManager {
    base: EnvObj,
    /// A context-dependent map from connectCnf to the proof computed by
    /// getProof.
    d_propProofs: CDHashMap<bool, Option<Pf>>,
    /// Holds the proofs of the clauses added to the SAT solver, and of what
    /// they are derived from.
    d_proof: Rc<LazyCDProof>,
    /// The prop proof post-processor.
    d_pfpp: RefCell<ProofPostprocess>,
    /// The proof CNF stream.
    d_pfCnfStream: ProofCnfStream,
    /// The SAT solver.
    d_satSolver: Weak<dyn CDCLTSatSolver>,
    /// Assertions corresponding to the leaves of the prop engine's proof.
    ///
    /// These are kept in a context-dependent manner since the prop engine's
    /// proof is also kept in a context-dependent manner.
    d_assertions: CDList<Node>,
    /// Asserted clauses derived from the input
    d_inputClauses: CDHashSet<Node>,
    /// Asserted clauses derived from lemmas
    d_lemmaClauses: Rc<CDHashSet<Node>>,
    /// Map from levels to proof nodes of clauses inserted below their level.
    d_optClausesPfs: Rc<RefCell<BTreeMap<i32, Vec<Pf>>>>,
    /// Map from levels to lemma clauses inserted below their level.
    d_optLemmaClauseLevels: Rc<RefCell<BTreeMap<i32, Vec<Node>>>>,
    /// Manager for optimized propositional clauses, which reinserts the
    /// proofs above, and the lemma clauses, when the user context pops.
    #[allow(dead_code)]
    d_optClausesManager: Rc<OptimizedClausesManager>,
    /// Are we tracking inference identifiers?
    d_trackLemmaClauseIds: bool,
    /// Mapping lemma clauses to inference identifiers
    d_lemmaClauseIds: CDHashMap<Node, InferenceId>,
    /// Mapping lemma clauses to the timestamp at which they were sent
    d_lemmaClauseTimestamp: CDHashMap<Node, u64>,
    /// The current identifier
    d_currLemmaId: Cell<InferenceId>,
    /// The last explained propagation, which MiniSat's proof manager saves
    /// when MiniSat attaches it below the current assertion level.
    d_currPropagationProcessed: RefCell<Node>,
    /// MiniSat's proof manager, which it sets itself, as cvc5's does.
    pub(in crate::prop) d_satPm: RefCell<Option<Weak<SatProofManager>>>,
    /// Statistics for unsat core lemmas
    d_uclIds: HistogramStat<InferenceId>,
    d_uclSize: IntStat,
    d_numUcl: IntStat,
}

impl PropPfManager {
    pub fn new(env: &Rc<Env>, satSolver: &Rc<dyn CDCLTSatSolver>, cnf: &Rc<CnfStream>) -> Rc<Self> {
        let base = EnvObj::new(env);
        let userContext = base.userContext();
        let pnm = env
            .getProofNodeManager()
            .expect("PropPfManager requires a ProofNodeManager");
        // Since the ProofCnfStream performs no equality reasoning, there is
        // no need to automatically add symmetry steps. Note that it is
        // *safer* to forbid this, since adding symmetry steps when proof
        // nodes are being updated may inadvertently generate cyclic proofs.
        //
        // This can happen for example if the proof cnf stream has a generator
        // for (= a b), whose proof depends on symmetry applied to (= b a). It
        // does not have a generator for (= b a). However if asked for a proof
        // of the fact (= b a) (after having expanded the proof of (= a b)),
        // since it has no generator for (= b a), a proof (= b a) can be
        // generated via symmetry on the proof of (= a b). As a result, the
        // assumption (= b a) would be assigned a proof with assumption
        // (= b a). This breaks the invariant of the proof node manager of no
        // cyclic proofs if the ASSUMPTION proof node of both the assumption
        // (= b a) we are asking the proof for and the assumption (= b a) in
        // the proof of (= a b) are the same.
        let d_proof = Rc::new(LazyCDProof::new(
            &pnm,
            None,
            Some(&userContext),
            "ProofCnfStream::LazyCDProof",
            false,
            true,
        ));
        let d_lemmaClauses = Rc::new(CDHashSet::new(&userContext));
        let d_optClausesPfs = Rc::new(RefCell::new(BTreeMap::new()));
        let d_optLemmaClauseLevels = Rc::new(RefCell::new(BTreeMap::new()));
        let parentProof: Rc<dyn Deref<Target = CDProof>> = d_proof.clone();
        let d_optClausesManager =
            OptimizedClausesManager::new(&userContext, &parentProof, &d_optClausesPfs);
        let registry = base.statisticsRegistry();
        let ppm = Rc::new_cyclic(|this: &Weak<PropPfManager>| PropPfManager {
            d_propProofs: CDHashMap::new(&userContext),
            d_pfpp: RefCell::new(ProofPostprocess::new(env, &d_proof)),
            d_pfCnfStream: ProofCnfStream::new(env, cnf, this),
            d_proof,
            d_satSolver: Rc::downgrade(satSolver),
            d_assertions: CDList::new(&userContext, None, None),
            d_inputClauses: CDHashSet::new(&userContext),
            d_lemmaClauses,
            d_optClausesPfs,
            d_optLemmaClauseLevels,
            d_optClausesManager,
            d_trackLemmaClauseIds: base.isOutputOn(OutputTag::UNSAT_CORE_LEMMAS),
            d_lemmaClauseIds: CDHashMap::new(&userContext),
            d_lemmaClauseTimestamp: CDHashMap::new(&userContext),
            d_currLemmaId: Cell::new(InferenceId::NONE),
            d_currPropagationProcessed: RefCell::new(Node::null()),
            d_satPm: RefCell::new(None),
            d_uclIds: registry.registerHistogram("ppm::unsatCoreLemmaIds", None),
            d_uclSize: registry.registerInt("ppm::unsatCoreLemmaSize", None),
            d_numUcl: registry.registerInt("ppm::unsatCoreLemmaCalls", None),
            base,
        });
        // Add trivial assumption. This is so that we can check that the prop
        // engine's proof is closed, as the SAT solver's refutation proof may
        // use True as an assumption even when True is not given as an
        // assumption. An example is when a propagated literal has an empty
        // explanation (i.e., it is a valid literal), which leads to adding
        // True as its explanation, since for creating a learned clause we
        // need at least two literals.
        ppm.d_assertions
            .push_back(&ppm.base.nodeManager().mkConst(&true));
        // Lemma clauses whose proof we preserve across pops must be preserved
        // as lemma clauses as well, otherwise they would go missing from e.g.
        // the theory lemma proof component and the unsat core lemmas.
        ppm.d_optClausesManager
            .trackNodeHashSet(&ppm.d_lemmaClauses, &ppm.d_optLemmaClauseLevels);
        ppm
    }

    /// Ensure that the given node will have a designated SAT literal that is
    /// definitionally equal to it. The result of this function is that the
    /// Node can be queried via getSatValue(). Essentially, this is like a
    /// "convert-but-don't-assert" version of convertAndAssert().
    pub fn ensureLiteral(&self, n: &TNode, input: bool) {
        self.d_pfCnfStream.ensureLiteral(n, input);
    }

    /// Converts a formula into CNF into CNF and asserts the generated clauses
    /// into the underlying SAT solver of d_cnfStream. Every transformation
    /// the formula goes through is saved as a concluding proof step in
    /// d_proof.
    ///
    /// @param id the inference id of the lemma, or INPUT
    /// @param node formula to convert and assert
    /// @param negated whether we are asserting the node negated
    /// @param removable whether the SAT solver can choose to remove the
    /// clauses
    /// @param input whether the node is from the input
    /// @param pg a proof generator for node
    pub fn convertAndAssert(
        &self,
        id: InferenceId,
        node: &TNode,
        negated: bool,
        removable: bool,
        input: bool,
        pg: Option<&Rc<dyn ProofGenerator>>,
    ) {
        self.d_currLemmaId.set(id);
        self.d_pfCnfStream
            .convertAndAssert(node, negated, removable, input, pg);
        self.d_currLemmaId.set(InferenceId::NONE);
        // if input, register the assertion in the proof manager
        if input {
            self.d_assertions.push_back(&Node::from(node));
        }
    }

    /// Register assertion
    pub fn registerAssertion(&self, assertion: &Node) {
        self.d_assertions.push_back(assertion);
    }

    /// Checks that the prop engine proof is closed w.r.t. the given
    /// assertions and previously registered assertions in d_assertions.
    ///
    /// A common use of other assertions on top of the ones already
    /// registered on d_assertions is checking closedness w.r.t. preprocessed
    /// *and* input assertions. This is necessary if a prop engine's proof is
    /// modified externally (which can happen, for example, when connecting
    /// the prop engine's proof with the preprocessing proof) and these
    /// changes survive for a next check-sat call.
    pub fn checkProof(&self, assertions: &[Node]) {
        // Get the proof connected with the CNF proof. Note we must not
        // connect the CNF proof to the proof returned by getProof(false),
        // which is the SAT solver's proof itself, since that would update its
        // proof nodes in place. Those nodes may be saved by the SAT solver to
        // justify clauses that survive a pop, while the CNF proof may depend
        // on assertions of the current user level.
        let conflictProof = self.getProof(true);
        // check closedness w.r.t. d_assertions and the given assertions. We
        // use a local vector, since the given assertions are only relevant
        // for this check.
        let mut avec: Vec<Node> = self.d_assertions.begin().map(|a| a.clone()).collect();
        avec.extend(assertions.iter().cloned());
        pfnEnsureClosedWrt(
            &self.base.options().borrow(),
            Some(&conflictProof),
            &avec,
            "sat-proof",
            "PropPfManager::checkProof",
        );
    }

    /// Get the lemmas used in the refutation in the last check-sat call.
    /// They are the lemma clauses among the free assumptions of the SAT
    /// solver's proof.
    pub fn getUnsatCoreLemmas(&self) -> Vec<Node> {
        let mut usedLemmas = Vec::new();
        let allLemmas = self.getLemmaClauses();
        // compute the unsat core clauses, as below
        let ucc = self.getUnsatCoreClauses();
        // filter to only those corresponding to lemmas
        for lemma in &allLemmas {
            if ucc.contains(lemma) {
                usedLemmas.push(lemma.clone());
            }
        }
        if self.d_trackLemmaClauseIds {
            self.d_numUcl.inc();
            let mut timestamp = 0;
            for lemma in &usedLemmas {
                self.d_uclIds
                    .add(self.getInferenceIdFor(lemma, &mut timestamp));
                self.d_uclSize.inc();
            }
        }
        usedLemmas
    }

    /// Get inference id for a lemma, e.g. one that appears in the return of
    /// getUnsatCoreLemmas. Note that the inference id will be
    /// InferenceId::NONE if lem is not a lemma clause, or if lemma clause
    /// ids are not being tracked.
    pub fn getInferenceIdFor(&self, lem: &Node, timestamp: &mut u64) -> InferenceId {
        if let Some(it) = self.d_lemmaClauseIds.find(lem) {
            if let Some(itt) = self.d_lemmaClauseTimestamp.find(lem) {
                *timestamp = *itt.get();
            }
            return *it.get();
        }
        InferenceId::NONE
    }

    /// Get the unsat core clauses: the free assumptions of the SAT solver's
    /// proof, not connected to the CNF proof.
    fn getUnsatCoreClauses(&self) -> Vec<Node> {
        let mut uc = Vec::new();
        // if it has a proof
        let satPf = self.satSolver().getProof();
        // Note that we currently assume that the proof is the standard way of
        // communicating the unsat core of theory lemmas. If no proofs are
        // available, then a trust step (e.g. SAT_REFUTATION) with free
        // assumptions F1 ... Fn can be used to indicate that F1 ... Fn is the
        // unsat core
        let Some(satPf) = satPf else {
            throw!(LogicException::new(
                "ERROR: cannot get unsat core clauses when SAT solver is not proof producing."
                    .to_string()
            ));
        };
        // then, get the proof *without* connecting the CNF
        getFreeAssumptions(&satPf, &mut uc);
        uc
    }

    /// Get the proofs of the clauses of the given component that are leaves
    /// of the SAT solver's proof.
    pub fn getProofLeaves(&self, pc: ProofComponent) -> Vec<Pf> {
        Assert!(pc == ProofComponent::THEORY_LEMMAS || pc == ProofComponent::PREPROCESS);
        let pfs = if pc == ProofComponent::THEORY_LEMMAS {
            self.getLemmaClausesProofs()
        } else {
            self.getInputClausesProofs()
        };
        let satPf = self.getProof(false);
        let mut satLeaves = Vec::new();
        getFreeAssumptions(&satPf, &mut satLeaves);
        let mut usedPfs = Vec::new();
        for pf in pfs {
            let proven = pf.getResult();
            if satLeaves.contains(&proven) {
                usedPfs.push(pf);
            }
        }
        usedPfs
    }

    /// Generates the prop engine proof: a proof of false resulting from the
    /// connection of the refutation proof in d_satPM with the justification
    /// for its assumptions, which are retrieved from the CNF conversion
    /// proof, if connectCnf is true.
    ///
    /// The connection is done by running the proof post-processor
    /// d_pfpp over the proof of false provided by d_satPM.
    pub fn getProof(&self, connectCnf: bool) -> Pf {
        if let Some(it) = self.d_propProofs.find(&connectCnf) {
            return it.get().clone().expect("a stored proof");
        }
        // retrieve the SAT solver's refutation proof
        // take proof from SAT solver as is
        let conflictProof = self.satSolver().getProof();
        Assert!(conflictProof.is_some());
        let conflictProof = conflictProof.expect("the SAT solver's proof of false");
        if !connectCnf {
            self.d_propProofs
                .insert(&connectCnf, &Some(conflictProof.clone()));
            return conflictProof;
        }
        // Must clone, since we don't want to modify the original SAT proof,
        // whose proof nodes may be saved by the SAT solver and survive a pop.
        let conflictProof = ProofNode::clone(&conflictProof);
        // connect it with CNF proof
        self.d_pfpp.borrow_mut().process(&conflictProof);
        self.d_propProofs
            .insert(&connectCnf, &Some(conflictProof.clone()));
        conflictProof
    }

    /// Normalizes a clause node and registers it in the SAT proof manager.
    ///
    /// Normalization (factoring, reordering, double negation elimination)
    /// is done via the TheoryProofStepBuffer of this class, which will
    /// register the respective steps, if any. This normalization is
    /// necessary so that the resulting clauses of the clausification
    /// process are synchronized with the clauses used in the underlying SAT
    /// solver, which automatically performs the above normalizations on all
    /// added clauses.
    ///
    /// @param clauseNode The clause node to be normalized.
    /// @param input Whether the clause is an input clause.
    /// @param doNormalize Whether we should normalize the clause.
    /// @return The normalized clause node.
    pub fn normalizeAndRegister(&self, clauseNode: &Node, input: bool, doNormalize: bool) -> Node {
        let normClauseNode = if doNormalize {
            let psb = TheoryProofStepBuffer::new(None, None, None);
            let norm = psb.factorReorderElimDoubleNeg(clauseNode);
            // If the normalized clause already has a proof, e.g. if it is the
            // normalization of an assertion from an outer user level, we do
            // not add the normalization steps. Otherwise, a step may
            // overwrite in place an assumption of that proof (e.g. the outer
            // assertion itself), which is not restored when the current user
            // level is popped.
            if !self.d_proof.hasStep(&norm) {
                AlwaysAssert!(
                    self.d_proof
                        .addSteps(&psb, false, CDPOverwrite::ASSUME_ONLY)
                );
            }
            norm
        } else {
            clauseNode.clone()
        };
        if input {
            self.d_inputClauses.insert(&normClauseNode);
        } else {
            self.d_lemmaClauses.insert(&normClauseNode);
            if self.d_trackLemmaClauseIds {
                self.d_lemmaClauseIds
                    .insert(&normClauseNode, &self.d_currLemmaId.get());
                let currTimestamp = self
                    .base
                    .env()
                    .getResourceManager()
                    .getResource(Resource::TheoryFullCheckStep);
                self.d_lemmaClauseTimestamp
                    .insert(&normClauseNode, &currTimestamp);
            }
        }
        let satPm = self.d_satPm.borrow().as_ref().and_then(Weak::upgrade);
        if let Some(satPm) = satPm {
            satPm.registerSatAssumptions(std::slice::from_ref(&normClauseNode));
        }
        normClauseNode
    }

    /// Return the proof of the CNF conversion, and of the clauses derived
    /// from it.
    pub fn getCnfProof(&self) -> Rc<LazyCDProof> {
        self.d_proof.clone()
    }

    /// Retrieve the clauses derived from the input. Public for white-box
    /// tests.
    pub fn getInputClauses(&self) -> Vec<Node> {
        self.d_inputClauses.key_begin().iter().cloned().collect()
    }

    /// Retrieve the clauses derived from lemmas. Public for white-box tests.
    pub fn getLemmaClauses(&self) -> Vec<Node> {
        self.d_lemmaClauses.key_begin().iter().cloned().collect()
    }

    /// Retrieve the proofs for clauses derived from the input
    fn getInputClausesProofs(&self) -> Vec<Pf> {
        self.d_inputClauses
            .key_begin()
            .iter()
            .map(|a| self.d_proof.getProofFor(a))
            .collect()
    }

    /// Retrieve the proofs for clauses derived from lemmas
    fn getLemmaClausesProofs(&self) -> Vec<Pf> {
        self.d_lemmaClauses
            .key_begin()
            .iter()
            .map(|a| self.d_proof.getProofFor(a))
            .collect()
    }

    /// Notify that the propagation explained by trn was added to the SAT
    /// solver: register the clause of its explanation, with the steps that
    /// clausify it if the theories produce proofs.
    pub fn notifyExplainedPropagation(&self, trn: &TrustNode) {
        let proven = trn.getProven();
        // If we are not producing proofs in the theory engine there is no
        // need to keep track in d_proof of the clausification. We still need
        // however to let the SAT proof manager know that this clause is an
        // assumption.
        let generator = trn.getGenerator();
        let proofLogging = generator.is_some();
        if let Some(generator) = &generator {
            Assert!(
                generator
                    .getProofFor(&proven)
                    .is_some_and(|pf| pf.isClosed())
            );
            self.d_proof.addLazyStep_trusted(
                &proven,
                Some(generator),
                TrustId::NONE,
                true,
                "PropPfManager::notifyExplainedPropagation",
                false,
            );
        }
        // since the propagation is added directly to the SAT solver via
        // theoryProxy, do the transformation of the lemma E1 ^ ... ^ En => P
        // into CNF here
        let nm = self.base.nodeManager();
        let mut clauseImpliesElim = Node::null();
        if proofLogging {
            clauseImpliesElim = nm.mkNode(Kind::OR, (&proven[0].notNode(), &proven[1]));
            self.d_proof.addStep(
                &clauseImpliesElim,
                ProofRule::IMPLIES_ELIM,
                std::slice::from_ref(&proven),
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        // need to eliminate AND
        let clauseExp = if proven[0].getKind() == Kind::AND {
            let mut disjunctsAndNeg: Vec<Node> = vec![Node::from(&proven[0])];
            let mut disjunctsRes: Vec<Node> = Vec::new();
            for i in 0..proven[0].getNumChildren() {
                disjunctsAndNeg.push(proven[0][i].notNode());
                disjunctsRes.push(proven[0][i].notNode());
            }
            disjunctsRes.push(Node::from(&proven[1]));
            let clauseExp = nm.mkNode(Kind::OR, &disjunctsRes);
            if proofLogging {
                // add proof steps to convert into clause
                let clauseAndNeg = nm.mkNode(Kind::OR, &disjunctsAndNeg);
                self.d_proof.addStep(
                    &clauseAndNeg,
                    ProofRule::CNF_AND_NEG,
                    &[],
                    &[Node::from(&proven[0])],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                self.d_proof.addStep(
                    &clauseExp,
                    ProofRule::RESOLUTION,
                    &[clauseAndNeg, clauseImpliesElim],
                    &[nm.mkConst(&true), Node::from(&proven[0])],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            }
            clauseExp
        } else {
            nm.mkNode(Kind::OR, (&proven[0].notNode(), &proven[1]))
        };
        let processed = self.normalizeAndRegister(&clauseExp, false, true);
        *self.d_currPropagationProcessed.borrow_mut() = processed;
        // If we are not logging the clausification, we need to add the
        // clause, as *it will be saved in the SAT solver* (i.e., as
        // clauseExp), as closed step in the d_proof, so that there are no
        // non-input assumptions.
        if !proofLogging {
            self.d_proof.addTrustedStep(
                &clauseExp,
                TrustId::THEORY_LEMMA,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
    }

    /// Notify that the SAT solver inserted a clause at an assertion level
    /// below the current one, so that its proof, and the clause as a lemma
    /// clause, must survive a pop of the current user level. Only CaDiCaL
    /// calls this: MiniSat's SatProofManager does its own tracking.
    pub fn notifyClauseInsertedAtLevel(&self, clauseNode: &Node, assertionLevel: u32) {
        // The user context has a level pushed around everything that the SAT
        // solver is not notified of, hence the offset. Note we do not assert
        // the exact coupling (i.e. that the SAT solver's assertion level is
        // one below the user-context level): PropEngine::pop() runs before
        // userContext()->pop() (see ContextManager::doPendingPops), so that
        // equality is transiently false for the duration of a user pop.
        Assert!(assertionLevel < self.satSolver().getAssertionLevel());
        let userLevel = assertionLevel + 1;
        Assert!(userLevel < self.base.userContext().getLevel());
        // The proof must be materialized eagerly, since its justification
        // comes from the theory engine and from user-context-dependent steps
        // of d_proof, and may be gone (or different) by the time the user
        // context pops. It must also be cloned, so that later updates to
        // d_proof do not modify the saved proof.
        let clausePf = ProofNode::clone(&self.d_proof.getProofFor(clauseNode));
        Assert!(clausePf.getResult() == *clauseNode);
        if clausePf.getRule() == ProofRule::ASSUME {
            // We have no justification to preserve. This should not happen:
            // every clause the SAT solver receives during search was
            // registered via normalizeAndRegister first, under the very node
            // clauseNode is built to match. Note LazyCDProof::getProofFor
            // falls back to an assumption not only when there is no step at
            // all, but also when hasGenerator holds for the symmetric fact
            // while no generator applies to clauseNode itself.
            //
            // Saving an assumption here would be worse than saving nothing:
            // the clause would be restored into d_lemmaClauses on pop with an
            // open proof. So flag it in debug builds and otherwise fall back
            // to the pre-existing behavior of leaving the clause unjustified,
            // which the proof closedness checks report.
            Assert!(
                false,
                "PropPfManager::notifyClauseInsertedAtLevel: no proof to preserve for clause {:?}",
                clauseNode
            );
            return;
        }
        self.d_optClausesPfs
            .borrow_mut()
            .entry(userLevel as i32)
            .or_default()
            .push(clausePf);
        // Note we do not restore d_lemmaClauseIds/d_lemmaClauseTimestamp,
        // which are only populated for -o unsat-core-lemmas. A clause whose
        // level was optimized will then be reported with InferenceId::NONE
        // rather than being dropped, which getInferenceIdFor already handles.
        self.d_optLemmaClauseLevels
            .borrow_mut()
            .entry(userLevel as i32)
            .or_default()
            .push(clauseNode.clone());
    }

    /// Get the last explained propagation, which MiniSat saves when it
    /// attaches it below the current assertion level.
    pub fn getLastExplainedPropagation(&self) -> Node {
        self.d_currPropagationProcessed.borrow().clone()
    }

    /// Reset the tracker for the last explained propagation.
    pub fn resetLastExplainedPropagation(&self) {
        *self.d_currPropagationProcessed.borrow_mut() = Node::null();
    }

    fn satSolver(&self) -> Rc<dyn CDCLTSatSolver> {
        self.d_satSolver
            .upgrade()
            .expect("the SAT solver must outlive the prop proof manager")
    }
}
