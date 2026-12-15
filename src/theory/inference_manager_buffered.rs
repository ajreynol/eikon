//! Port of src/theory/inference_manager_buffered.{h,cpp}.
//!
//! InferenceManagerBuffered derives from TheoryInferenceManager, and its
//! methods call virtual methods that the classes derived from it override
//! (`addPendingLemma` calls `hasCachedLemma`, and `doPendingLemmas` sends
//! lemmas through `trustedLemma`, which calls `cacheLemma`). So it is a trait
//! of its name over TheoryInferenceManager, with its members in
//! `InferenceManagerBuffered_data`, as DecisionStrategyFmf is over
//! DecisionStrategy; its override of `notifyInConflict` is the function
//! `InferenceManagerBuffered_notifyInConflict`, which the classes derived
//! from it call (docs/porting.md, "Conventions decided by an agent").
//!
//! The pending inferences are shared (`Rc`) rather than owned by the
//! vectors: an inference is processed while the vector holding it may grow
//! or be cleared.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::proof::proof_generator::ProofGenerator;
use crate::smt::env::Env;
use crate::theory::inference_id::InferenceId;
use crate::theory::lemma_property::LemmaProperty;
use crate::theory::theory::Theory;
use crate::theory::theory_inference::{
    SimpleTheoryInternalFact, SimpleTheoryLemma, TheoryInference,
};
use crate::theory::theory_inference_manager::{
    TheoryInferenceManager, TheoryInferenceManager_data,
};
use crate::theory::theory_state::TheoryState;
use crate::{Assert, Kind, Node, TNode};

/// The buffered inference manager.  This class implements standard methods
/// for buffering facts, lemmas and phase requirements.
pub trait InferenceManagerBuffered: TheoryInferenceManager {
    fn InferenceManagerBuffered_data(&self) -> &InferenceManagerBuffered_data;

    /// Do we have a pending fact or lemma?
    fn hasPending(&self) -> bool {
        self.hasPendingFact() || self.hasPendingLemma()
    }

    /// Do we have a pending fact to add as an internal fact to the equality
    /// engine?
    fn hasPendingFact(&self) -> bool {
        !self
            .InferenceManagerBuffered_data()
            .d_pendingFact
            .borrow()
            .is_empty()
    }

    /// Do we have a pending lemma to send on the output channel?
    fn hasPendingLemma(&self) -> bool {
        !self
            .InferenceManagerBuffered_data()
            .d_pendingLem
            .borrow()
            .is_empty()
    }

    /// Add pending lemma lem with property p, with proof generator pg. If
    /// non-null, pg must be able to provide a proof for lem for the remainder
    /// of the user context. Pending lemmas are sent to the output channel
    /// using doPendingLemmas.
    ///
    /// @param lem The lemma to send
    /// @param id The identifier of the inference
    /// @param p The property of the lemma
    /// @param pg The proof generator which can provide a proof for lem
    /// @param checkCache Whether we want to check that the lemma is already
    /// in the cache.
    /// @return true if the lemma was added to the list of pending lemmas and
    /// false if the lemma is already cached.
    fn addPendingLemma(
        &self,
        lem: &Node,
        id: InferenceId,
        p: Option<LemmaProperty>,
        pg: Option<&Rc<dyn ProofGenerator>>,
        checkCache: Option<bool>,
    ) -> bool {
        let p = p.unwrap_or(LemmaProperty::NONE);
        if checkCache.unwrap_or(true) {
            // check if it is unique up to rewriting
            let lemr = self.TheoryInferenceManager_data().base.rewrite(lem);
            if self.hasCachedLemma(&TNode::from(&lemr), p) {
                return false;
            }
        }
        // make the simple theory lemma
        self.InferenceManagerBuffered_data()
            .d_pendingLem
            .borrow_mut()
            .push(Rc::new(SimpleTheoryLemma::new(id, lem, p, pg)));
        true
    }

    /// Add pending lemma, where lemma can be a (derived) class of the
    /// theory inference base class.
    fn addPendingLemma_inference(&self, lemma: Rc<dyn TheoryInference>) {
        self.InferenceManagerBuffered_data()
            .d_pendingLem
            .borrow_mut()
            .push(lemma);
    }

    /// Add pending fact, which adds a fact on the pending fact queue. It must
    /// be the case that:
    /// (1) exp => conc is valid,
    /// (2) exp is a literal (or conjunction of literals) that holds in the
    /// equality engine of the theory.
    ///
    /// Pending facts are sent to the equality engine of this class using
    /// doPendingFacts.
    /// @param conc The conclustion
    /// @param id The identifier of the inference
    /// @param exp The explanation in the equality engine of the theory
    /// @param pg The proof generator which can provide a proof for conc
    fn addPendingFact(
        &self,
        conc: &Node,
        id: InferenceId,
        exp: &Node,
        pg: Option<&Rc<dyn ProofGenerator>>,
    ) {
        // make a simple theory internal fact
        Assert!(conc.getKind() != Kind::AND && conc.getKind() != Kind::OR);
        self.InferenceManagerBuffered_data()
            .d_pendingFact
            .borrow_mut()
            .push(Rc::new(SimpleTheoryInternalFact::new(id, conc, exp, pg)));
    }

    /// Add pending fact, where fact can be a (derived) class of the
    /// theory inference base class.
    fn addPendingFact_inference(&self, fact: Rc<dyn TheoryInference>) {
        self.InferenceManagerBuffered_data()
            .d_pendingFact
            .borrow_mut()
            .push(fact);
    }

    /// Add pending phase requirement
    ///
    /// This method is called to indicate this class should send a phase
    /// requirement request to the output channel for literal lit to be
    /// decided with polarity pol. The literal lit should be a SAT literal
    /// by the time that doPendingPhaseRequirements is called. Typically,
    /// lit is a literal that is a subformula of a pending lemma that is
    /// processed prior to sending the phase requirement.
    fn addPendingPhaseRequirement(&self, lit: &Node, pol: bool) {
        // it is the responsibility of the caller to ensure lit is rewritten
        self.InferenceManagerBuffered_data()
            .d_pendingReqPhase
            .borrow_mut()
            .insert(lit.clone(), pol);
    }

    /// Do pending facts
    ///
    /// This method asserts pending facts (d_pendingFact) with explanations
    /// to the equality engine of the theory via calls
    /// to assertInternalFact.
    ///
    /// It terminates early if a conflict is encountered, for instance, by
    /// equality reasoning within the equality engine.
    ///
    /// Regardless of whether a conflict is encountered, the vector
    /// d_pendingFact is cleared after this call.
    fn doPendingFacts(&self) {
        let d = self.InferenceManagerBuffered_data();
        let mut i = 0;
        while !self
            .TheoryInferenceManager_data()
            .theoryState()
            .isInConflict()
            && i < d.d_pendingFact.borrow().len()
        {
            // assert the internal fact, which notice may enqueue more pending
            // facts in this loop, or result in a conflict.
            let fact = d.d_pendingFact.borrow()[i].clone();
            self.assertInternalFactTheoryInference(fact.as_ref());
            i += 1;
        }
        d.d_pendingFact.borrow_mut().clear();
    }

    /// Do pending lemmas
    ///
    /// This method send all pending lemmas (d_pendingLem) on the output
    /// channel of the theory.
    ///
    /// Unlike doPendingFacts, this function will not terminate early if a
    /// conflict has already been encountered by the theory. The vector
    /// d_pendingLem is cleared after this call.
    fn doPendingLemmas(&self) {
        let d = self.InferenceManagerBuffered_data();
        if d.d_processingPendingLemmas.get() {
            // already processing
            return;
        }
        d.d_processingPendingLemmas.set(true);
        let mut i = 0;
        while i < d.d_pendingLem.borrow().len() {
            // process this lemma, which notice may enqueue more pending lemmas
            // in this loop, or clear the lemmas.
            let lem = d.d_pendingLem.borrow()[i].clone();
            self.lemmaTheoryInference(lem.as_ref());
            i += 1;
        }
        d.d_pendingLem.borrow_mut().clear();
        d.d_processingPendingLemmas.set(false);
    }

    /// Do pending method. This processes all pending facts, lemmas and
    /// pending phase requests based on the policy of this manager. This means
    /// that we process the pending facts first and abort if in conflict.
    /// Otherwise, we process the pending lemmas and then the pending phase
    /// requirements. Notice that we process the pending lemmas even if there
    /// were facts.
    fn doPending(&self) {
        self.doPendingFacts();
        if self
            .TheoryInferenceManager_data()
            .theoryState()
            .isInConflict()
        {
            // just clear the pending vectors, nothing else to do
            self.clearPendingLemmas();
            self.clearPendingPhaseRequirements();
            return;
        }
        self.doPendingLemmas();
        self.doPendingPhaseRequirements();
    }

    /// Have we processed an inference during this call to check? In
    /// particular, this returns true if we have a pending fact or lemma, or
    /// have encountered a conflict.
    fn hasProcessed(&self) -> bool {
        self.TheoryInferenceManager_data()
            .theoryState()
            .isInConflict()
            || self.hasPending()
    }

    /// Do pending phase requirements. Calls the output channel for all
    /// pending phase requirements and clears d_pendingReqPhase.
    fn doPendingPhaseRequirements(&self) {
        // process the pending require phase calls
        let reqs: Vec<(Node, bool)> = self
            .InferenceManagerBuffered_data()
            .d_pendingReqPhase
            .borrow()
            .iter()
            .map(|(n, p)| (n.clone(), *p))
            .collect();
        for (n, p) in &reqs {
            self.preferPhase(&TNode::from(n), *p);
        }
        self.InferenceManagerBuffered_data()
            .d_pendingReqPhase
            .borrow_mut()
            .clear();
    }

    /// Clear pending facts, lemmas, and phase requirements without
    /// processing
    fn clearPending(&self) {
        let d = self.InferenceManagerBuffered_data();
        d.d_pendingFact.borrow_mut().clear();
        d.d_pendingLem.borrow_mut().clear();
        d.d_pendingReqPhase.borrow_mut().clear();
    }

    /// Clear pending facts, without processing
    fn clearPendingFacts(&self) {
        self.InferenceManagerBuffered_data()
            .d_pendingFact
            .borrow_mut()
            .clear();
    }

    /// Clear pending lemmas, without processing
    fn clearPendingLemmas(&self) {
        self.InferenceManagerBuffered_data()
            .d_pendingLem
            .borrow_mut()
            .clear();
    }

    /// Clear pending phase requirements, without processing
    fn clearPendingPhaseRequirements(&self) {
        self.InferenceManagerBuffered_data()
            .d_pendingReqPhase
            .borrow_mut()
            .clear();
    }

    /// Returns the number of pending lemmas.
    fn numPendingLemmas(&self) -> usize {
        self.InferenceManagerBuffered_data()
            .d_pendingLem
            .borrow()
            .len()
    }

    /// Returns the number of pending facts.
    fn numPendingFacts(&self) -> usize {
        self.InferenceManagerBuffered_data()
            .d_pendingFact
            .borrow()
            .len()
    }

    /// Send the given theory inference as a lemma on the output channel of
    /// this inference manager. This calls
    /// TheoryInferenceManager::trustedLemma based on the provided theory
    /// inference, and returns true if the lemma was successfully sent.
    fn lemmaTheoryInference(&self, lem: &dyn TheoryInference) -> bool {
        // process this lemma
        let mut p = LemmaProperty::NONE;
        let tlem = lem.processLemma(&mut p);
        Assert!(!tlem.isNull());
        // send the lemma
        self.trustedLemma(&tlem, lem.getId(), Some(p))
    }

    /// Add the given theory inference as an internal fact. This calls
    /// TheoryInferenceManager::assertInternalFact based on the provided
    /// theory inference.
    fn assertInternalFactTheoryInference(&self, fact: &dyn TheoryInference) {
        // process this fact
        let mut exp: Vec<Node> = Vec::new();
        let mut pg: Option<Rc<dyn ProofGenerator>> = None;
        let lit = fact.processFact(&mut exp, &mut pg);
        Assert!(!lit.isNull());
        let pol = lit.getKind() != Kind::NOT;
        let atom = if pol {
            TNode::from(&lit)
        } else {
            lit[0].clone()
        };
        // no double negation or conjunctive conclusions
        Assert!(atom.getKind() != Kind::NOT && atom.getKind() != Kind::AND);
        // assert the internal fact
        self.assertInternalFact_generator(&atom, pol, fact.getId(), &exp, pg.as_ref());
    }
}

/// Notify this inference manager that a conflict was sent in this SAT
/// context. This method is called via TheoryEngine when a conflict is sent.
/// This method will clear all pending facts, lemmas, and phase requirements,
/// as these will be stale after the solver backtracks.
///
/// InferenceManagerBuffered's override of
/// TheoryInferenceManager::notifyInConflict, which the classes derived from
/// it call in theirs.
pub fn InferenceManagerBuffered_notifyInConflict<T: InferenceManagerBuffered + ?Sized>(this: &T) {
    this.TheoryInferenceManager_data()
        .theoryState()
        .notifyInConflict();
    // also clear the pending facts, which will be stale after backtracking
    this.clearPending();
}

pub struct InferenceManagerBuffered_data {
    pub base: TheoryInferenceManager_data,
    /// A set of pending inferences to be processed as lemmas
    pub(crate) d_pendingLem: RefCell<Vec<Rc<dyn TheoryInference>>>,
    /// A set of pending inferences to be processed as facts
    pub(crate) d_pendingFact: RefCell<Vec<Rc<dyn TheoryInference>>>,
    /// A map from literals to their pending phase requirement
    pub(crate) d_pendingReqPhase: RefCell<BTreeMap<Node, bool>>,
    /// Whether we are currently processing pending lemmas. This flag ensures
    /// that we do not call pending lemmas recursively, which may lead to
    /// segfaults.
    pub(crate) d_processingPendingLemmas: Cell<bool>,
}

impl InferenceManagerBuffered_data {
    pub fn new(
        env: &Rc<Env>,
        t: &Weak<dyn Theory>,
        state: &Weak<dyn TheoryState>,
        statsName: &str,
        cacheLemmas: Option<bool>,
    ) -> Self {
        Self {
            base: TheoryInferenceManager_data::new(env, t, state, statsName, cacheLemmas),
            d_pendingLem: RefCell::new(Vec::new()),
            d_pendingFact: RefCell::new(Vec::new()),
            d_pendingReqPhase: RefCell::new(BTreeMap::new()),
            d_processingPendingLemmas: Cell::new(false),
        }
    }
}
