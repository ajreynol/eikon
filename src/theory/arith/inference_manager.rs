//! Port of src/theory/arith/inference_manager.{h,cpp}.
//!
//! The arithmetic inference manager. It derives from
//! InferenceManagerBuffered, so it holds that class's members (`base`) and
//! implements its trait and TheoryInferenceManager's (docs/porting.md,
//! "Inheritance and virtual methods"). Its `addPendingLemma` overloads hide
//! InferenceManagerBuffered's, as inherent methods do the trait's.
//!
//! Left out: `isEntailedFalse`, which returns false unless the expert
//! `--nl-ext-ent-conf` is set, and the branch of `addPendingLemma` that it
//! guards (docs/porting.md, "Safe mode decides the scope").

use std::cell::RefCell;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::context::cdhashset::CDHashSet;
use crate::proof::proof_generator::ProofGenerator;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::inference_id::InferenceId;
use crate::theory::inference_manager_buffered::{
    InferenceManagerBuffered, InferenceManagerBuffered_data,
    InferenceManagerBuffered_notifyInConflict,
};
use crate::theory::lemma_property::LemmaProperty;
use crate::theory::theory::Theory;
use crate::theory::theory_inference::{SimpleTheoryLemma, TheoryInference};
use crate::theory::theory_inference_manager::{
    TheoryInferenceManager, TheoryInferenceManager_cacheLemma, TheoryInferenceManager_data,
    TheoryInferenceManager_hasCachedLemma, TheoryInferenceManager_propagateLit,
};
use crate::theory::theory_state::TheoryState;
use crate::{Assert, Node, TNode};

type NodeSet = CDHashSet<Node>;

/// A specialized variant of the InferenceManagerBuffered, tailored to the
/// arithmetic theory.
///
/// It adds some convenience methods to send ArithLemma and adds a mechanism
/// for waiting lemmas that can be flushed into the pending lemmas of this
/// buffered inference manager.
/// It also extends the caching mechanism of TheoryInferenceManager to cache
/// preprocessing lemmas and non-preprocessing lemmas separately. For the
/// former, it uses the cache provided by the TheoryInferenceManager base
/// class.
pub struct InferenceManager {
    base: InferenceManagerBuffered_data,
    /// The waiting lemmas.
    d_waitingLem: RefCell<Vec<Rc<SimpleTheoryLemma>>>,
    /// Whether we are tracking the set of propagated literals
    d_trackPropLits: bool,
    /// The literals we have propagated
    d_propLits: NodeSet,
}

impl InferenceManager {
    pub fn new(env: &Rc<Env>, ta: &Weak<dyn Theory>, s: &Weak<dyn TheoryState>) -> Self {
        let base = InferenceManagerBuffered_data::new(env, ta, s, "theory::arith::", None);
        let eo: &EnvObj = &base.base.base;
        // currently must track propagated literals if using the equality
        // solver
        let d_trackPropLits = eo.options().borrow().arith().arithEqSolver;
        let d_propLits = CDHashSet::new(&eo.context());
        Self {
            base,
            d_waitingLem: RefCell::new(Vec::new()),
            d_trackPropLits,
            d_propLits,
        }
    }

    /// Add a lemma as pending lemma to this inference manager.
    /// If isWaiting is true, the lemma is first stored as waiting lemma and
    /// only added as pending lemma when calling flushWaitingLemmas.
    pub fn addPendingLemma(&self, lemma: Rc<SimpleTheoryLemma>, isWaiting: Option<bool>) {
        let isWaiting = isWaiting.unwrap_or(false);
        if self.hasCachedLemma(&TNode::from(&lemma.d_node), lemma.d_property) {
            return;
        }
        if isWaiting {
            self.d_waitingLem.borrow_mut().push(lemma);
        } else {
            self.base.d_pendingLem.borrow_mut().push(lemma);
        }
    }

    /// Add a lemma as pending lemma to this inference manager.
    /// If isWaiting is true, the lemma is first stored as waiting lemma and
    /// only added as pending lemma when calling flushWaitingLemmas.
    ///
    /// The overload that takes the lemma by reference, and copies it.
    pub fn addPendingLemma_ref(&self, lemma: &SimpleTheoryLemma, isWaiting: Option<bool>) {
        let pg = lemma.d_pg.as_ref().map(Pointer::get);
        self.addPendingLemma(
            Rc::new(SimpleTheoryLemma::new(
                lemma.getId(),
                &lemma.d_node,
                lemma.d_property,
                pg.as_ref(),
            )),
            isWaiting,
        );
    }

    /// Add a lemma as pending lemma to this inference manager.
    /// If isWaiting is true, the lemma is first stored as waiting lemma and
    /// only added as pending lemma when calling flushWaitingLemmas.
    pub fn addPendingLemma_node(
        &self,
        lemma: &Node,
        inftype: InferenceId,
        pg: Option<&Rc<dyn ProofGenerator>>,
        isWaiting: Option<bool>,
        p: Option<LemmaProperty>,
    ) {
        self.addPendingLemma(
            Rc::new(SimpleTheoryLemma::new(
                inftype,
                lemma,
                p.unwrap_or(LemmaProperty::NONE),
                pg,
            )),
            isWaiting,
        );
    }

    /// Flush all waiting lemmas to this inference manager (as pending
    /// lemmas). To actually send them, call doPendingLemmas() afterwards.
    pub fn flushWaitingLemmas(&self) {
        let waiting = std::mem::take(&mut *self.d_waitingLem.borrow_mut());
        let mut pending = self.base.d_pendingLem.borrow_mut();
        for lem in waiting {
            pending.push(lem);
        }
    }

    /// Removes all waiting lemmas without sending them anywhere.
    pub fn clearWaitingLemmas(&self) {
        self.d_waitingLem.borrow_mut().clear();
    }

    /// Checks whether we have made any progress, that is whether a conflict,
    /// lemma or fact was added or whether a lemma or fact is pending.
    pub fn hasUsed(&self) -> bool {
        self.hasSent() || self.hasPending()
    }

    /// Checks whether we have waiting lemmas.
    pub fn hasWaitingLemma(&self) -> bool {
        !self.d_waitingLem.borrow().is_empty()
    }

    /// Returns the number of pending lemmas.
    pub fn numWaitingLemmas(&self) -> usize {
        self.d_waitingLem.borrow().len()
    }

    /// Return true if we have propagated lit already. This call is only valid
    /// if d_trackPropLits is true.
    pub fn hasPropagated(&self, lit: &TNode) -> bool {
        Assert!(self.d_trackPropLits);
        self.d_propLits.contains(&Node::from(lit))
    }
}

impl TheoryInferenceManager for InferenceManager {
    fn TheoryInferenceManager_data(&self) -> &TheoryInferenceManager_data {
        &self.base.base
    }

    /// Checks whether the given lemma is already present in the cache.
    fn hasCachedLemma(&self, lem: &TNode, p: LemmaProperty) -> bool {
        let rewritten = self.base.base.base.rewrite(lem);
        TheoryInferenceManager_hasCachedLemma(self, &TNode::from(&rewritten), p)
    }

    /// overrides propagateLit to track which literals have been propagated
    fn propagateLit(&self, lit: &TNode) -> bool {
        if self.d_trackPropLits {
            self.d_propLits.insert(&Node::from(lit));
        }
        TheoryInferenceManager_propagateLit(self, lit)
    }

    /// Adds the given lemma to the cache. Returns true if it has not been in
    /// the cache yet.
    fn cacheLemma(&self, lem: &TNode, p: LemmaProperty) -> bool {
        let rewritten = self.base.base.base.rewrite(lem);
        TheoryInferenceManager_cacheLemma(self, &TNode::from(&rewritten), p)
    }

    /// InferenceManagerBuffered's override.
    fn notifyInConflict(&self) {
        InferenceManagerBuffered_notifyInConflict(self)
    }
}

impl InferenceManagerBuffered for InferenceManager {
    fn InferenceManagerBuffered_data(&self) -> &InferenceManagerBuffered_data {
        &self.base
    }
}
