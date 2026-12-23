//! Port of src/theory/theory_inference_manager.{h,cpp}.
//!
//! TheoryInferenceManager declares virtual methods, so it is a trait whose
//! members are in `TheoryInferenceManager_data`; theories that use the class
//! itself (UF) hold a `TheoryInferenceManager_data`, which implements the
//! trait with cvc5's methods.
//!
//! cvc5 binds `d_out` to `t.getOutputChannel()` when it makes the manager,
//! inside the constructor of the theory t, when the theory cannot be
//! followed here yet; a theory's output channel never changes, so `d_out()`
//! follows t to it instead.

use std::cell::{Cell, RefCell};
use std::rc::{Rc, Weak};

use crate::base::ostream::endl;
use crate::base::pointer::Pointer;
use crate::context::cdhashset::CDHashSet;
use crate::options::base_options::OutputTag;
use crate::options::quantifiers_options::TermDbMode;
use crate::proof::eager_proof_generator::EagerProofGenerator;
use crate::proof::proof_generator::ProofGenerator;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::decision_manager::DecisionManager;
use crate::theory::incomplete_id::IncompleteId;
use crate::theory::inference_id::InferenceId;
use crate::theory::lemma_property::{LemmaProperty, isLemmaPropertyLocal};
use crate::theory::output_channel::OutputChannel;
use crate::theory::theory::Theory;
use crate::theory::theory_state::TheoryState;
use crate::theory::uf::equality_engine::EqualityEngine;
use crate::theory::uf::proof_equality_engine::ProofEqEngine;
use crate::util::resource_manager::Resource;
use crate::util::statistics_stats::HistogramStat;
use crate::{Assert, Kind, Node, ProofRule, TNode, Unimplemented, stream};

/// The base class for inference manager. An inference manager is a wrapper
/// around the output channel and the official equality engine of a Theory.
/// It is used for ensuring that the equality engine and output channel
/// are used properly. This includes the following invariants:
///
/// (1) The state tracks conflicts.
/// In particular, TheoryState::isInConflict returns true whenever we have
/// called OutputChannel::conflict in the current context, which we enforce
/// by always setting d_state.notifyInConflict at the same time we send
/// conflicts on the output channel.
///
/// (2) The theory is notified of (internal) facts.
/// In particular, Theory::preNotifyFact and Theory::notifyFact are called
/// (with isInternal = true) whenever we assert internal facts using
/// assertFactInernal below, mirroring what is done for facts from the fact
/// queue (where isInternal = false).
///
/// (3) The proof equality engine is used whenever proofs are enabled (when
/// the proof node manager provided to this class is non-null). Notice this
/// class automatically will construct a proof equality engine during
/// setEqualityEngine, and use it for handling variants of assertInternalFact
/// below that involve proofs.
pub trait TheoryInferenceManager {
    fn TheoryInferenceManager_data(&self) -> &TheoryInferenceManager_data;

    //--------------------------------------- initialization
    /// Set equality engine, ee is a pointer to the official equality engine
    /// of theory.
    fn setEqualityEngine(&self, ee: Option<&Rc<EqualityEngine>>) {
        let d = self.TheoryInferenceManager_data();
        *d.d_ee.borrow_mut() = ee.map(Rc::downgrade);
        // if proofs are enabled, also make a proof equality engine to wrap ee
        // if it is non-null. If its proof equality engine has already been assigned,
        // use it. This is to ensure that all theories use the same proof equality
        // engine when in ee-mode=central.
        if let Some(ee) = ee
            && self.isProofEnabled()
        {
            let pfee = match ee.getProofEqualityEngine() {
                Some(pfee) => pfee,
                None => {
                    let pfee = Rc::new(ProofEqEngine::new(&d.base.env(), ee));
                    *d.d_pfeeAlloc.borrow_mut() = Some(pfee.clone());
                    ee.setProofEqualityEngine(Some(&pfee));
                    pfee
                }
            };
            *d.d_pfee.borrow_mut() = Some(Rc::downgrade(&pfee));
        }
    }

    /// Set the decision manager
    fn setDecisionManager(&self, dm: &Rc<DecisionManager>) {
        *self.TheoryInferenceManager_data().d_decManager.borrow_mut() = Some(Rc::downgrade(dm));
    }
    //--------------------------------------- end initialization

    /// Are proofs enabled in this inference manager? Returns true if the proof
    /// node manager pnm provided to the constructor of this class was non-null.
    fn isProofEnabled(&self) -> bool {
        self.TheoryInferenceManager_data()
            .base
            .env()
            .isTheoryProofProducing()
    }

    /// Get the underlying proof equality engine
    fn getProofEqEngine(&self) -> Option<Rc<ProofEqEngine>> {
        self.TheoryInferenceManager_data().pfee()
    }

    /// Reset, which resets counters regarding the number of added lemmas and
    /// internal facts. This method should be manually called by the theory at
    /// the appropriate time for the purpose of tracking the usage of this
    /// inference manager.
    ///
    /// For example, some theories implement an internal checking loop that
    /// repeats while new facts are added. The theory should call reset at the
    /// beginning of this loop and repeat its strategy while hasAddedFact is true.
    fn reset(&self) {
        let d = self.TheoryInferenceManager_data();
        d.d_numConflicts.set(0);
        d.d_numCurrentLemmas.set(0);
        d.d_numCurrentFacts.set(0);
    }

    /// Returns true if we are in conflict, or if we have sent a lemma or fact
    /// since the last call to reset.
    fn hasSent(&self) -> bool {
        let d = self.TheoryInferenceManager_data();
        d.theoryState().isInConflict()
            || d.d_numCurrentLemmas.get() > 0
            || d.d_numCurrentFacts.get() > 0
    }

    //--------------------------------------- propagations
    /// T-propagate literal lit, possibly encountered by equality engine,
    /// returns false if we are in conflict.
    ///
    /// Note that this is the preferred method to call on
    /// EqualityEngineNotify::eqNotifyTriggerPredicate and
    /// EqualityEngineNotify::eqNotifyTriggerTermEquality.
    fn propagateLit(&self, lit: &TNode) -> bool {
        TheoryInferenceManager_propagateLit(self, lit)
    }

    /// Return an explanation for the literal represented by parameter lit
    /// (which was previously propagated by this theory). By default, this
    /// returns the explanation given by the official equality engine of the
    /// Theory, if it exists.
    fn explainLit(&self, lit: &TNode) -> TrustNode {
        let d = self.TheoryInferenceManager_data();
        if let Some(pfee) = d.pfee() {
            return pfee.explain(&lit.into());
        }
        if let Some(ee) = d.ee() {
            let exp = ee.mkExplainLit(lit);
            return TrustNode::mkTrustPropExp(&lit.into(), &exp, None);
        }
        Unimplemented!(
            "Inference manager for {} was asked to explain a propagation but doesn't have an \
             equality engine or implement the TheoryInferenceManager::explainLit interface!",
            d.theory().getId()
        )
    }

    //--------------------------------------- conflicts
    /// Raise conflict, called when constants a and b merge. Sends the conflict
    /// on the output channel corresponding to the equality engine's explanation
    /// of (= a b). The proof equality engine (if it exists) will be used as the
    /// proof generator.
    ///
    /// Note that this is the preferred method to call on
    /// EqualityEngineNotify::eqNotifyConstantTermMerge.
    fn conflictEqConstantMerge(&self, a: &TNode, b: &TNode) {
        if !self
            .TheoryInferenceManager_data()
            .theoryState()
            .isInConflict()
        {
            let tconf = self.explainConflictEqConstantMerge(a, b);
            self.trustedConflict(&tconf, InferenceId::EQ_CONSTANT_MERGE);
        }
    }

    /// Raise conflict conf (of any form), without proofs. This method should
    /// only be called if there is not yet proof support in the given theory.
    fn conflict(&self, conf: &TNode, id: InferenceId) {
        let tconf = TrustNode::mkTrustConflict(&conf.into(), None);
        self.trustedConflict(&tconf, id)
    }

    /// Raise trusted conflict tconf (of any form) where a proof generator has
    /// been provided (as part of the trust node) in a custom way.
    fn trustedConflict(&self, tconf: &TrustNode, id: InferenceId) {
        Assert!(
            id != InferenceId::UNKNOWN,
            "Must provide an inference id for conflict"
        );
        let d = self.TheoryInferenceManager_data();
        d.d_conflictIdStats.add(id);
        d.base.resourceManager().spendResource_id(id);
        d.d_out().trustedConflict(tconf, id);
        d.d_numConflicts.set(d.d_numConflicts.get() + 1);
    }

    /// Explain and send conflict from contradictory facts. This method is called
    /// when the proof rule id with premises exp and arguments args concludes
    /// false. This method sends a trusted conflict corresponding to the official
    /// equality engine's explanation of literals in exp, with the proof equality
    /// engine as the proof generator (if it exists).
    fn conflictExp(&self, id: InferenceId, pfr: ProofRule, exp: &[Node], args: &[Node]) {
        if !self
            .TheoryInferenceManager_data()
            .theoryState()
            .isInConflict()
        {
            // make the trust node
            let tconf = self.mkConflictExp(pfr, exp, args);
            // send it on the output channel
            self.trustedConflict(&tconf, id);
        }
    }

    /// Make the trust node corresponding to the conflict of the above form. It is
    /// the responsibility of the caller to subsequently call trustedConflict with
    /// the returned trust node.
    fn mkConflictExp(&self, id: ProofRule, exp: &[Node], args: &[Node]) -> TrustNode {
        if let Some(pfee) = self.TheoryInferenceManager_data().pfee() {
            // use proof equality engine to construct the trust node
            return pfee.assertConflict_step(id, exp, args);
        }
        // version without proofs
        let conf = self.mkExplainPartial(exp, &[]);
        TrustNode::mkTrustConflict(&conf, None)
    }

    /// Explain and send conflict from contradictory facts. This method is called
    /// when proof generator pg has a proof of false from free assumptions exp.
    /// This method sends a trusted conflict corresponding to the official
    /// equality engine's explanation of literals in exp, with the proof equality
    /// engine as the proof generator (if it exists), where pg provides the
    /// final step(s) of this proof during this call.
    fn conflictExp_generator(
        &self,
        id: InferenceId,
        exp: &[Node],
        pg: Option<&Rc<dyn ProofGenerator>>,
    ) {
        if !self
            .TheoryInferenceManager_data()
            .theoryState()
            .isInConflict()
        {
            // make the trust node
            let tconf = self.mkConflictExp_generator(exp, pg);
            // send it on the output channel
            self.trustedConflict(&tconf, id);
        }
    }

    /// Make the trust node corresponding to the conflict of the above form. It is
    /// the responsibility of the caller to subsequently call trustedConflict with
    /// the returned trust node.
    fn mkConflictExp_generator(
        &self,
        exp: &[Node],
        pg: Option<&Rc<dyn ProofGenerator>>,
    ) -> TrustNode {
        if let Some(pfee) = self.TheoryInferenceManager_data().pfee() {
            Assert!(pg.is_some());
            // use proof equality engine to construct the trust node
            return pfee.assertConflict_generator(exp, pg.expect("a proof generator"));
        }
        // version without proofs
        let conf = self.mkExplainPartial(exp, &[]);
        TrustNode::mkTrustConflict(&conf, None)
    }

    //--------------------------------------- lemmas
    /// Send (trusted) lemma lem with property p on the output channel.
    ///
    /// @param tlem The trust node containing the lemma and its proof generator.
    /// @param p The property of the lemma
    /// @return true if the lemma was sent on the output channel.
    fn trustedLemma(&self, tlem: &TrustNode, id: InferenceId, p: Option<LemmaProperty>) -> bool {
        let p = p.unwrap_or(LemmaProperty::NONE);
        let d = self.TheoryInferenceManager_data();
        // if the policy says to cache lemmas, check the cache and return false if
        // we are a duplicate
        if d.d_cacheLemmas && !isLemmaPropertyLocal(p) && !self.cacheLemma(&tlem.getNode(), p) {
            return false;
        }
        Assert!(
            id != InferenceId::UNKNOWN,
            "Must provide an inference id for lemma"
        );
        d.d_lemmaIdStats.add(id);
        d.base.resourceManager().spendResource_id(id);
        // shouldn't send trivially true or false lemmas
        Assert!(!d.base.rewrite(&tlem.getProven()).isConst());
        d.d_numCurrentLemmas.set(d.d_numCurrentLemmas.get() + 1);
        d.d_out().trustedLemma(tlem, id, Some(p));
        true
    }

    /// Send lemma lem with property p on the output channel. Same as above, with
    /// a node instead of a trust node.
    fn lemma(&self, lem: &TNode, id: InferenceId, p: Option<LemmaProperty>) -> bool {
        let tlem = TrustNode::mkTrustLemma(&lem.into(), None);
        self.trustedLemma(&tlem, id, p)
    }

    /// Explained lemma. This should be called when
    ///   ( exp => conc )
    /// is a valid theory lemma. This method adds a lemma where part of exp
    /// is replaced by its explanation according to the official equality engine
    /// of the theory.
    ///
    /// In particular, this method adds a lemma on the output channel of the form
    ///   ( ^_{e in exp \ noExplain} EXPLAIN(e) ^ noExplain ) => conc
    /// where EXPLAIN(e) returns the explanation of literal e according to the
    /// official equality engine of the theory. Note that noExplain is the *subset*
    /// of exp that should not be explained.
    ///
    /// @param conc The conclusion of the lemma
    /// @param id The proof rule concluding conc
    /// @param exp The set of (all) literals that imply conc
    /// @param noExplain The subset of exp that should not be explained by the
    /// equality engine
    /// @param args The arguments to the proof step concluding conc
    /// @param p The property of the lemma
    /// @return true if the lemma was sent on the output channel.
    #[allow(clippy::too_many_arguments)]
    fn lemmaExp(
        &self,
        conc: &Node,
        id: InferenceId,
        pfr: ProofRule,
        exp: &[Node],
        noExplain: &[Node],
        args: &[Node],
        p: Option<LemmaProperty>,
    ) -> bool {
        // make the trust node
        let trn = self.mkLemmaExp(conc, pfr, exp, noExplain, args);
        // send it on the output channel
        self.trustedLemma(&trn, id, p)
    }

    /// Make the trust node for the above method. It is responsibility of the
    /// caller to subsequently call trustedLemma with the returned trust node.
    fn mkLemmaExp(
        &self,
        conc: &Node,
        id: ProofRule,
        exp: &[Node],
        noExplain: &[Node],
        args: &[Node],
    ) -> TrustNode {
        let d = self.TheoryInferenceManager_data();
        if let Some(pfee) = d.pfee() {
            // make the trust node from the proof equality engine
            return pfee.assertLemma(conc, id, exp, noExplain, args);
        }
        // otherwise, not using proofs, explain and make trust node
        let ant = self.mkExplainPartial(exp, noExplain);
        let lem = d.base.nodeManager().mkNode(Kind::IMPLIES, (&ant, conc));
        TrustNode::mkTrustLemma(&lem, None)
    }

    /// Same as above, but where pg can provide a proof of conc from free
    /// assumptions in exp. This sends a trusted lemma on the output channel where
    /// the proof equality engine is the proof generator. The generator pg
    /// is asked to provide the final step(s) of this proof during this call.
    ///
    /// @param conc The conclusion of the lemma
    /// @param exp The set of (all) literals that imply conc
    /// @param noExplain The subset of exp that should not be explained by the
    /// equality engine
    /// @param pg If non-null, the proof generator who can provide a proof of conc.
    /// @param p The property of the lemma
    /// @return true if the lemma was sent on the output channel.
    fn lemmaExp_generator(
        &self,
        conc: &Node,
        id: InferenceId,
        exp: &[Node],
        noExplain: &[Node],
        pg: Option<&Rc<dyn ProofGenerator>>,
        p: Option<LemmaProperty>,
    ) -> bool {
        // make the trust node
        let trn = self.mkLemmaExp_generator(conc, exp, noExplain, pg);
        // send it on the output channel
        self.trustedLemma(&trn, id, p)
    }

    /// Make the trust node for the above method. It is responsibility of the
    /// caller to subsequently call trustedLemma with the returned trust node.
    fn mkLemmaExp_generator(
        &self,
        conc: &Node,
        exp: &[Node],
        noExplain: &[Node],
        pg: Option<&Rc<dyn ProofGenerator>>,
    ) -> TrustNode {
        let d = self.TheoryInferenceManager_data();
        if let Some(pfee) = d.pfee() {
            // make the trust node from the proof equality engine
            return pfee.assertLemma_generator(
                conc,
                exp,
                noExplain,
                pg.expect("a proof generator"),
            );
        }
        // otherwise, not using proofs, explain and make trust node
        let ant = self.mkExplainPartial(exp, noExplain);
        let lem = d.base.nodeManager().mkNode(Kind::IMPLIES, (&ant, conc));
        TrustNode::mkTrustLemma(&lem, None)
    }

    /// Has this inference manager cached and sent the given lemma (in this user
    /// context)? This method can be overridden by the particular manager. If not,
    /// this returns true if lem is in the cache d_lemmasSent maintained by this
    /// class. Notice that the default cache in this base class is not dependent
    /// on the lemma property.
    fn hasCachedLemma(&self, lem: &TNode, p: LemmaProperty) -> bool {
        TheoryInferenceManager_hasCachedLemma(self, lem, p)
    }

    /// The number of lemmas we have sent since the last call to reset
    fn numSentLemmas(&self) -> u32 {
        self.TheoryInferenceManager_data().d_numCurrentLemmas.get()
    }

    /// Have we added a lemma since the last call to reset?
    fn hasSentLemma(&self) -> bool {
        self.TheoryInferenceManager_data().d_numCurrentLemmas.get() != 0
    }

    //--------------------------------------- internal facts
    /// Assert internal fact. This is recommended method for asserting "internal"
    /// facts into the equality engine of the theory. In particular, this method
    /// should be used for anything the theory infers that is not sent on the
    /// output channel as a propagation or lemma. This method ensures that the
    /// Theory's preNotifyFact and notifyFact method have been called with
    /// isInternal = true.
    ///
    /// Note this method should never be used when proofs are enabled.
    ///
    /// @param atom The atom of the fact to assert
    /// @param pol Its polarity
    /// @param exp Its explanation, i.e. ( exp => (~) atom ) is valid.
    /// @return true if the fact was processed, i.e. it was asserted to the
    /// equality engine or preNotifyFact returned true.
    fn assertInternalFact(&self, atom: &TNode, pol: bool, id: InferenceId, exp: &TNode) -> bool {
        self.processInternalFact(atom, pol, id, ProofRule::UNKNOWN, &[exp.into()], &[], None)
    }

    /// Assert internal fact, with a proof step justification. Notice that if
    /// proofs are not enabled in this inference manager, then this asserts
    /// a fact to the equality engine in the normal way.
    ///
    /// @param atom The atom of the fact to assert
    /// @param pol Its polarity
    /// @param id The proof rule identifier of the proof step
    /// @param exp Its explanation, interpreted as a conjunction
    /// @param args The arguments of the proof step
    /// @return true if the fact was processed, i.e. it was asserted to the
    /// equality engine or preNotifyFact returned true.
    fn assertInternalFact_rule(
        &self,
        atom: &TNode,
        pol: bool,
        id: InferenceId,
        pfr: ProofRule,
        exp: &[Node],
        args: &[Node],
    ) -> bool {
        Assert!(pfr != ProofRule::UNKNOWN);
        self.processInternalFact(atom, pol, id, pfr, exp, args, None)
    }

    /// Assert internal fact, with a proof generator justification. Same as above,
    /// but with a proof generator instead of an explicit step.
    ///
    /// @param atom The atom of the fact to assert
    /// @param pol Its polarity
    /// @param exp Its explanation, interpreted as a conjunction
    /// @param pg The proof generator for this step. If non-null, pg must be able
    /// to provide a proof concluding (~) atom from free asumptions in exp in
    /// the remainder of the current SAT context.
    /// @return true if the fact was processed, i.e. it was asserted to the
    /// equality engine or preNotifyFact returned true.
    fn assertInternalFact_generator(
        &self,
        atom: &TNode,
        pol: bool,
        id: InferenceId,
        exp: &[Node],
        pg: Option<&Rc<dyn ProofGenerator>>,
    ) -> bool {
        self.processInternalFact(atom, pol, id, ProofRule::ASSUME, exp, &[], pg)
    }

    /// The number of internal facts we have added since the last call to reset
    fn numSentFacts(&self) -> u32 {
        self.TheoryInferenceManager_data().d_numCurrentFacts.get()
    }

    /// Have we added a internal fact since the last call to reset?
    fn hasSentFact(&self) -> bool {
        self.TheoryInferenceManager_data().d_numCurrentFacts.get() != 0
    }

    //--------------------------------------- phase requirements
    /// Get the decision manager, which manages decision strategies.
    fn getDecisionManager(&self) -> Option<Rc<DecisionManager>> {
        self.TheoryInferenceManager_data()
            .d_decManager
            .borrow()
            .as_ref()
            .map(Pointer::get)
    }

    /// Set that literal n has SAT phase requirement pol, that is, it should be
    /// decided with polarity pol, for details see OutputChannel::preferPhase.
    fn preferPhase(&self, n: &TNode, pol: bool) {
        let d = self.TheoryInferenceManager_data();
        let en = d.theoryState().getValuation().ensureLiteral(n);
        d.d_out().preferPhase(&en, pol)
    }

    /// Forward to OutputChannel::spendResource() to spend resources.
    fn spendResource(&self, r: Resource) {
        self.TheoryInferenceManager_data().d_out().spendResource(r);
    }

    /// Forward to OutputChannel::safePoint() to spend resources.
    fn safePoint(&self, r: Resource) {
        self.TheoryInferenceManager_data().d_out().safePoint(r);
    }

    /// Notification from a theory that it realizes it is model unsound at
    /// this SAT context level. In other words, we cannot answer "sat" in this
    /// SAT context.
    ///
    /// Note that we use SAT context for model unsoundness, since the typical use
    /// case is that an asserted literal cannot be verified for the model under
    /// construction, where asserted literals are SAT-context dependent.
    fn setModelUnsound(&self, id: IncompleteId) {
        self.TheoryInferenceManager_data()
            .d_out()
            .setModelUnsound(id);
    }

    /// Notification from a theory that it realizes it is refutation unsound at
    /// this user context level. In other words, we cannot answer "unsat" in this
    /// user context.
    ///
    /// Note that we use user context for refutation unsoundness, since typically
    /// the source of refutation unsoundness is a lemma, which are user context
    /// dependent.
    fn setRefutationUnsound(&self, id: IncompleteId) {
        self.TheoryInferenceManager_data()
            .d_out()
            .setRefutationUnsound(id);
    }

    /// Mark used. Called when we wish to mark that the output channel is used,
    /// for example, if we wish to recheck.
    fn markUsed(&self) {
        self.TheoryInferenceManager_data().d_out().markUsed();
    }

    /// Notify this inference manager that a conflict was sent in this SAT context.
    /// This method is called via TheoryEngine when a conflict is sent.
    fn notifyInConflict(&self) {
        self.TheoryInferenceManager_data()
            .theoryState()
            .notifyInConflict();
    }

    /// Process internal fact. This is a common helper method for the
    /// assertInternalFact variants above. Returns true if the fact was processed.
    #[allow(clippy::too_many_arguments)]
    fn processInternalFact(
        &self,
        atom: &TNode,
        pol: bool,
        iid: InferenceId,
        id: ProofRule,
        exp: &[Node],
        args: &[Node],
        pg: Option<&Rc<dyn ProofGenerator>>,
    ) -> bool {
        Assert!(
            iid != InferenceId::UNKNOWN,
            "Must provide an inference id for fact"
        );
        let d = self.TheoryInferenceManager_data();
        d.d_factIdStats.add(iid);
        d.base.resourceManager().spendResource_id(iid);
        if d.d_notifyInternalFacts {
            d.theoryState().getValuation().notifyInternalFact(atom);
        }
        let nm = d.base.nodeManager();
        // make the node corresponding to the explanation
        let expn = nm.mkAnd(exp);
        let theory = d.theory();
        if d.base.isOutputOn(OutputTag::THEORY_EVENTS) {
            let out = d.base.output(OutputTag::THEORY_EVENTS);
            let out = &mut *out.borrow_mut();
            stream!(
                out,
                "(fact ",
                d.base.context().getLevel(),
                " ",
                theory.getId(),
                " ",
                iid,
                " ",
                if pol {
                    Node::from(atom)
                } else {
                    atom.notNode()
                },
                " ",
                expn,
                ")",
                endl
            );
        }
        // call the pre-notify fact method with preReg = false, isInternal = true
        if theory.preNotifyFact(atom, pol, &expn, false, true) {
            // Handled in a theory-specific way that doesn't require equality engine,
            // notice we return true, indicating that the fact was processed.
            return true;
        }
        let ee = d.ee();
        Assert!(ee.is_some());
        let ee = ee.expect("an internal fact without an equality engine");
        #[cfg(feature = "assertions")]
        {
            // check that all facts hold in the equality engine, to ensure that we
            // aren't processing a stale fact
            let mut expc: Vec<Node> = exp.to_vec();
            let mut i = 0;
            while i < expc.len() {
                let e = expc[i].clone();
                i += 1;
                let epol = e.getKind() != Kind::NOT;
                let eatom = if epol { e.clone() } else { Node::from(&e[0]) };
                if eatom.getKind() == Kind::AND {
                    Assert!(epol);
                    for ea in eatom.begin() {
                        expc.push(Node::from(ea));
                    }
                    continue;
                } else if eatom.getKind() == Kind::EQUAL {
                    Assert!(ee.hasTerm(&eatom[0]));
                    Assert!(ee.hasTerm(&eatom[1]));
                    Assert!(!epol || ee.areEqual(&eatom[0], &eatom[1]));
                    Assert!(epol || ee.areDisequal(&eatom[0], &eatom[1], false));
                } else {
                    Assert!(ee.hasTerm(&eatom));
                    Assert!(ee.areEqual(&eatom, &nm.mkConst(&epol)));
                }
            }
        }
        d.d_numCurrentFacts.set(d.d_numCurrentFacts.get() + 1);
        // Now, assert the fact. How to do so depends on whether proofs are enabled.
        let ret;
        match d.pfee() {
            None => {
                ret = if atom.getKind() == Kind::EQUAL {
                    ee.assertEquality(atom, pol, &expn)
                } else {
                    ee.assertPredicate(atom, pol, &expn)
                };
                // Must reference count the equality and its explanation, which is not done
                // by the equality engine. Notice that we do *not* need to do this for
                // external assertions, which enter as facts in theory check. This is also
                // not done if we are asserting to the proof equality engine, which does
                // this caching itself within ProofEqEngine::assertFact.
                d.d_keep.insert(&atom.into());
                d.d_keep.insert(&expn);
            }
            Some(pfee) => {
                Assert!(id != ProofRule::UNKNOWN);
                // Note that we reconstruct the original literal lit here, since both the
                // original literal is needed for bookkeeping proofs. It is possible to
                // optimize this so that a few less nodes are created, but at the cost
                // of a more verbose interface to proof equality engine.
                let lit: Node = if pol { atom.into() } else { atom.notNode() };
                ret = match pg {
                    // use the proof generator interface
                    Some(pg) => pfee.assertFact_generator(&lit, &expn, pg),
                    // use the explict proof step interface
                    None => pfee.assertFact_exp(&lit, id, &expn, args),
                };
            }
        }
        // call the notify fact method with isInternal = true
        theory.notifyFact(atom, pol, &expn, true);
        ret
    }

    /// Explain conflict from constants merging in the equality engine. This
    /// method is called by conflictEqConstantMerge. By default, it returns
    /// the explanation of the official equality engine of the theory, if it
    /// exists.
    fn explainConflictEqConstantMerge(&self, a: &TNode, b: &TNode) -> TrustNode {
        let d = self.TheoryInferenceManager_data();
        let lit = a.eqNode(b);
        if let Some(pfee) = d.pfee() {
            return pfee.assertConflict(&lit);
        }
        if let Some(ee) = d.ee() {
            let conf = ee.mkExplainLit(&lit);
            return TrustNode::mkTrustConflict(&conf, None);
        }
        Unimplemented!(
            "Inference manager for {} mkTrustedConflictEqConstantMerge",
            d.theory().getId()
        )
    }

    /// Explain formula n (which is possibly a conjunction with no nested
    /// conjunctions), add its explanation to assumptions.
    fn explain(&self, n: &TNode, assumptions: &mut Vec<TNode>) {
        let ee = self
            .TheoryInferenceManager_data()
            .ee()
            .expect("an explanation without an equality engine");
        if n.getKind() == Kind::AND {
            for nc in n.begin() {
                ee.explainLit(nc, assumptions);
            }
        } else {
            ee.explainLit(n, assumptions);
        }
    }

    /// Explain formula n (which is possibly a conjunction with no nested
    /// conjunctions), return the explanation as a conjunction.
    fn mkExplain(&self, n: &TNode) -> Node {
        let mut assumptions: Vec<TNode> = Vec::new();
        self.explain(n, &mut assumptions);
        self.TheoryInferenceManager_data()
            .base
            .nodeManager()
            .mkAnd(&assumptions)
    }

    /// Explain the set of formulas in exp using the official equality engine of
    /// the theory. We ask the equality engine to explain literals in exp
    /// that do not occur in noExplain, and return unchanged those that occur in
    /// noExplain. Note the vector noExplain should be a subset of exp.
    fn mkExplainPartial(&self, exp: &[Node], noExplain: &[Node]) -> Node {
        let mut assumps: Vec<TNode> = Vec::new();
        for e in exp {
            if noExplain.contains(e) {
                if !assumps.iter().any(|a| a == e) {
                    // a non-explained literal
                    assumps.push(e.into());
                }
                continue;
            }
            // otherwise, explain it
            self.explain(e, &mut assumps);
        }
        self.TheoryInferenceManager_data()
            .base
            .nodeManager()
            .mkAnd(&assumps)
    }

    /// Cache that lemma lem is being sent with property p. Return true if it
    /// did not already exist in the cache maintained by this class. If this
    /// method is not overridden, then we use the d_lemmasSent cache maintained
    /// by this class, which notice is not dependent on lemma property. If
    /// the lemma property should be taken into account, the manager should
    /// override this method to take the lemma property into account as needed.
    fn cacheLemma(&self, lem: &TNode, p: LemmaProperty) -> bool {
        TheoryInferenceManager_cacheLemma(self, lem, p)
    }
}

/// TheoryInferenceManager's version of `propagateLit`, which overrides call.
pub fn TheoryInferenceManager_propagateLit<T: TheoryInferenceManager + ?Sized>(
    this: &T,
    lit: &TNode,
) -> bool {
    let d = this.TheoryInferenceManager_data();
    let state = d.theoryState();
    // If already in conflict, no more propagation
    if state.isInConflict() {
        return false;
    }
    // Propagate out
    let ok = d.d_out().propagate(lit);
    if !ok {
        state.notifyInConflict();
    }
    ok
}

/// TheoryInferenceManager's version of `hasCachedLemma`, which overrides
/// call.
pub fn TheoryInferenceManager_hasCachedLemma<T: TheoryInferenceManager + ?Sized>(
    this: &T,
    lem: &TNode,
    _p: LemmaProperty,
) -> bool {
    let d = this.TheoryInferenceManager_data();
    let rewritten = d.base.rewrite(lem);
    d.d_lemmasSent.contains(&rewritten)
}

/// TheoryInferenceManager's version of `cacheLemma`, which overrides call.
pub fn TheoryInferenceManager_cacheLemma<T: TheoryInferenceManager + ?Sized>(
    this: &T,
    lem: &TNode,
    _p: LemmaProperty,
) -> bool {
    let d = this.TheoryInferenceManager_data();
    let rewritten = d.base.rewrite(lem);
    if d.d_lemmasSent.contains(&rewritten) {
        return false;
    }
    d.d_lemmasSent.insert(&rewritten);
    true
}

pub struct TheoryInferenceManager_data {
    pub(crate) base: EnvObj,
    /// The theory object
    pub(crate) d_theory: Weak<dyn Theory>,
    /// Reference to the state of theory
    pub(crate) d_theoryState: Weak<dyn TheoryState>,
    /// Pointer to equality engine of the theory.
    pub(crate) d_ee: RefCell<Option<Weak<EqualityEngine>>>,
    /// Pointer to the decision manager
    pub(crate) d_decManager: RefCell<Option<Weak<DecisionManager>>>,
    /// A proof equality engine
    pub(crate) d_pfee: RefCell<Option<Weak<ProofEqEngine>>>,
    /// The proof equality engine we allocated
    pub(crate) d_pfeeAlloc: RefCell<Option<Rc<ProofEqEngine>>>,
    /// Proof generator for trusted THEORY_LEMMA steps
    #[allow(dead_code)]
    pub(crate) d_defaultPg: Option<Rc<EagerProofGenerator>>,
    /// Whether this manager caches lemmas
    pub(crate) d_cacheLemmas: bool,
    /// The keep set of this class. This set is maintained to ensure that
    /// facts and their explanations are ref-counted. Since facts and their
    /// explanations are SAT-context-dependent, this set is also
    /// SAT-context-dependent.
    pub(crate) d_keep: CDHashSet<Node>,
    /// Whether we notify the valuation of the atoms of internal facts. This is
    /// true if the quantifiers term database tracks relevant terms, since
    /// internal facts are asserted directly to the equality engine and hence do
    /// not appear in the facts of any theory.
    pub(crate) d_notifyInternalFacts: bool,
    /// A cache of all lemmas sent, which is a user-context-dependent set of
    /// nodes. Notice that this cache does not depedent on lemma property.
    pub(crate) d_lemmasSent: CDHashSet<Node>,
    /// The number of conflicts sent since the last call to reset.
    pub(crate) d_numConflicts: Cell<u32>,
    /// The number of lemmas sent since the last call to reset.
    pub(crate) d_numCurrentLemmas: Cell<u32>,
    /// The number of internal facts added since the last call to reset.
    pub(crate) d_numCurrentFacts: Cell<u32>,
    /// Statistics for conflicts sent via this inference manager.
    pub(crate) d_conflictIdStats: HistogramStat<InferenceId>,
    /// Statistics for facts sent via this inference manager.
    pub(crate) d_factIdStats: HistogramStat<InferenceId>,
    /// Statistics for lemmas sent via this inference manager.
    pub(crate) d_lemmaIdStats: HistogramStat<InferenceId>,
}

impl TheoryInferenceManager_data {
    /// Constructor, note that state should be the official state of theory t.
    ///
    /// @param t The theory this inference manager is for
    /// @param state The state of the theory
    /// @param pnm The proof node manager, which if non-null, enables proofs for
    /// this inference manager
    /// @param statsName The name of the inference manager, which is used for
    /// giving unique names for statistics,
    /// @param cacheLemmas Whether all lemmas sent using this theory inference
    /// manager are added to a user-context dependent cache. This means that
    /// only lemmas that are unique after rewriting are sent to the theory engine
    /// from this inference manager.
    pub fn new(
        env: &Rc<Env>,
        t: &Weak<dyn Theory>,
        state: &Weak<dyn TheoryState>,
        statsName: &str,
        cacheLemmas: Option<bool>,
    ) -> Self {
        let base = EnvObj::new(env);
        let sr = base.statisticsRegistry();
        let d_lemmasSent = CDHashSet::new(&base.userContext());
        // don't add true lemma
        let truen = base.nodeManager().mkConst(&true);
        d_lemmasSent.insert(&truen);
        let d_defaultPg = if env.isTheoryProofProducing() {
            let u = base.userContext();
            Some(Rc::new(EagerProofGenerator::new(
                &env.getProofNodeManager()
                    .expect("proofs without a proof node manager"),
                Some(&u),
                &format!("{statsName}EagerProofGenerator"),
            )))
        } else {
            None
        };
        let tdbmode = base.options().borrow().quantifiers().termDbMode;
        let d_notifyInternalFacts = base.logicInfo().isQuantified()
            && (tdbmode == TermDbMode::RELEVANT || tdbmode == TermDbMode::RELEVANT_ALL_DELAY);
        Self {
            d_theory: t.clone(),
            d_theoryState: state.clone(),
            d_ee: RefCell::new(None),
            d_decManager: RefCell::new(None),
            d_pfee: RefCell::new(None),
            d_pfeeAlloc: RefCell::new(None),
            d_defaultPg,
            d_cacheLemmas: cacheLemmas.unwrap_or(true),
            d_keep: CDHashSet::new(&base.context()),
            d_notifyInternalFacts,
            d_lemmasSent,
            d_numConflicts: Cell::new(0),
            d_numCurrentLemmas: Cell::new(0),
            d_numCurrentFacts: Cell::new(0),
            d_conflictIdStats: sr
                .registerHistogram(&format!("{statsName}inferencesConflict"), None),
            d_factIdStats: sr.registerHistogram(&format!("{statsName}inferencesFact"), None),
            d_lemmaIdStats: sr.registerHistogram(&format!("{statsName}inferencesLemma"), None),
            base,
        }
    }

    pub(crate) fn theory(&self) -> Rc<dyn Theory> {
        self.d_theory.get()
    }

    pub(crate) fn theoryState(&self) -> Rc<dyn TheoryState> {
        self.d_theoryState.get()
    }

    /// Reference to the output channel of the theory
    pub(crate) fn d_out(&self) -> Rc<dyn OutputChannel> {
        self.theory().getOutputChannel()
    }

    pub(crate) fn ee(&self) -> Option<Rc<EqualityEngine>> {
        self.d_ee.borrow().as_ref().map(Pointer::get)
    }

    pub(crate) fn pfee(&self) -> Option<Rc<ProofEqEngine>> {
        self.d_pfee.borrow().as_ref().map(Pointer::get)
    }
}

impl TheoryInferenceManager for TheoryInferenceManager_data {
    fn TheoryInferenceManager_data(&self) -> &TheoryInferenceManager_data {
        self
    }
}
