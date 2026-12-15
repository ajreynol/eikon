//! Port of src/theory/datatypes/inference_manager.{h,cpp}.
//!
//! Datatypes inference manager.
//!
//! It derives from InferenceManagerBuffered, so it holds that class's members
//! (`base`) and implements its trait and TheoryInferenceManager's
//! (docs/porting.md, "Inheritance and virtual methods"). It is made in an
//! `Rc` that knows itself (`d_this`), which the DatatypesInferences it makes
//! point to; the theory, which owns it, is a `Weak`. Its friend
//! DatatypesInference reaches `processDtLemma` and `processDtFact`, which are
//! `pub(crate)`.
//!
//! `dtInferAsLemmas` is expert, and false in safe mode, so its branch of
//! `addPendingInference` is left out (docs/porting.md, "Safe mode decides
//! the scope"). Trace output is omitted, as in the safe build.

use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::node::{Node, TNode};
use crate::proof::eager_proof_generator::EagerProofGenerator;
use crate::proof::proof_generator::ProofGenerator;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::theory::datatypes::infer_proof_cons::InferProofCons;
use crate::theory::datatypes::inference::DatatypesInference;
use crate::theory::datatypes::theory_datatypes::TheoryDatatypes;
use crate::theory::inference_id::InferenceId;
use crate::theory::inference_manager_buffered::{
    InferenceManagerBuffered, InferenceManagerBuffered_data,
    InferenceManagerBuffered_notifyInConflict,
};
use crate::theory::lemma_property::LemmaProperty;
use crate::theory::theory::Theory;
use crate::theory::theory_inference_manager::{
    TheoryInferenceManager, TheoryInferenceManager_data,
};
use crate::theory::theory_state::TheoryState;
use crate::{Assert, Kind};

/// The datatypes inference manager, which uses the above class for
/// inferences.
pub struct InferenceManager {
    base: InferenceManagerBuffered_data,
    /// eikon: this inference manager, which the inferences it makes point to.
    d_this: Weak<InferenceManager>,
    /// The theory of datatypes, which owns this inference manager
    d_dt: Weak<TheoryDatatypes>,
    /// The false node
    d_false: Node,
    /// The inference to proof converter
    d_ipc: Option<Rc<InferProofCons>>,
    /// An eager proof generator for lemmas
    d_lemPg: Option<Rc<EagerProofGenerator>>,
}

impl InferenceManager {
    pub fn new(
        env: &Rc<Env>,
        t: &Weak<TheoryDatatypes>,
        state: &Weak<dyn TheoryState>,
    ) -> Rc<Self> {
        Rc::new_cyclic(|this: &Weak<InferenceManager>| {
            let theory: Weak<dyn Theory> = t.clone();
            let base = InferenceManagerBuffered_data::new(
                env,
                &theory,
                state,
                "theory::datatypes::",
                None,
            );
            let eo = &base.base.base;
            let isProofEnabled = env.isTheoryProofProducing();
            let d_ipc = if isProofEnabled {
                Some(Rc::new(InferProofCons::new(env, Some(&eo.context()))))
            } else {
                None
            };
            let d_lemPg = if isProofEnabled {
                let pnm = env
                    .getProofNodeManager()
                    .expect("proofs without a proof node manager");
                Some(Rc::new(EagerProofGenerator::new(
                    &pnm,
                    Some(&eo.userContext()),
                    "datatypes::lemPg",
                )))
            } else {
                None
            };
            let d_false = eo.nodeManager().mkConst(&false);
            Self {
                base,
                d_this: this.clone(),
                d_dt: t.clone(),
                d_false,
                d_ipc,
                d_lemPg,
            }
        })
    }

    /// Add pending inference, which may be processed as either a fact or
    /// a lemma based on mustCommunicateFact in DatatypesInference above.
    ///
    /// @param conc The conclusion of the inference
    /// @param exp The explanation of the inference
    /// @param id The inference, used for stats and as a hint for constructing
    /// the proof of (conc => exp)
    /// @param forceLemma Whether this inference *must* be processed as a
    /// lemma. Otherwise, it may be processed as a fact or lemma based on
    /// mustCommunicateFact.
    pub fn addPendingInference(
        &self,
        conc: &Node,
        id: InferenceId,
        exp: &Node,
        forceLemma: Option<bool>,
    ) {
        // if we are forcing the inference to be processed as a lemma, or if
        // the inference must be sent as a lemma based on the policy in
        // mustCommunicateFact.
        let inf = Rc::new(DatatypesInference::new(&self.d_this, conc, exp, Some(id)));
        if forceLemma.unwrap_or(false) || DatatypesInference::mustCommunicateFact(conc, exp) {
            self.base.d_pendingLem.borrow_mut().push(inf);
        } else {
            self.base.d_pendingFact.borrow_mut().push(inf);
        }
    }

    /// Process the current lemmas and facts. This is a custom method that can
    /// be seen as overriding the behavior of calling both doPendingLemmas and
    /// doPendingFacts. It determines whether facts should be sent as lemmas
    /// or processed internally.
    pub fn process(&self) {
        // if we are in conflict, immediately reset and clear pending
        if self.base.base.theoryState().isInConflict() {
            self.reset();
            self.clearPending();
            return;
        }
        // process pending lemmas, used infrequently, only for definitional
        // lemmas
        self.doPendingLemmas();
        // now process the pending facts
        self.doPendingFacts();
    }

    /// Send lemma immediately on the output channel
    pub fn sendDtLemma(&self, lem: &Node, id: InferenceId, p: Option<LemmaProperty>) -> bool {
        if self.isProofEnabled() {
            let trn = self.processDtLemma(lem, &Node::null(), id);
            return self.trustedLemma(&trn, id, None);
        }
        // otherwise send as a normal lemma directly
        self.lemma(&TNode::from(lem), id, p)
    }

    /// Send conflict immediately on the output channel
    pub fn sendDtConflict(&self, conf: &[Node], id: InferenceId) {
        if self.isProofEnabled() {
            let exp = self.base.base.base.nodeManager().mkAnd(conf);
            self.prepareDtInference(&self.d_false, &exp, id, self.d_ipc.as_ref());
        }
        let pg: Option<Rc<dyn ProofGenerator>> =
            self.d_ipc.clone().map(|p| p as Rc<dyn ProofGenerator>);
        self.conflictExp_generator(id, conf, pg.as_ref());
    }

    /// Process datatype inference as a lemma
    pub(crate) fn processDtLemma(&self, conc: &Node, exp: &Node, id: InferenceId) -> TrustNode {
        // set up a proof constructor
        let mut ipcl: Option<Rc<InferProofCons>> = None;
        if self.isProofEnabled() {
            ipcl = Some(Rc::new(InferProofCons::new(
                &self.base.base.base.env(),
                None,
            )));
        }
        let conc = self.prepareDtInference(conc, exp, id, ipcl.as_ref());
        // send it as a lemma
        let lem = if !exp.isNull() && !exp.isConst() {
            self.base
                .base
                .base
                .nodeManager()
                .mkNode(Kind::IMPLIES, (exp, &conc))
        } else {
            conc.clone()
        };
        if self.isProofEnabled() {
            // store its proof
            let ipcl = ipcl.expect("a proof constructor");
            let pbody = ipcl.getProofFor(&conc).expect("a proof of the lemma");
            let mut pn = pbody.clone();
            if !exp.isNull() && !exp.isConst() {
                let mut expv: Vec<Node> = vec![exp.clone()];
                pn = self
                    .base
                    .base
                    .base
                    .env()
                    .getProofNodeManager()
                    .expect("a proof node manager")
                    .mkScope(&pbody, &mut expv, true, false, &Node::null())
                    .expect("a proof of the lemma");
            }
            let lemPg = self.d_lemPg.as_ref().expect("a lemma proof generator");
            lemPg.setProofFor(&lem, &pn);
        }
        let pg: Option<Rc<dyn ProofGenerator>> =
            self.d_lemPg.clone().map(|p| p as Rc<dyn ProofGenerator>);
        TrustNode::mkTrustLemma(&lem, pg.as_ref())
    }

    /// Process datatype inference as a fact
    pub(crate) fn processDtFact(
        &self,
        conc: &Node,
        exp: &Node,
        id: InferenceId,
        pg: &mut Option<Rc<dyn ProofGenerator>>,
    ) -> Node {
        *pg = self.d_ipc.clone().map(|p| p as Rc<dyn ProofGenerator>);
        self.prepareDtInference(conc, exp, id, self.d_ipc.as_ref())
    }

    /// Helper function for the above methods. Returns the conclusion, which
    /// may be modified so that it is compatible with proofs. If proofs are
    /// enabled, it ensures the proof constructor is ready to provide a proof
    /// of (=> exp conc).
    ///
    /// In particular, if conc is a Boolean equality, it is rewritten. This is
    /// to ensure that we do not assert equalities of the form (= t true)
    /// or (= t false) to the equality engine, which have a reserved internal
    /// status for proof generation. If this is not done, then it is possible
    /// to have proofs with missing connections and hence free assumptions.
    fn prepareDtInference(
        &self,
        conc: &Node,
        exp: &Node,
        id: InferenceId,
        ipc: Option<&Rc<InferProofCons>>,
    ) -> Node {
        if id == InferenceId::DATATYPES_INST {
            // Mark the equivalence class as instantiated. Note this method is
            // the single point through which all datatypes inferences pass
            // when they are sent, either as a lemma (processDtLemma) or as an
            // internal fact (processDtFact). Marking the equivalence class
            // here, and not when the inference was computed, guarantees that
            // it is marked as instantiated if and only if the inference of
            // the instantiate rule was sent. In particular, if the inference
            // is discarded while still pending, e.g. when a conflict is
            // raised, then the equivalence class is left unmarked and we will
            // apply the instantiate rule to it again. See issue #12794.
            Assert!(conc.getKind() == Kind::EQUAL);
            self.d_dt.get().notifyInstantiate(&conc[0]);
        }
        if self.isProofEnabled() {
            let ipc = ipc.expect("a proof constructor");
            // If proofs are enabled, notify the proof constructor.
            // Notice that we have to reconstruct a datatypes inference here.
            // This is because the inference in the pending vector may be
            // destroyed as we are processing this inference, if we triggered
            // to backtrack based on the call below, since it is a unique
            // pointer.
            let di = Rc::new(DatatypesInference::new(&self.d_this, conc, exp, Some(id)));
            ipc.notifyFact(&di);
        }
        conc.clone()
    }
}

impl TheoryInferenceManager for InferenceManager {
    fn TheoryInferenceManager_data(&self) -> &TheoryInferenceManager_data {
        &self.base.base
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
