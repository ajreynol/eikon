//! Port of src/theory/sets/inference_manager.{h,cpp}.
//!
//! The sets inference manager. It derives from InferenceManagerBuffered, so
//! it holds that class's members (`base`) and implements its trait and
//! TheoryInferenceManager's (docs/porting.md, "Inheritance and virtual
//! methods"). Its state, which the theory owns, is a `Weak`. The overloads of
//! `assertInference` take suffixes; the default `inferType` is an `Option`.
//!
//! Left out:
//! - the overloads of `assertInference` whose conclusion is a vector, and
//!   the argument `reqPol` of `split`, which only the cardinality solver and
//!   the operators that safe mode excludes use (docs/porting.md, "Safe mode
//!   decides the scope");
//! - the part of `assertFactRec` after its first branch, which runs only
//!   when `inferType` is -1, which no caller passes, so that every inference
//!   goes to the first branch, and is sent as a lemma (docs/cvc5-changes.md,
//!   "Code that nothing reaches").
//!
//! Trace output is omitted, as in the safe build.

use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::node::{Node, TNode};
use crate::proof::proof_generator::ProofGenerator;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::theory::inference_id::InferenceId;
use crate::theory::inference_manager_buffered::{
    InferenceManagerBuffered, InferenceManagerBuffered_data,
    InferenceManagerBuffered_notifyInConflict,
};
use crate::theory::lemma_property::LemmaProperty;
use crate::theory::sets::infer_proof_cons::InferProofCons;
use crate::theory::sets::solver_state::SolverState;
use crate::theory::sets::theory_sets_rewriter::TheorySetsRewriter;
use crate::theory::theory::Theory;
use crate::theory::theory_inference_manager::{
    TheoryInferenceManager, TheoryInferenceManager_data,
};
use crate::theory::theory_state::TheoryState;
use crate::{Assert, Kind};

/// Inference manager
///
/// This class manages inferences produced by the theory of sets. It manages
/// whether inferences are processed as external lemmas on the output channel
/// of theory of sets or internally as literals asserted to the equality
/// engine of theory of sets. The latter literals are referred to as "facts".
pub struct InferenceManager {
    base: InferenceManagerBuffered_data,
    /// constants
    d_true: Node,
    d_false: Node,
    /// Reference to the state object for the theory of sets. We store the
    /// (derived) state here, since it has additional methods required in this
    /// class.
    d_state: Weak<SolverState>,
    /// The inference to proof converter
    d_ipc: Option<Rc<InferProofCons>>,
}

impl InferenceManager {
    pub fn new(
        env: &Rc<Env>,
        t: &Weak<dyn Theory>,
        tr: &Weak<TheorySetsRewriter>,
        s: &Weak<SolverState>,
    ) -> Self {
        let state: Weak<dyn TheoryState> = s.clone();
        let base = InferenceManagerBuffered_data::new(env, t, &state, "theory::sets::", None);
        let d_ipc = if env.isTheoryProofProducing() {
            Some(Rc::new(InferProofCons::new(env, tr)))
        } else {
            None
        };
        let nm = base.base.base.nodeManager();
        Self {
            d_true: nm.mkConst(&true),
            d_false: nm.mkConst(&false),
            base,
            d_state: s.clone(),
            d_ipc,
        }
    }

    /// The inference to proof converter, as a proof generator.
    fn ipc(&self) -> Option<Rc<dyn ProofGenerator>> {
        self.d_ipc.clone().map(|p| p as Rc<dyn ProofGenerator>)
    }

    /// Add facts corresponding to ( exp => fact ) via calls to the assertFact
    /// method of TheorySetsPrivate.
    ///
    /// The portions of fact that were unable to be processed as facts are
    /// added to the data member d_pendingLemmas.
    ///
    /// The argument inferType is used for overriding the policy on whether
    /// fact is processed as a lemma, where inferType=1 forces fact to be
    /// set as a lemma, and inferType=-1 forces fact to be processed as a fact
    /// (if possible).
    pub fn assertInference(
        &self,
        fact: &Node,
        id: InferenceId,
        exp: &Node,
        inferType: Option<i32>,
    ) {
        self.assertFactRec(fact, id, exp, inferType.unwrap_or(0));
    }

    /// same as above, where exp is interpreted as a conjunction
    pub fn assertInference_exps(
        &self,
        fact: &Node,
        id: InferenceId,
        exp: &[Node],
        inferType: Option<i32>,
    ) {
        let exp_n = if exp.is_empty() {
            self.d_true.clone()
        } else if exp.len() == 1 {
            exp[0].clone()
        } else {
            self.base.base.base.nodeManager().mkNode(Kind::AND, exp)
        };
        self.assertInference(fact, id, &exp_n, inferType);
    }

    /// Immediately send a conflict with inference identifier id.
    pub fn assertSetsConflict(&self, conf: &Node, id: InferenceId) {
        if let Some(ipc) = &self.d_ipc {
            ipc.notifyConflict(conf, id);
        }
        let trn = TrustNode::mkTrustConflict(conf, self.ipc().as_ref());
        self.trustedConflict(&trn, id);
    }

    /// Immediately assert an internal fact with the default handling of
    /// proofs.
    pub fn assertSetsFact(&self, atom: &Node, polarity: bool, id: InferenceId, exp: &Node) -> bool {
        let conc = if polarity {
            atom.clone()
        } else {
            atom.notNode()
        };
        // notify before asserting below, since that call may induce a conflict
        // which needs immediate explanation.
        if let Some(ipc) = &self.d_ipc {
            ipc.notifyFact(&conc, exp, id);
        }
        self.assertInternalFact_generator(
            &TNode::from(atom),
            polarity,
            id,
            std::slice::from_ref(exp),
            self.ipc().as_ref(),
        )
    }

    /// flush the splitting lemma ( n OR (NOT n) )
    pub fn split(&self, n: &Node, id: InferenceId) {
        let n = self.base.base.base.rewrite(n);
        let lem = self
            .base
            .base
            .base
            .nodeManager()
            .mkNode(Kind::OR, (&n, &n.negate()));
        // send the lemma
        self.lemma(&TNode::from(&lem), id, None);
    }

    /// Immediately send lemma lem, which is an axiom with no explanation, with
    /// the default handling of proofs.
    pub fn sendAxiomLemma(&self, lem: &Node, id: InferenceId) {
        if let Some(ipc) = &self.d_ipc {
            ipc.notifyLemma(lem, id);
        }
        self.trustedLemma(&TrustNode::mkTrustLemma(lem, self.ipc().as_ref()), id, None);
    }

    /// Assert fact recursive
    ///
    /// This is a helper function for assertInference, which calls assertFact
    /// in theory of sets and adds to d_pendingLemmas based on fact.
    /// The argument inferType determines the policy on whether fact is
    /// processed as a fact or as a lemma (see assertInference above).
    fn assertFactRec(&self, fact: &Node, id: InferenceId, exp: &Node, inferType: i32) -> bool {
        // should we send this fact out as a lemma?
        // eikon: no caller passes -1 (see the header)
        Assert!(inferType != -1);
        if self.d_state.get().isEntailed(fact, true) {
            return false;
        }
        self.setupAndAddPendingLemma(exp, fact, id);
        true
    }

    /// Add (=> exp conc) to the list of pending lemmas, and setup proof
    /// production for this lemma.
    ///
    /// @param exp The explanation.
    /// @param conc The conclusion.
    /// @param id The associated inference identifier.
    fn setupAndAddPendingLemma(&self, exp: &Node, conc: &Node, id: InferenceId) {
        if *conc == self.d_false {
            if let Some(ipc) = &self.d_ipc {
                ipc.notifyConflict(exp, id);
            }
            let trn = TrustNode::mkTrustConflict(exp, self.ipc().as_ref());
            self.trustedConflict(&trn, id);
            return;
        }
        let mut lem = conc.clone();
        if *exp != self.d_true {
            lem = self
                .base
                .base
                .base
                .nodeManager()
                .mkNode(Kind::IMPLIES, (exp, conc));
        }
        if let Some(ipc) = &self.d_ipc {
            ipc.notifyLemma(&lem, id);
        }
        self.addPendingLemma(
            &lem,
            id,
            Some(LemmaProperty::NONE),
            self.ipc().as_ref(),
            None,
        );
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
