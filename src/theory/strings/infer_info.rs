//! Port of src/theory/strings/infer_info.{h,cpp}.
//!
//! Inference information utility.
//!
//! InferInfo derives from TheoryInference, whose members it holds (`base`;
//! docs/porting.md, "Inheritance and virtual methods"). The class that
//! processes it (`d_sim`, the strings inference manager, which cvc5 points
//! to) is a `Weak`. Its processing only reads it, so it is passed by shared
//! reference, and it is shared (`Rc`) once it is pending, as the buffered
//! inference manager holds its pending inferences.

use std::collections::BTreeMap;
use std::fmt;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::proof::proof_generator::ProofGenerator;
use crate::proof::trust_node::TrustNode;
use crate::theory::inference_id::InferenceId;
use crate::theory::lemma_property::LemmaProperty;
use crate::theory::strings::theory_strings_utils::utils;
use crate::theory::theory::Theory;
use crate::theory::theory_id::THEORY_STRINGS;
use crate::theory::theory_inference::{TheoryInference, TheoryInference_data};
use crate::{Assert, Kind};

/// Length status, used for indicating the length constraints for Skolems
/// introduced by the theory of strings.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LengthStatus {
    /// The length of the Skolem should not be constrained. This should be
    /// used for Skolems whose length is already implied.
    LENGTH_IGNORE,
    /// The length of the Skolem is not specified, and should be split on.
    LENGTH_SPLIT,
    /// The length of the Skolem is exactly one.
    LENGTH_ONE,
    /// The length of the Skolem is greater than or equal to one.
    LENGTH_GEQ_ONE,
}

pub use LengthStatus::*;

/// The class that processes an inference when it is sent: the strings
/// inference manager.
pub trait InferSideEffectProcess {
    /// Process lemma
    fn processLemma(&self, ii: &InferInfo, p: &mut LemmaProperty) -> TrustNode;
    /// Called when ii is ready to be processed as a fact
    fn processFact(&self, ii: &InferInfo, pg: &mut Option<Rc<dyn ProofGenerator>>);
}

/// An inference. This is a class to track an unprocessed call to either
/// send a fact, lemma, or conflict that is waiting to be asserted to the
/// equality engine or sent on the output channel.
///
/// For the sake of proofs, the premises in InferInfo have a particular
/// ordering for many of the core strings rules, which is expected by
/// InferProofCons for constructing proofs of F_CONST, F_UNIFY, N_CONST, etc.
/// which apply to a pair of string terms t and s. At a high level, the ordering
/// expected in d_ant is:
/// (1) (multiple) literals that explain why t and s have the same prefix/suffix,
/// (2) t = s,
/// (3) (optionally) a length constraint.
/// For example, say we have:
///   { x ++ y ++ v1 = z ++ w ++ v2, x = z ++ u, u = "", len(y) = len(w) }
/// We can conclude y = w by the N_UNIFY rule from the left side. The premise
/// has the following form:
/// - (prefix up to y/w equal) x = z ++ u, u = "",
/// - (main equality) x ++ y ++ v1 = z ++ w ++ v2,
/// - (length constraint) len(y) = len(w).
pub struct InferInfo {
    base: TheoryInference_data,
    /// Pointer to the class used for processing this info
    pub d_sim: Option<Weak<dyn InferSideEffectProcess>>,
    /// Whether it is the reverse form of the above id
    pub d_idRev: bool,
    /// The conclusion
    pub d_conc: Node,
    /// The premise(s) of the inference, interpreted conjunctively. These are
    /// literals that currently hold in the equality engine.
    pub d_premises: Vec<Node>,
    /// The "new literal" premise(s) of the inference, interpreted
    /// conjunctively. These are literals that were needed to show the
    /// conclusion but do not currently hold in the equality engine. These
    /// should be a subset of d_ant. In other words, premises that are not
    /// explained are stored in *both* d_ant and d_noExplain.
    pub d_noExplain: Vec<Node>,
    /// A list of new skolems introduced as a result of this inference. They
    /// are mapped to by a length status, indicating the length constraint
    /// that can be assumed for them.
    pub d_skolems: BTreeMap<LengthStatus, Vec<Node>>,
    /// The pending phase requirements, see
    /// InferenceManager::sendPhaseRequirement.
    pub d_pendingPhase: BTreeMap<Node, bool>,
    /// The normal form pair that is cached as a result of this inference.
    pub d_nfPair: [Node; 2],
}

impl InferInfo {
    pub fn new(id: InferenceId) -> Self {
        Self {
            base: TheoryInference_data::new(id),
            d_sim: None,
            d_idRev: false,
            d_conc: Node::null(),
            d_premises: Vec::new(),
            d_noExplain: Vec::new(),
            d_skolems: BTreeMap::new(),
            d_pendingPhase: BTreeMap::new(),
            d_nfPair: [Node::null(), Node::null()],
        }
    }

    /// Is this infer info trivial? True if d_conc is true.
    pub fn isTrivial(&self) -> bool {
        Assert!(!self.d_conc.isNull());
        self.d_conc.isConst() && *self.d_conc.getConst::<bool>()
    }

    /// Does this infer info correspond to a conflict? True if d_conc is false
    /// and it has no new premises (d_noExplain).
    pub fn isConflict(&self) -> bool {
        Assert!(!self.d_conc.isNull());
        self.d_conc.isConst() && !*self.d_conc.getConst::<bool>() && self.d_noExplain.is_empty()
    }

    /// Does this infer info correspond to a "fact". A fact is an inference
    /// whose conclusion should be added as an equality or predicate to the
    /// equality engine with no new external premises (d_noExplain).
    pub fn isFact(&self) -> bool {
        Assert!(!self.d_conc.isNull());
        let atom = if self.d_conc.getKind() == Kind::NOT {
            Node::from(&self.d_conc[0])
        } else {
            self.d_conc.clone()
        };
        // we could process inferences with conjunctive conclusions as facts,
        // where the explanation is copied. However, for simplicity, we always
        // send these as lemmas. This case happens very infrequently.
        !atom.isConst()
            && <dyn Theory>::theoryOf_node(&atom, None, None) == THEORY_STRINGS
            && self.d_noExplain.is_empty()
    }

    /// Get premises
    pub fn getPremises(&self, nm: &NodeManager) -> Node {
        // d_noExplain is a subset of d_ant
        utils::mkAnd(nm, &self.d_premises)
    }

    fn sim(&self) -> Rc<dyn InferSideEffectProcess> {
        self.d_sim
            .as_ref()
            .expect("InferInfo without a processor")
            .get()
    }
}

/// cvc5 copies an InferInfo, as the solver state does its pending conflict.
impl Clone for InferInfo {
    fn clone(&self) -> Self {
        Self {
            base: TheoryInference_data::new(self.getId()),
            d_sim: self.d_sim.clone(),
            d_idRev: self.d_idRev,
            d_conc: self.d_conc.clone(),
            d_premises: self.d_premises.clone(),
            d_noExplain: self.d_noExplain.clone(),
            d_skolems: self.d_skolems.clone(),
            d_pendingPhase: self.d_pendingPhase.clone(),
            d_nfPair: self.d_nfPair.clone(),
        }
    }
}

impl TheoryInference for InferInfo {
    fn TheoryInference_data(&self) -> &TheoryInference_data {
        &self.base
    }

    /// Process lemma
    fn processLemma(&self, p: &mut LemmaProperty) -> TrustNode {
        self.sim().processLemma(self, p)
    }

    /// Process internal fact
    fn processFact(&self, exp: &mut Vec<Node>, pg: &mut Option<Rc<dyn ProofGenerator>>) -> Node {
        for ec in &self.d_premises {
            utils::flattenOp(Kind::AND, ec, exp);
        }
        self.sim().processFact(self, pg);
        self.d_conc.clone()
    }
}

/// Writes an inference info to a stream.
impl fmt::Display for InferInfo {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let list = |v: &[Node]| {
            v.iter()
                .map(|n| n.toString())
                .collect::<Vec<_>>()
                .join(", ")
        };
        write!(out, "(infer {} {}", self.getId(), self.d_conc.toString())?;
        if self.d_idRev {
            write!(out, " :rev")?;
        }
        if !self.d_premises.is_empty() {
            write!(out, " :ant ([{}])", list(&self.d_premises))?;
        }
        if !self.d_noExplain.is_empty() {
            write!(out, " :no-explain ([{}])", list(&self.d_noExplain))?;
        }
        write!(out, ")")
    }
}
