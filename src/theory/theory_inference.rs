//! Port of src/theory/theory_inference.{h,cpp}.

use std::cell::Cell;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::proof::proof_generator::ProofGenerator;
use crate::proof::trust_node::TrustNode;
use crate::theory::inference_id::InferenceId;
use crate::theory::lemma_property::LemmaProperty;
use crate::{Assert, Node};

/// A theory inference base class. This class is an abstract data structure for
/// storing pending lemmas or facts in the buffered inference manager. It can
/// be seen a single use object capturing instructions for making a single
/// call to TheoryInferenceManager for lemmas or facts.
pub trait TheoryInference {
    fn TheoryInference_data(&self) -> &TheoryInference_data;

    /// Process lemma, return the trust node to pass to
    /// TheoryInferenceManager::trustedLemma. In addition, the inference should
    /// process any internal side effects of the lemma.
    ///
    /// @param p The property of the lemma which will be passed to trustedLemma
    /// for this inference. If this call does not update p, the default value will
    /// be used.
    /// @return The trust node (of kind TrustNodeKind::LEMMA) corresponding to the
    /// lemma and its proof generator.
    fn processLemma(&self, _p: &mut LemmaProperty) -> TrustNode {
        TrustNode::null()
    }

    /// Process internal fact, return the conclusion to pass to
    /// TheoryInferenceManager::assertInternalFact. In addition, the inference
    /// should process any internal side effects of the fact.
    ///
    /// @param exp The explanation for the returned conclusion. Each node added to
    /// exp should be a (conjunction of) literals that hold in the current equality
    /// engine.
    /// @return The (possibly negated) conclusion.
    fn processFact(&self, _exp: &mut Vec<Node>, _pg: &mut Option<Rc<dyn ProofGenerator>>) -> Node {
        Node::null()
    }

    /// Get the InferenceId of this theory inference.
    fn getId(&self) -> InferenceId {
        self.TheoryInference_data().d_id.get()
    }

    /// Set the InferenceId of this theory inference.
    fn setId(&self, id: InferenceId) {
        self.TheoryInference_data().d_id.set(id);
    }
}

pub struct TheoryInference_data {
    d_id: Cell<InferenceId>,
}

impl TheoryInference_data {
    pub fn new(id: InferenceId) -> Self {
        Self {
            d_id: Cell::new(id),
        }
    }
}

/// A simple theory lemma with no side effects. Makes a single call to
/// trustedLemma in its process method.
pub struct SimpleTheoryLemma {
    base: TheoryInference_data,
    /// The lemma to send
    pub d_node: Node,
    /// The lemma property (see OutputChannel::lemma)
    pub d_property: LemmaProperty,
    /// The proof generator for this lemma, which if non-null, is wrapped in a
    /// TrustNode to be set on the output channel via trustedLemma at the time
    /// the lemma is sent. This proof generator must be able to provide a proof
    /// for d_node in the remainder of the user context.
    pub d_pg: Option<Weak<dyn ProofGenerator>>,
}

impl SimpleTheoryLemma {
    pub fn new(
        id: InferenceId,
        n: &Node,
        p: LemmaProperty,
        pg: Option<&Rc<dyn ProofGenerator>>,
    ) -> Self {
        Self {
            base: TheoryInference_data::new(id),
            d_node: n.clone(),
            d_property: p,
            d_pg: pg.map(Rc::downgrade),
        }
    }
}

impl TheoryInference for SimpleTheoryLemma {
    fn TheoryInference_data(&self) -> &TheoryInference_data {
        &self.base
    }

    /// Process lemma
    fn processLemma(&self, p: &mut LemmaProperty) -> TrustNode {
        Assert!(!self.d_node.isNull());
        *p = self.d_property;
        let pg = self.d_pg.as_ref().map(Pointer::get);
        TrustNode::mkTrustLemma(&self.d_node, pg.as_ref())
    }
}

/// A simple internal fact with no side effects. Makes a single call to
/// assertInternalFact in its process method.
pub struct SimpleTheoryInternalFact {
    base: TheoryInference_data,
    /// The lemma to send
    pub d_conc: Node,
    /// The explanation
    pub d_exp: Node,
    /// The proof generator
    pub d_pg: Option<Weak<dyn ProofGenerator>>,
}

impl SimpleTheoryInternalFact {
    pub fn new(
        id: InferenceId,
        conc: &Node,
        exp: &Node,
        pg: Option<&Rc<dyn ProofGenerator>>,
    ) -> Self {
        Self {
            base: TheoryInference_data::new(id),
            d_conc: conc.clone(),
            d_exp: exp.clone(),
            d_pg: pg.map(Rc::downgrade),
        }
    }
}

impl TheoryInference for SimpleTheoryInternalFact {
    fn TheoryInference_data(&self) -> &TheoryInference_data {
        &self.base
    }

    /// Process internal fact
    fn processFact(&self, exp: &mut Vec<Node>, pg: &mut Option<Rc<dyn ProofGenerator>>) -> Node {
        exp.push(self.d_exp.clone());
        *pg = self.d_pg.as_ref().map(Pointer::get);
        self.d_conc.clone()
    }
}
