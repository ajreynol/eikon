//! Port of src/theory/datatypes/inference.{h,cpp}.
//!
//! Datatypes inference.
//!
//! DatatypesInference derives from SimpleTheoryInternalFact, whose members it
//! holds (`base`; docs/porting.md, "Inheritance and virtual methods"). Its
//! inference manager, which cvc5 points to, is a `Weak`.

use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::node::Node;
use crate::proof::proof_generator::ProofGenerator;
use crate::proof::trust_node::TrustNode;
use crate::theory::datatypes::inference_manager::InferenceManager;
use crate::theory::inference_id::InferenceId;
use crate::theory::lemma_property::LemmaProperty;
use crate::theory::theory_inference::{
    SimpleTheoryInternalFact, TheoryInference, TheoryInference_data,
};
use crate::{Assert, Kind};

/// A custom inference class. The main feature of this class is that it
/// dynamically decides whether to process itself as a fact or as a lemma,
/// based on the mustCommunicateFact method below.
pub struct DatatypesInference {
    pub base: SimpleTheoryInternalFact,
    /// Pointer to the inference manager
    d_im: Weak<InferenceManager>,
}

impl DatatypesInference {
    pub fn new(
        im: &Weak<InferenceManager>,
        conc: &Node,
        exp: &Node,
        i: Option<InferenceId>,
    ) -> Self {
        let i = i.unwrap_or(InferenceId::UNKNOWN);
        let ret = Self {
            base: SimpleTheoryInternalFact::new(i, conc, exp, None),
            d_im: im.clone(),
        };
        // false is not a valid explanation
        Assert!(
            ret.base.d_exp.isNull()
                || !ret.base.d_exp.isConst()
                || *ret.base.d_exp.getConst::<bool>()
        );
        ret
    }

    /// Must communicate fact method.
    /// The datatypes decision procedure makes "internal" inferences :
    ///  (1) Unification : C( t1...tn ) = C( s1...sn ) => ti = si
    ///  (2) Label : ~is_C1(t) ... ~is_C{i-1}(t) ~is_C{i+1}(t) ... ~is_Cn(t) =>
    /// is_Ci( t )
    ///  (3) Instantiate : is_C( t ) => t = C( sel_1( t ) ... sel_n( t ) )
    ///  (4) collapse selector : S( C( t1...tn ) ) = t'
    ///  (5) collapse term size : size( C( t1...tn ) ) = 1 + size( t1 ) + ... +
    /// size( tn )
    ///  (6) non-negative size : 0 <= size(t)
    /// This method returns true if the fact must be sent out as a lemma. If it
    /// returns false, then we assert the fact internally. We return true for
    /// (6) and OR conclusions. We also return true if the option
    /// dtInferAsLemmas is set to true.
    pub fn mustCommunicateFact(n: &Node, _exp: &Node) -> bool {
        // Note that equalities due to instantiate are forced as lemmas if
        // necessary as they are created. This ensures that terms are shared
        // with external theories when necessary. We send the lemma here only
        // if the conclusion has kind LEQ (for datatypes size) or OR. Notice
        // that all equalities are kept internal, apart from those forced as
        // lemmas via instantiate.
        n.getKind() == Kind::LEQ || n.getKind() == Kind::OR
    }
}

impl TheoryInference for DatatypesInference {
    fn TheoryInference_data(&self) -> &TheoryInference_data {
        self.base.TheoryInference_data()
    }

    /// Process lemma
    fn processLemma(&self, _p: &mut LemmaProperty) -> TrustNode {
        // we don't pass lemma property p currently, as it is always default
        self.d_im
            .get()
            .processDtLemma(&self.base.d_conc, &self.base.d_exp, self.getId())
    }

    /// Process internal fact
    fn processFact(&self, exp: &mut Vec<Node>, pg: &mut Option<Rc<dyn ProofGenerator>>) -> Node {
        // add to the explanation vector if applicable (when non-trivial)
        if !self.base.d_exp.isNull() && !self.base.d_exp.isConst() {
            exp.push(self.base.d_exp.clone());
        }
        self.d_im
            .get()
            .processDtFact(&self.base.d_conc, &self.base.d_exp, self.getId(), pg)
    }
}
