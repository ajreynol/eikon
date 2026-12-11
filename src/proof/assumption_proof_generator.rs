//! Port of src/proof/assumption_proof_generator.{h,cpp}.
use crate::expr::node::Node;
use crate::proof::proof_generator::ProofGenerator;
use crate::proof::proof_node::Pf;
use crate::proof::proof_node_manager::ProofNodeManager;
use std::rc::Rc;

pub struct AssumptionProofGenerator {
    d_pnm: Rc<ProofNodeManager>,
}
impl AssumptionProofGenerator {
    pub fn new(pnm: &Rc<ProofNodeManager>) -> Self {
        Self { d_pnm: pnm.clone() }
    }
}
impl ProofGenerator for AssumptionProofGenerator {
    fn getProofFor(&self, f: &Node) -> Option<Pf> {
        Some(self.d_pnm.mkAssume(f))
    }
    fn identify(&self) -> String {
        "AssumptionProofGenerator".to_string()
    }
}
