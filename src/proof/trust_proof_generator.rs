//! Port of src/proof/trust_proof_generator.{h,cpp}.
//! Single TRUST-step generation. The manager replaces the Env lookup.

use crate::Node;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::Pf;
use crate::proof::proof_node_manager::ProofNodeManager;
use crate::proof::trust_id::TrustId;
use std::rc::Rc;

pub struct TrustProofGenerator {
    d_pnm: Rc<ProofNodeManager>,
    d_tid: TrustId,
    d_pargs: Vec<Node>,
}
impl TrustProofGenerator {
    pub fn new(pnm: &Rc<ProofNodeManager>, id: TrustId, args: &[Node]) -> Self {
        Self {
            d_pnm: pnm.clone(),
            d_tid: id,
            d_pargs: args.to_vec(),
        }
    }
}
impl ProofGenerator for TrustProofGenerator {
    fn getProofFor(&self, fact: &Node) -> Option<Pf> {
        let cdp = CDProof::new(&self.d_pnm, None, "CDProof", true);
        cdp.addTrustedStep(
            fact,
            self.d_tid,
            &[],
            &self.d_pargs,
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        Some(cdp.getProofFor(fact))
    }
    fn identify(&self) -> String {
        "TrustProofGenerator".to_string()
    }
}
impl Drop for TrustProofGenerator {
    fn drop(&mut self) {
        while self.d_pargs.pop().is_some() {}
    }
}
