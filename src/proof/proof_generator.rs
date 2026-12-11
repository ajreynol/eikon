//! Port of src/proof/proof_generator.{h,cpp}.
//!
//! Generator interface and proof-import policy. Tracing is omitted.

use crate::expr::node::Node;
use crate::proof::proof::CDProof;
use crate::proof::proof_node::Pf;
use crate::{DebugUnhandled, Unreachable};
use std::fmt;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum CDPOverwrite {
    ALWAYS,
    ASSUME_ONLY,
    NEVER,
}
impl fmt::Display for CDPOverwrite {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out, "{self:?}")
    }
}

pub trait ProofGenerator {
    fn getProofFor(&self, _f: &Node) -> Option<Pf> {
        Unreachable!(
            "ProofGenerator::getProofFor: {} has no implementation",
            self.identify()
        );
    }
    fn addProofTo(&self, f: &Node, pf: &CDProof, opolicy: CDPOverwrite, doCopy: bool) -> bool {
        if let Some(apf) = self.getProofFor(f) {
            if pf.addProof(&apf, opolicy, doCopy) {
                return true;
            }
        } else {
            DebugUnhandled!("Failed to get proof from generator");
        }
        false
    }
    fn hasProofFor(&self, _f: &Node) -> bool {
        true
    }
    fn identify(&self) -> String;
}
