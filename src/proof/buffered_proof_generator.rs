//! Port of src/proof/buffered_proof_generator.{h,cpp}.
//!
//! Context-dependent steps, generated on demand. The shared manager replaces
//! the not-yet-ported Env lookup. Shared premise assumptions are optional.
//! Tracing is omitted.

use crate::DebugUnhandled;
use crate::context::cdhashmap::CDHashMap;
use crate::context::context::Context;
use crate::expr::node::Node;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::Pf;
use crate::proof::proof_node_manager::ProofNodeManager;
use crate::proof::proof_step_buffer::ProofStep;
use std::rc::Rc;

pub struct BufferedProofGenerator {
    d_facts: CDHashMap<Node, Option<Rc<ProofStep>>>,
    d_mkUniqueAssume: bool,
    d_autoSymm: bool,
    d_assumptionsToPfNodes: CDHashMap<Node, Option<Pf>>,
    d_pnm: Rc<ProofNodeManager>,
}
impl BufferedProofGenerator {
    pub fn new(
        pnm: &Rc<ProofNodeManager>,
        c: &Context,
        mkUniqueAssume: bool,
        autoSymm: bool,
    ) -> Self {
        Self {
            d_facts: CDHashMap::new(c),
            d_mkUniqueAssume: mkUniqueAssume,
            d_autoSymm: autoSymm,
            d_assumptionsToPfNodes: CDHashMap::new(c),
            d_pnm: pnm.clone(),
        }
    }
    pub fn addStep(&self, fact: &Node, ps: ProofStep, opolicy: CDPOverwrite) -> bool {
        if opolicy != CDPOverwrite::ALWAYS {
            if self.d_facts.find(fact).is_some() {
                return false;
            }
            // This insertion check considers symmetry even with autoSymm=false,
            // as in cvc5; that flag only controls lookup and proof construction.
            let sym = CDProof::getSymmFact(fact);
            if !sym.isNull() && self.d_facts.find(&sym).is_some() {
                return false;
            }
        }
        self.d_facts.insert(fact, &Some(Rc::new(ps)));
        true
    }
}
impl ProofGenerator for BufferedProofGenerator {
    fn getProofFor(&self, fact: &Node) -> Option<Pf> {
        let entry = if let Some(e) = self.d_facts.find(fact) {
            e
        } else {
            if !self.d_autoSymm {
                return None;
            }
            let sym = CDProof::getSymmFact(fact);
            if sym.isNull() {
                DebugUnhandled!("BufferedProofGenerator: no step");
                return None;
            }
            let Some(e) = self.d_facts.find(&sym) else {
                DebugUnhandled!("BufferedProofGenerator: no symmetric step");
                return None;
            };
            e
        };
        let proven = entry.getKey().clone();
        let step = entry.get().as_ref().unwrap().clone();
        let cdp = CDProof::new(&self.d_pnm, None, "CDProof", self.d_autoSymm);
        if self.d_mkUniqueAssume {
            for n in &step.d_children {
                if let Some(pf) = self
                    .d_assumptionsToPfNodes
                    .find(n)
                    .and_then(|e| e.get().clone())
                {
                    cdp.addProof(&pf, CDPOverwrite::ASSUME_ONLY, false);
                } else {
                    let pf = cdp.getProofFor(n);
                    self.d_assumptionsToPfNodes.insert(n, &Some(pf));
                }
            }
        }
        // cvc5 labels the original step with the requested orientation.
        // See "Buffered proof generation assigns a reversed conclusion to the
        // original step" in docs/cvc5-changes.md. Prove its stored conclusion
        // first, then let CDProof generate the requested symmetry.
        cdp.addStep_step(
            &proven,
            &step,
            self.d_mkUniqueAssume,
            CDPOverwrite::ASSUME_ONLY,
        );
        Some(cdp.getProofFor(fact))
    }
    fn hasProofFor(&self, fact: &Node) -> bool {
        if self.d_facts.find(fact).is_some() {
            return true;
        }
        if !self.d_autoSymm {
            return false;
        }
        let sym = CDProof::getSymmFact(fact);
        !sym.isNull() && self.d_facts.find(&sym).is_some()
    }
    fn identify(&self) -> String {
        "BufferedProofGenerator".to_string()
    }
}

impl Drop for BufferedProofGenerator {
    fn drop(&mut self) {
        // cvc5 destroys the assumption cache before its buffered facts.
        self.d_assumptionsToPfNodes.clear();
        self.d_facts.clear();
    }
}
