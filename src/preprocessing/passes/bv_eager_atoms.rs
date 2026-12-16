//! Port of src/preprocessing/passes/bv_eager_atoms.{h,cpp}.
//!
//! Wrap assertions in BITVECTOR_EAGER_ATOM nodes.
//!
//! This preprocessing pass wraps all assertions in BITVECTOR_EAGER_ATOM
//! nodes and allows to use eager bit-blasting in the BV solver.

use std::rc::Rc;

use crate::expr::node::Node;
use crate::preprocessing::assertion_pipeline::AssertionPipeline;
use crate::preprocessing::preprocessing_pass::{
    PreprocessingPass, PreprocessingPass_data, PreprocessingPassResult,
};
use crate::preprocessing::preprocessing_pass_context::PreprocessingPassContext;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::Pf;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::{Assert, Kind, ProofRule};

/// A proof generator for turning formulas F into (BITVECTOR_EAGER_ATOM F).
pub struct BVEagerAtomProofGenerator {
    base: EnvObj,
}

impl BVEagerAtomProofGenerator {
    pub fn new(env: &Rc<Env>) -> Self {
        Self {
            base: EnvObj::new(env),
        }
    }
}

impl ProofGenerator for BVEagerAtomProofGenerator {
    /// Proves (BITVECTOR_EAGER_ATOM F) from F via:
    ///
    /// ```text
    ///     ---------------------------- BV_EAGER_ATOM
    ///     (BITVECTOR_EAGER_ATOM F) = F
    ///     ---------------------------- SYMM
    ///     F = (BITVECTOR_EAGER_ATOM F)
    /// ```
    fn getProofFor(&self, fact: &Node) -> Option<Pf> {
        Assert!(
            fact.getKind() == Kind::EQUAL
                && fact[1].getKind() == Kind::BITVECTOR_EAGER_ATOM
                && fact[1][0] == fact[0]
        );
        let pnm = self
            .base
            .env()
            .getProofNodeManager()
            .expect("a proof without a proof node manager");
        let cdp = CDProof::new(&pnm, None, "CDProof", true);
        let eq = fact[1].eqNode(&fact[0]);
        cdp.addStep(
            &eq,
            ProofRule::BV_EAGER_ATOM,
            &[],
            &[Node::from(&fact[1])],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        Some(cdp.getProofFor(fact))
    }

    /// identify
    fn identify(&self) -> String {
        "BVEagerAtomProofGenerator".to_owned()
    }
}

pub struct BvEagerAtoms {
    base: PreprocessingPass_data,
    d_proof: Option<Rc<dyn ProofGenerator>>,
}

impl BvEagerAtoms {
    pub fn new(preprocContext: &Rc<PreprocessingPassContext>) -> Self {
        let base = PreprocessingPass_data::new(preprocContext, "bv-eager-atoms");
        let produceProofs = base.base.options().borrow().smt().produceProofs;
        let d_proof: Option<Rc<dyn ProofGenerator>> = if produceProofs {
            Some(Rc::new(BVEagerAtomProofGenerator::new(&base.base.env())))
        } else {
            None
        };
        Self { base, d_proof }
    }
}

impl PreprocessingPass for BvEagerAtoms {
    fn PreprocessingPass_data(&self) -> &PreprocessingPass_data {
        &self.base
    }

    fn applyInternal(
        &self,
        assertionsToPreprocess: &mut AssertionPipeline,
    ) -> PreprocessingPassResult {
        let nm = self.base.base.nodeManager();
        for i in 0..assertionsToPreprocess.size() {
            let atom = assertionsToPreprocess[i].clone();
            if atom.isConst() {
                // don't bother making true/false into atoms
                continue;
            }
            let eager_atom = nm.mkNode(Kind::BITVECTOR_EAGER_ATOM, &atom);
            assertionsToPreprocess.replace(i, &eager_atom, self.d_proof.as_ref(), None);
        }
        PreprocessingPassResult::NO_CONFLICT
    }
}
