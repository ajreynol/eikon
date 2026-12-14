//! Port of src/preprocessing/passes/rewrite.{h,cpp}.
//!
//! The rewrite preprocessing pass.
//!
//! Calls the rewriter on every assertion.

use std::rc::Rc;

use crate::preprocessing::assertion_pipeline::AssertionPipeline;
use crate::preprocessing::preprocessing_pass::{
    PreprocessingPass, PreprocessingPass_data, PreprocessingPassResult,
};
use crate::preprocessing::preprocessing_pass_context::PreprocessingPassContext;
use crate::proof::proof_generator::ProofGenerator;
use crate::proof::rewrite_proof_generator::RewriteProofGenerator;

pub struct Rewrite {
    base: PreprocessingPass_data,
    /// The proof generator if proofs are enabled
    d_proof: Option<Rc<dyn ProofGenerator>>,
}

impl Rewrite {
    pub fn new(preprocContext: &Rc<PreprocessingPassContext>) -> Self {
        let base = PreprocessingPass_data::new(preprocContext, "rewrite");
        let env = base.base.env();
        let d_proof = if base.base.options().borrow().smt().produceProofs {
            Some(Rc::new(RewriteProofGenerator::new(&env, None)) as Rc<dyn ProofGenerator>)
        } else {
            None
        };
        Self { base, d_proof }
    }
}

impl PreprocessingPass for Rewrite {
    fn PreprocessingPass_data(&self) -> &PreprocessingPass_data {
        &self.base
    }

    fn applyInternal(
        &self,
        assertionsToPreprocess: &mut AssertionPipeline,
    ) -> PreprocessingPassResult {
        for i in 0..assertionsToPreprocess.size() {
            let ar = self.base.base.rewrite(&assertionsToPreprocess[i]);
            assertionsToPreprocess.replace(i, &ar, self.d_proof.as_ref(), None);
            if assertionsToPreprocess.isInConflict() {
                return PreprocessingPassResult::CONFLICT;
            }
        }
        PreprocessingPassResult::NO_CONFLICT
    }
}
