//! Port of src/preprocessing/passes/theory_preprocess.{h,cpp}.
//!
//! The TheoryPreprocess preprocessing pass.
//!
//! Calls Theory::preprocess(...) on every assertion of the formula.

use std::rc::Rc;

use crate::preprocessing::assertion_pipeline::AssertionPipeline;
use crate::preprocessing::preprocessing_pass::{
    PreprocessingPass, PreprocessingPass_data, PreprocessingPassResult,
};
use crate::preprocessing::preprocessing_pass_context::PreprocessingPassContext;
use crate::proof::trust_id::TrustId;
use crate::theory::skolem_lemma::SkolemLemma;
use crate::util::resource_manager::Resource;

pub struct TheoryPreprocess {
    base: PreprocessingPass_data,
}

impl TheoryPreprocess {
    pub fn new(preprocContext: &Rc<PreprocessingPassContext>) -> Self {
        Self {
            base: PreprocessingPass_data::new(preprocContext, "theory-preprocess"),
        }
    }
}

impl PreprocessingPass for TheoryPreprocess {
    fn PreprocessingPass_data(&self) -> &PreprocessingPass_data {
        &self.base
    }

    fn applyInternal(&self, assertions: &mut AssertionPipeline) -> PreprocessingPassResult {
        let preprocContext = self.base.preprocContext();
        preprocContext.spendResource(Resource::PreprocessStep);

        let propEngine = preprocContext.getPropEngine();
        // Remove all of the ITE occurrences and normalize
        for i in 0..assertions.size() {
            let assertion = assertions[i].clone();
            let mut newAsserts: Vec<SkolemLemma> = Vec::new();
            let trn = propEngine.preprocess(&assertion, &mut newAsserts);
            if !trn.isNull() {
                // process
                assertions.replaceTrusted(i, &trn, Some(TrustId::THEORY_PREPROCESS));
                if assertions.isInConflict() {
                    return PreprocessingPassResult::CONFLICT;
                }
            }
            for lem in &newAsserts {
                let size = assertions.size();
                assertions
                    .getIteSkolemMap_mut()
                    .insert(size, lem.d_skolem.clone());
                assertions.pushBackTrusted(
                    &lem.d_lemma,
                    Some(TrustId::THEORY_PREPROCESS_LEMMA),
                    false,
                );
            }
        }

        PreprocessingPassResult::NO_CONFLICT
    }
}
