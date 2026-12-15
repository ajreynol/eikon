//! Port of src/preprocessing/passes/quantifiers_preprocess.{h,cpp}.
//!
//! Remove rewrite rules, apply pre-skolemization to existential quantifiers
//! for theorem proving.
//!
//! eikon: the pass replaces an assertion when
//! `quantifiers::QuantifiersPreprocess::preprocess` changes it, which it
//! never does in safe mode (src/theory/quantifiers/quantifiers_preprocess.rs),
//! so `applyInternal` changes nothing and does not ask it.

use std::rc::Rc;

use crate::preprocessing::assertion_pipeline::AssertionPipeline;
use crate::preprocessing::preprocessing_pass::{
    PreprocessingPass, PreprocessingPass_data, PreprocessingPassResult,
};
use crate::preprocessing::preprocessing_pass_context::PreprocessingPassContext;

pub struct QuantifiersPreprocess {
    base: PreprocessingPass_data,
}

impl QuantifiersPreprocess {
    pub fn new(preprocContext: &Rc<PreprocessingPassContext>) -> Self {
        Self {
            base: PreprocessingPass_data::new(preprocContext, "quantifiers-preprocess"),
        }
    }
}

impl PreprocessingPass for QuantifiersPreprocess {
    fn PreprocessingPass_data(&self) -> &PreprocessingPass_data {
        &self.base
    }

    fn applyInternal(
        &self,
        _assertionsToPreprocess: &mut AssertionPipeline,
    ) -> PreprocessingPassResult {
        PreprocessingPassResult::NO_CONFLICT
    }
}
