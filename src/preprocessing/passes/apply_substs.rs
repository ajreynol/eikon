//! Port of src/preprocessing/passes/apply_substs.{h,cpp}.
//!
//! Apply substitutions preprocessing pass.
//!
//! Apply top level substitutions to assertions, rewrite, and store back into
//! assertions.

use std::rc::Rc;

use crate::preprocessing::assertion_pipeline::AssertionPipeline;
use crate::preprocessing::preprocessing_pass::{
    PreprocessingPass, PreprocessingPass_data, PreprocessingPassResult,
};
use crate::preprocessing::preprocessing_pass_context::PreprocessingPassContext;
use crate::stream;
use crate::util::resource_manager::Resource;

pub struct ApplySubsts {
    base: PreprocessingPass_data,
}

impl ApplySubsts {
    pub fn new(preprocContext: &Rc<PreprocessingPassContext>) -> Self {
        Self {
            base: PreprocessingPass_data::new(preprocContext, "apply-substs"),
        }
    }
}

impl PreprocessingPass for ApplySubsts {
    fn PreprocessingPass_data(&self) -> &PreprocessingPass_data {
        &self.base
    }

    /// Apply assertionsToPreprocess->getTopLevelSubstitutions() to the
    /// assertions, in assertionsToPreprocess, rewrite, and store back into
    /// given assertion pipeline.
    fn applyInternal(
        &self,
        assertionsToPreprocess: &mut AssertionPipeline,
    ) -> PreprocessingPassResult {
        let verbose = self.base.base.verbose(2);
        stream!(&mut *verbose.borrow_mut(), "applying substitutions...\n");
        // TODO(#1255): Substitutions in incremental mode should be managed with a
        // proper data structure.

        let preprocContext = self.base.preprocContext();
        let tlsm = preprocContext.getTopLevelSubstitutions();
        let rewriter = self.base.base.env().getRewriter();
        let size = assertionsToPreprocess.size();
        for i in 0..size {
            if assertionsToPreprocess.isSubstsIndex(i) {
                continue;
            }
            preprocContext.spendResource(Resource::PreprocessStep);
            let trn = tlsm.applyTrusted(&assertionsToPreprocess[i], Some(&rewriter));
            assertionsToPreprocess.replaceTrusted(i, &trn, None);
            // if rewritten to false, we are done
            if assertionsToPreprocess.isInConflict() {
                return PreprocessingPassResult::CONFLICT;
            }
        }
        PreprocessingPassResult::NO_CONFLICT
    }
}
