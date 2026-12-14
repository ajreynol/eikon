//! Port of src/preprocessing/passes/static_learning.{h,cpp}.
//!
//! The static learning preprocessing pass.
//!
//! eikon: the vector `toProcess`, which cvc5 declares in `applyInternal` and
//! never uses, is left out.

use std::rc::Rc;

use crate::context::cdhashset::CDHashSet;
use crate::preprocessing::assertion_pipeline::AssertionPipeline;
use crate::preprocessing::preprocessing_pass::{
    PreprocessingPass, PreprocessingPass_data, PreprocessingPassResult,
};
use crate::preprocessing::preprocessing_pass_context::PreprocessingPassContext;
use crate::proof::trust_id::TrustId;
use crate::proof::trust_node::TrustNode;
use crate::util::resource_manager::Resource;
use crate::{Kind, Node, TNode};

pub struct StaticLearning {
    base: PreprocessingPass_data,
    /// CD-cache for visiting nodes used by `flattenAnd`.
    d_cache: CDHashSet<Node>,
}

impl StaticLearning {
    pub fn new(preprocContext: &Rc<PreprocessingPassContext>) -> Self {
        let base = PreprocessingPass_data::new(preprocContext, "static-learning");
        let d_cache = CDHashSet::new(&base.base.userContext());
        Self { base, d_cache }
    }

    /// Collect children of flattened AND term.
    fn flattenAnd(&self, node: &TNode, children: &mut Vec<TNode>) {
        let mut visit: Vec<TNode> = vec![node.clone()];
        while let Some(cur) = visit.pop() {
            let curNode = Node::from(&cur);
            if self.d_cache.contains(&curNode) {
                continue;
            }
            self.d_cache.insert(&curNode);

            if cur.getKind() == Kind::AND {
                visit.extend(cur.begin().cloned());
            } else {
                children.push(cur);
            }
        }
    }
}

impl PreprocessingPass for StaticLearning {
    fn PreprocessingPass_data(&self) -> &PreprocessingPass_data {
        &self.base
    }

    fn applyInternal(
        &self,
        assertionsToPreprocess: &mut AssertionPipeline,
    ) -> PreprocessingPassResult {
        let preprocContext = self.base.preprocContext();
        preprocContext.spendResource(Resource::PreprocessStep);

        for i in 0..assertionsToPreprocess.size() {
            let n = assertionsToPreprocess[i].clone();

            // Already processed in this context.
            if self.d_cache.contains(&n) {
                continue;
            }

            // Process all assertions in nested AND terms.
            let mut assertions: Vec<TNode> = Vec::new();
            self.flattenAnd(&TNode::from(&n), &mut assertions);
            let mut tlems: Vec<TrustNode> = Vec::new();
            let te = preprocContext.getTheoryEngine();
            for a in &assertions {
                te.ppStaticLearn(a, &mut tlems);
            }

            // add the lemmas to the end
            for trn in &tlems {
                // ensure all learned lemmas are rewritten
                assertionsToPreprocess.pushBackTrusted(
                    trn,
                    Some(TrustId::PREPROCESS_STATIC_LEARNING_LEMMA),
                    true,
                );
            }
        }
        PreprocessingPassResult::NO_CONFLICT
    }
}
