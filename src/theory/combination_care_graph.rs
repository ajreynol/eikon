//! Port of src/theory/combination_care_graph.{h,cpp}. No tracing.

use std::rc::Rc;

use crate::base::pointer::Pointer;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::theory::care_graph::CareGraph;
use crate::theory::combination_engine::{CombinationEngine, CombinationEngine_data};
use crate::theory::inference_id::InferenceId;
use crate::theory::theory::Theory;
use crate::theory::theory_engine::TheoryEngine;

/// Manager for doing theory combination using care graphs. This is typically
/// done via a distributed equality engine architecture.
pub struct CombinationCareGraph {
    base: CombinationEngine_data,
}

impl CombinationCareGraph {
    pub fn new(env: &Rc<Env>, te: &Rc<dyn TheoryEngine>, paraTheories: &[Rc<dyn Theory>]) -> Self {
        Self {
            base: CombinationEngine_data::new(env, te, paraTheories),
        }
    }
}

impl CombinationEngine for CombinationCareGraph {
    fn CombinationEngine_data(&self) -> &CombinationEngine_data {
        &self.base
    }

    /// Combine theories using a care graph.
    fn combineTheories(&self) {
        let d = &self.base;
        // Care graph we'll be building
        let mut careGraph = CareGraph::new();

        // get the care graph from the parametric theories
        for t in &d.d_paraTheories {
            t.get().getCareGraph(&mut careGraph);
        }

        // Now add splitters for the ones we are interested in
        let propEngine = d.d_te.get().getPropEngine();
        for carePair in &careGraph {
            // The equality in question (order for no repetition)
            let equality = carePair.d_a.eqNode(&carePair.d_b);

            // We need to split on it
            let tsplit = match &d.d_cmbsPg {
                // make proof of splitting lemma
                Some(cmbsPg) if self.isProofEnabled() => cmbsPg.mkTrustNodeSplit(&equality),
                _ => {
                    let split = equality.orNode(&equality.notNode());
                    TrustNode::mkTrustLemma(&split, None)
                }
            };
            d.d_sharedSolver
                .sendLemma(&tsplit, carePair.d_theory, InferenceId::COMBINATION_SPLIT);

            // Could check the equality status here:
            //   EqualityStatus es = getEqualityStatus(carePair.d_a, carePair.d_b);
            // and only require true phase below if:
            //   es == EQUALITY_TRUE || es == EQUALITY_TRUE_IN_MODEL
            // and require false phase below if:
            //   es == EQUALITY_FALSE_IN_MODEL
            // This is supposed to force preference to follow what the theory models
            // already have but it doesn't seem to make a big difference - need to
            // explore more -Clark
            let e = d.d_valuation.ensureLiteral(&equality);
            propEngine.preferPhase(&e, true);
        }
    }

    fn buildModel(&self) -> bool {
        // building the model happens as a separate step
        self.base.d_mmanager.buildModel()
    }
}
