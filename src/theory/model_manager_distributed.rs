//! Port of src/theory/model_manager_distributed.{h,cpp}. No tracing.

use std::collections::BTreeSet;
use std::rc::Rc;

use crate::expr::node::Node;
use crate::smt::env::Env;
use crate::theory::ee_manager::EqEngineManager;
use crate::theory::ee_setup_info::EeSetupInfo;
use crate::theory::model_manager::{ModelManager, ModelManager_data};
use crate::theory::theory_engine::TheoryEngine;
use crate::theory::theory_id::{THEORY_BOOL, THEORY_BUILTIN, THEORY_FIRST, THEORY_LAST, TheoryId};
use crate::theory::uf::equality_engine_notify::EqualityEngineNotify;

/// Manager for building models where the equality engine of the model is
/// a separate instance. Notice that this manager can be used regardless of the
/// method for managing the equality engines of the theories (which is the
/// responsibility of the equality engine manager eem referenced by this class).
///
/// Its prepare model method uses collectModelInfo to assert all equalities from
/// the equality engine of each theory into the equality engine of the model. It
/// additionally uses the model equality engine context to clear the information
/// from the model's equality engine, which is maintained by this class.
pub struct ModelManagerDistributed {
    base: ModelManager_data,
}

impl ModelManagerDistributed {
    pub fn new(env: &Rc<Env>, te: &Rc<dyn TheoryEngine>, eem: &Rc<dyn EqEngineManager>) -> Self {
        Self {
            base: ModelManager_data::new(env, te, eem),
        }
    }
}

impl Drop for ModelManagerDistributed {
    fn drop(&mut self) {
        // pop the model context which we pushed on initialization
        // eikon: unless initialization did not happen, where cvc5 would pop
        // the bottom scope
        if self.base.d_modelEeContext.getLevel() > 0 {
            self.base.d_modelEeContext.pop();
        }
    }
}

impl ModelManager for ModelManagerDistributed {
    fn ModelManager_data(&self) -> &ModelManager_data {
        &self.base
    }

    /// Initialize model equality engine
    fn initializeModelEqEngine(&self, notify: Option<&Rc<dyn EqualityEngineNotify>>) {
        let d = &self.base;
        // initialize the model equality engine, use the provided notification object,
        // which belongs e.g. to CombinationModelBased
        let esim = EeSetupInfo {
            d_notify: notify.cloned(),
            d_name: format!("{}::ee", d.d_model.getName()),
            d_constantsAreTriggers: false,
            ..EeSetupInfo::default()
        };
        let ee = d.eem().allocateEqualityEngine(&esim, &d.d_modelEeContext);
        *d.d_modelEqualityEngine.borrow_mut() = Some(Rc::downgrade(&ee));
        *d.d_modelEqualityEngineAlloc.borrow_mut() = Some(ee.clone());
        // finish initializing the model
        d.d_model.finishInit(&ee);
        // We push a context during initialization since the model is cleared during
        // collectModelInfo using pop/push.
        d.d_modelEeContext.push();
    }

    /// Prepare the model, as described above.
    fn prepareModel(&self) -> bool {
        let d = &self.base;
        // push/pop to clear the equality engine of the model
        d.d_modelEeContext.pop();
        d.d_modelEeContext.push();

        // Collect model info from the theories
        // Consult each active theory to get all relevant information concerning the
        // model, which includes both dump their equality information and assigning
        // values. Notice the order of theories here is important and is the same
        // as the list in CVC5_FOR_EACH_THEORY in theory_engine.cpp.
        let logicInfo = d.base.env().getLogicInfo();
        let te = d.te();
        for theoryId in THEORY_FIRST.0..THEORY_LAST.0 {
            let theoryId = TheoryId(theoryId);
            if !logicInfo.isTheoryEnabled(theoryId) {
                // theory not active, skip
                continue;
            }
            let t = te.theoryOf_id(theoryId);
            if theoryId == THEORY_BOOL || theoryId == THEORY_BUILTIN {
                continue;
            }
            let t = t.expect("an enabled theory");
            // collect the asserted terms
            let mut termSet: BTreeSet<Node> = BTreeSet::new();
            t.collectAssertedTermsForModel(&mut termSet, None);
            // also get relevant terms
            t.computeRelevantTerms(&mut termSet);
            if !t.collectModelInfo(&*d.d_model, &termSet) {
                return false;
            }
        }

        if !self.collectModelBooleanVariables() {
            return false;
        }

        true
    }

    /// Assign values to all equivalence classes in the equality engine of the
    /// model, return true if successful.
    fn finishBuildModel(&self) -> bool {
        // do not use relevant terms
        if !self.base.modelBuilder().buildModel(&*self.base.d_model) {
            return false;
        }
        true
    }
}
