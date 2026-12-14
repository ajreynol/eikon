//! Port of src/theory/combination_engine.{h,cpp}.
//!
//! CombinationEngine declares pure virtual methods, so it is a trait whose
//! members are in `CombinationEngine_data` (docs/porting.md, "Inheritance and
//! virtual methods"); CombinationCareGraph implements it. It owns the
//! equality engine manager, model manager and shared solver, in `Rc`s since
//! they point to one another; the theory engine and the parametric theories,
//! which it does not own, are `Weak`s.
//!
//! eikon leaves out `d_logicInfo`, which nothing reads (docs/cvc5-changes.md,
//! "Code that nothing reaches").
//!
//! Not yet ported: the central equality engine manager
//! (ee_manager_central.{h,cpp}), which `--ee-mode=central` selects; the
//! constructor stops with `Unimplemented!` in that mode.

use std::cell::Ref;
use std::rc::{Rc, Weak};

use crate::options::theory_options::EqEngineMode;
use crate::proof::eager_proof_generator::EagerProofGenerator;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::ee_manager::{EeTheoryInfo, EqEngineManager};
use crate::theory::ee_manager_distributed::EqEngineManagerDistributed;
use crate::theory::model_manager::ModelManager;
use crate::theory::model_manager_distributed::ModelManagerDistributed;
use crate::theory::shared_solver::SharedSolver;
use crate::theory::shared_solver_distributed::SharedSolverDistributed;
use crate::theory::theory::Theory;
use crate::theory::theory_engine::TheoryEngine;
use crate::theory::theory_id::TheoryId;
use crate::theory::theory_model::TheoryModel;
use crate::theory::uf::equality_engine_notify::EqualityEngineNotify;
use crate::theory::valuation::Valuation;
use crate::{Assert, Unimplemented};

/// Manager for doing theory combination. This class is responsible for:
/// (1) Initializing the various components of theory combination (equality
/// engine manager, model manager, shared solver) based on the equality engine
/// mode, and
/// (2) Implementing the main combination method (combineTheories).
pub trait CombinationEngine {
    fn CombinationEngine_data(&self) -> &CombinationEngine_data;

    /// Finish initialization
    fn finishInit(&self) {
        let d = self.CombinationEngine_data();
        // initialize equality engines in all theories, including quantifiers engine
        // and the (provided) shared solver
        d.d_eemanager.initializeTheories();

        // initialize the model manager, based on the notify object of this class
        let meen = self.getModelEqualityEngineNotify();
        d.d_mmanager.finishInit(meen.as_ref());
    }

    /// Get equality engine theory information for theory with identifier tid.
    fn getEeTheoryInfo(&self, tid: TheoryId) -> Option<Ref<'_, EeTheoryInfo>> {
        self.CombinationEngine_data()
            .d_eemanager
            .getEeTheoryInfo(tid)
    }

    //-------------------------- model
    /// Reset the model maintained by this class. This resets all local information
    /// that is unique to each check.
    fn resetModel(&self) {
        self.CombinationEngine_data().d_mmanager.resetModel();
    }

    /// Build the model maintained by this class.
    ///
    /// @return true if model building was successful.
    fn buildModel(&self) -> bool;

    /// Post process the model maintained by this class. This is called after
    /// a successful call to buildModel. This does any theory-specific
    /// postprocessing of the model.
    ///
    /// @param incomplete Whether we are answering "unknown" instead of "sat".
    fn postProcessModel(&self, incomplete: bool) {
        let d = self.CombinationEngine_data();
        d.d_eemanager.notifyModel(incomplete);
        // postprocess with the model
        d.d_mmanager.postProcessModel(incomplete);
    }

    /// Get the model object maintained by this class.
    fn getModel(&self) -> Rc<dyn TheoryModel> {
        self.CombinationEngine_data().d_mmanager.getModel()
    }
    //-------------------------- end model

    /// Get the shared solver, which is the active component of theory combination
    /// that TheoryEngine interacts with prior to calling combineTheories.
    fn getSharedSolver(&self) -> Rc<dyn SharedSolver> {
        self.CombinationEngine_data().d_sharedSolver.clone()
    }

    /// Called at the beginning of full effort
    fn resetRound(&self) {
        // compute the relevant terms?
    }

    /// Combine theories, called after FULL effort passes with no lemmas
    /// and before LAST_CALL effort is run. This adds necessary lemmas for
    /// theory combination (e.g. splitting lemmas) to the parent TheoryEngine.
    fn combineTheories(&self);

    /// Is proof enabled?
    fn isProofEnabled(&self) -> bool {
        self.CombinationEngine_data().d_cmbsPg.is_some()
    }

    /// Get model equality engine notify. Return the notification object for
    /// who listens to the model's equality engine (if any).
    fn getModelEqualityEngineNotify(&self) -> Option<Rc<dyn EqualityEngineNotify>> {
        // by default, no notifications from model's equality engine
        None
    }
}

pub struct CombinationEngine_data {
    // eikon: the base class; only the constructor reads it here.
    #[allow(dead_code)]
    pub(crate) base: EnvObj,
    /// Reference to the theory engine
    pub(crate) d_te: Weak<dyn TheoryEngine>,
    /// Valuation for the engine
    pub(crate) d_valuation: Valuation,
    /// List of parametric theories of theory engine
    pub(crate) d_paraTheories: Vec<Weak<dyn Theory>>,
    /// The equality engine manager we are using. This class is responsible for
    /// configuring equality engines for each theory.
    pub(crate) d_eemanager: Rc<dyn EqEngineManager>,
    /// The model manager we are using. This class is responsible for building the
    /// model.
    pub(crate) d_mmanager: Rc<dyn ModelManager>,
    /// The shared solver. This class is responsible for performing combination
    /// tasks (e.g. preregistration) during solving.
    pub(crate) d_sharedSolver: Rc<dyn SharedSolver>,
    /// An eager proof generator, if proofs are enabled. This proof generator is
    /// responsible for proofs of splitting lemmas generated in combineTheories.
    pub(crate) d_cmbsPg: Option<Rc<EagerProofGenerator>>,
}

impl CombinationEngine_data {
    pub fn new(env: &Rc<Env>, te: &Rc<dyn TheoryEngine>, paraTheories: &[Rc<dyn Theory>]) -> Self {
        let base = EnvObj::new(env);
        let d_cmbsPg = if env.isTheoryProofProducing() {
            Some(Rc::new(EagerProofGenerator::new(
                &env.getProofNodeManager()
                    .expect("proofs without a proof node manager"),
                Some(&env.getUserContext()),
                "EagerProofGenerator",
            )))
        } else {
            None
        };
        // create the equality engine, model manager, and shared solver
        let eeMode = base.options().borrow().theory().eeMode;
        let (d_sharedSolver, d_eemanager, d_mmanager): (
            Rc<dyn SharedSolver>,
            Rc<dyn EqEngineManager>,
            Rc<dyn ModelManager>,
        ) = if eeMode == EqEngineMode::DISTRIBUTED {
            // use the distributed shared solver
            let sharedSolver: Rc<dyn SharedSolver> = Rc::new(SharedSolverDistributed::new(env, te));
            // make the distributed equality engine manager
            let eemanager: Rc<dyn EqEngineManager> =
                Rc::new(EqEngineManagerDistributed::new(env, te, &sharedSolver));
            // make the distributed model manager
            let mmanager: Rc<dyn ModelManager> =
                Rc::new(ModelManagerDistributed::new(env, te, &eemanager));
            (sharedSolver, eemanager, mmanager)
        } else {
            Assert!(eeMode == EqEngineMode::CENTRAL);
            Unimplemented!("the central equality engine manager (--ee-mode=central)");
        };
        Self {
            base,
            d_te: Rc::downgrade(te),
            d_valuation: Valuation::new(Some(te)),
            d_paraTheories: paraTheories.iter().map(Rc::downgrade).collect(),
            d_eemanager,
            d_mmanager,
            d_sharedSolver,
            d_cmbsPg,
        }
    }
}
