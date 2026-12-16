//! Port of src/theory/model_manager.{h,cpp}. No tracing.
//!
//! ModelManager declares pure virtual methods, so it is a trait whose members
//! are in `ModelManager_data` (docs/porting.md, "Inheritance and virtual
//! methods"); ModelManagerDistributed implements it. The members that change
//! are in `Cell`s and `RefCell`s, and the methods take `&self`. The theory
//! engine, the equality engine manager and the model builder, which it does
//! not own, are `Weak`s; it owns the model, the context of the model's
//! equality engine, and the equality engine and builder it allocates, in
//! `Rc`s since others point to them.

use std::cell::{Cell, RefCell};
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::context::context::Context;
use crate::expr::node::TNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::ee_manager::EqEngineManager;
use crate::theory::theory_engine::TheoryEngine;
use crate::theory::theory_id::{THEORY_FIRST, THEORY_LAST, TheoryId};
use crate::theory::theory_model::{TheoryModel, TheoryModel_data};
use crate::theory::theory_model_builder::{
    TheoryEngineModelBuilder, TheoryEngineModelBuilder_data,
};
use crate::theory::uf::equality_engine::EqualityEngine;
use crate::theory::uf::equality_engine_notify::EqualityEngineNotify;
use crate::{AlwaysAssert, Assert};

/// A base class for managing models. Its main feature is to implement a
/// buildModel command. Overall, its behavior is specific to the kind of equality
/// engine management mode we are using. In particular, the prepare model
/// method is a manager-specific way for setting up the equality engine of the
/// model in preparation for model building.
pub trait ModelManager {
    fn ModelManager_data(&self) -> &ModelManager_data;

    /// Finish initializing this class, which allocates the model, the model
    /// builder as well as the equality engine of the model. The equality engine
    /// to use is determined by the virtual method initializeModelEqEngine.
    ///
    /// @param notify The object that wants to be notified for callbacks occurring
    fn finishInit(&self, notify: Option<&Rc<dyn EqualityEngineNotify>>) {
        let d = self.ModelManager_data();
        // construct the model
        // Initialize the model and model builder.
        if d.base.logicInfo().isQuantified() {
            let qe = d.te().getQuantifiersEngine();
            Assert!(qe.is_some());
            let builder: Rc<dyn TheoryEngineModelBuilder> =
                qe.expect("a quantifiers engine").getModelBuilder();
            *d.d_modelBuilder.borrow_mut() = Some(Rc::downgrade(&builder));
        }

        // make the default builder, e.g. in the case that the quantifiers engine does
        // not have a model builder
        if d.d_modelBuilder.borrow().is_none() {
            let builder: Rc<dyn TheoryEngineModelBuilder> =
                Rc::new(TheoryEngineModelBuilder_data::new(&d.base.env()));
            *d.d_modelBuilder.borrow_mut() = Some(Rc::downgrade(&builder));
            *d.d_alocModelBuilder.borrow_mut() = Some(builder);
        }
        // notice that the equality engine of the model has yet to be assigned.
        self.initializeModelEqEngine(notify);
    }

    /// Reset model, called during full effort check before the model is built
    fn resetModel(&self) {
        let d = self.ModelManager_data();
        d.d_modelBuilt.set(false);
        d.d_modelBuiltSuccess.set(false);
        // Reset basic information on the model object
        d.d_model.reset();
    }

    /// Build the model. If we have yet to build the model on this round, this
    /// method calls the (manager-specific) prepareModel method and then calls
    /// finishBuildModel.
    ///
    /// @return true if model building was successful.
    fn buildModel(&self) -> bool {
        let d = self.ModelManager_data();
        if d.d_modelBuilt.get() {
            // already computed
            return d.d_modelBuiltSuccess.get();
        }

        let rm = d.base.env().getResourceManager();

        // Disable resource manager limit while building the model. This ensures
        // that building the model is not interrupted (and shouldn't take too
        // long).
        rm.setEnabled(false);

        // reset the flags now
        d.d_modelBuilt.set(true);
        d.d_modelBuiltSuccess.set(false);

        // prepare the model, which is specific to the manager
        if self.prepareModel() {
            // now, finish building the model
            d.d_modelBuiltSuccess.set(self.finishBuildModel());
        }

        // Enable resource management again.
        rm.setEnabled(true);

        d.d_modelBuiltSuccess.get()
    }

    /// Have we called buildModel this round? Note this returns true whether or
    /// not the model building was successful.
    fn isModelBuilt(&self) -> bool {
        self.ModelManager_data().d_modelBuilt.get()
    }

    /// Post process model, which is used as a way of each theory adding additional
    /// information to the model after successfully building a model.
    fn postProcessModel(&self, incomplete: bool) {
        let d = self.ModelManager_data();
        if !d.d_modelBuilt.get() {
            // model not built, nothing to do
            return;
        }
        // model construction should always succeed unless lemmas were added
        AlwaysAssert!(d.d_modelBuiltSuccess.get());
        if !d.base.options().borrow().smt().produceModels {
            return;
        }
        // Do post-processing of model from the theories (used for THEORY_SEP
        // to construct heap model)
        let te = d.te();
        for theoryId in THEORY_FIRST.0..THEORY_LAST.0 {
            let Some(t) = te.theoryOf_id(TheoryId(theoryId)) else {
                // theory not active, skip
                continue;
            };
            t.postProcessModel(&*d.d_model);
        }
        // also call the model builder's post-process model
        d.modelBuilder().postProcessModel(incomplete, &*d.d_model);
    }

    /// Get a pointer to model object maintained by this class.
    fn getModel(&self) -> Rc<dyn TheoryModel> {
        self.ModelManager_data().d_model.clone()
    }

    //------------------------ finer grained control over model building
    /// Prepare model, which is the manager-specific method for setting up the
    /// equality engine of the model. This should assert all relevant information
    /// about the model into the equality engine of d_model.
    ///
    /// @return true if we are in conflict (i.e. the equality engine of the model
    /// equality engine is inconsistent).
    fn prepareModel(&self) -> bool;

    /// Finish build model, which calls the theory model builder to assign values
    /// to all equivalence classes. This should be run after prepareModel.
    ///
    /// @return true if model building was successful.
    fn finishBuildModel(&self) -> bool;
    //------------------------ end finer grained control over model building

    /// Initialize model equality engine. This is called at the end of finish
    /// init, after we have created a model object but before we have assigned it
    /// an equality engine.
    fn initializeModelEqEngine(&self, notify: Option<&Rc<dyn EqualityEngineNotify>>);

    /// Collect model Boolean variables.
    /// This asserts the values of all boolean variables to the equality engine of
    /// the model, based on their value in the prop engine.
    ///
    /// @return true if we are in conflict.
    fn collectModelBooleanVariables(&self) -> bool {
        let d = self.ModelManager_data();
        // Get value of the Boolean variables
        let propEngine = d.te().getPropEngine();
        let mut boolVars: Vec<TNode> = Vec::new();
        propEngine.getBooleanVariables(&mut boolVars);
        for var in &boolVars {
            let mut value = false;
            let hasValue = propEngine.hasValue(var, &mut value);
            // Should we assert that hasValue is true?
            if !hasValue {
                value = false;
            }
            if !d.d_model.assertPredicate(var, value) {
                return false;
            }
        }
        true
    }
}

pub struct ModelManager_data {
    pub(crate) base: EnvObj,
    /// Reference to the theory engine
    pub(crate) d_te: Weak<TheoryEngine>,
    /// The equality engine manager
    pub(crate) d_eem: Weak<dyn EqEngineManager>,
    /// A dummy context for the model equality engine, so we can clear it
    /// independently of search context.
    pub(crate) d_modelEeContext: Rc<Context>,
    /// Pointer to the equality engine of the model
    pub(crate) d_modelEqualityEngine: RefCell<Option<Weak<EqualityEngine>>>,
    /// The equality engine of the model, if we allocated it
    pub(crate) d_modelEqualityEngineAlloc: RefCell<Option<Rc<EqualityEngine>>>,
    /// The model object we have allocated (if one exists)
    pub(crate) d_model: Rc<dyn TheoryModel>,
    /// The model builder object we are using
    pub(crate) d_modelBuilder: RefCell<Option<Weak<dyn TheoryEngineModelBuilder>>>,
    /// The model builder object we have allocated (if one exists)
    pub(crate) d_alocModelBuilder: RefCell<Option<Rc<dyn TheoryEngineModelBuilder>>>,
    /// whether we have tried to build this model in the current context
    pub(crate) d_modelBuilt: Cell<bool>,
    /// whether this model has been built successfully
    pub(crate) d_modelBuiltSuccess: Cell<bool>,
}

impl ModelManager_data {
    pub fn new(env: &Rc<Env>, te: &Rc<TheoryEngine>, eem: &Rc<dyn EqEngineManager>) -> Self {
        let base = EnvObj::new(env);
        // eikon: --assign-function-values is expert, and true.
        let assignFunctionValues = true;
        let d_model: Rc<dyn TheoryModel> = Rc::new(TheoryModel_data::new(
            env,
            "DefaultModel",
            assignFunctionValues,
        ));
        Self {
            base,
            d_te: Rc::downgrade(te),
            d_eem: Rc::downgrade(eem),
            d_modelEeContext: Context::new(),
            d_modelEqualityEngine: RefCell::new(None),
            d_modelEqualityEngineAlloc: RefCell::new(None),
            d_model,
            d_modelBuilder: RefCell::new(None),
            d_alocModelBuilder: RefCell::new(None),
            d_modelBuilt: Cell::new(false),
            d_modelBuiltSuccess: Cell::new(false),
        }
    }

    pub(crate) fn te(&self) -> Rc<TheoryEngine> {
        self.d_te.get()
    }

    pub(crate) fn eem(&self) -> Rc<dyn EqEngineManager> {
        self.d_eem.get()
    }

    pub(crate) fn modelBuilder(&self) -> Rc<dyn TheoryEngineModelBuilder> {
        self.d_modelBuilder
            .borrow()
            .as_ref()
            .map(Pointer::get)
            .expect("a model manager without a model builder")
    }
}
