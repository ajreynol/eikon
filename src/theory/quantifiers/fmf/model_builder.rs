//! Port of src/theory/quantifiers/fmf/model_builder.{h,cpp}.
//!
//! Model Builder class.
//!
//! QModelBuilder derives from TheoryEngineModelBuilder and is derived from by
//! the full model checker, which overrides its virtual methods, so it is a
//! trait whose members are in `QModelBuilder_data`, which implements it and
//! TheoryEngineModelBuilder for the class itself (docs/porting.md,
//! "Inheritance and virtual methods"). The quantifiers state, inference
//! manager, registry and term registry are `Weak`s. The model that it
//! allocates is in an `Rc`, made knowing itself, as its equality query
//! points back to it; `d_model` is a `Weak` to it.
//!
//! Left out, for an option value that safe mode never has
//! (`--fmf-fun-rlv` is expert, so it keeps its default, false): the part of
//! `preProcessBuildModelStd` that sets inactive the quantified formulas over
//! a type that no equivalence class has. Left out, as only tracing reaches
//! it: `debugModel`, which checks the model under `quant-check-model`.

use std::cell::{Cell, RefCell};
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::node::Node;
use crate::smt::env::Env;
use crate::theory::quantifiers::first_order_model::{FirstOrderModel, FirstOrderModel_data};
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_registry::QuantifiersRegistry;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::theory_model::TheoryModel;
use crate::theory::theory_model_builder::{
    TheoryEngineModelBuilder, TheoryEngineModelBuilder_data,
};

/// The members of QModelBuilder.
pub struct QModelBuilder_data {
    pub base: TheoryEngineModelBuilder_data,
    pub(crate) d_addedLemmas: Cell<u32>,
    pub(crate) d_triedLemmas: Cell<u32>,
    /// The quantifiers state object
    pub d_qstate: Weak<QuantifiersState>,
    /// The quantifiers inference manager
    pub d_qim: Weak<QuantifiersInferenceManager>,
    /// Reference to the quantifiers registry
    pub d_qreg: Weak<QuantifiersRegistry>,
    /// Term registry
    pub d_treg: Weak<TermRegistry>,
    /// Pointer to the quantifiers model
    pub(crate) d_model: RefCell<Option<Weak<dyn FirstOrderModel>>>,
    /// The model object we have allocated
    pub(crate) d_modelAloc: RefCell<Option<Rc<dyn FirstOrderModel>>>,
}

impl QModelBuilder_data {
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        qim: &Weak<QuantifiersInferenceManager>,
        qr: &Weak<QuantifiersRegistry>,
        tr: &Weak<TermRegistry>,
    ) -> Self {
        Self {
            base: TheoryEngineModelBuilder_data::new(env),
            d_addedLemmas: Cell::new(0),
            d_triedLemmas: Cell::new(0),
            d_qstate: qs.clone(),
            d_qim: qim.clone(),
            d_qreg: qr.clone(),
            d_treg: tr.clone(),
            d_model: RefCell::new(None),
            d_modelAloc: RefCell::new(None),
        }
    }
}

pub trait QModelBuilder: TheoryEngineModelBuilder {
    fn QModelBuilder_data(&self) -> &QModelBuilder_data;

    /// finish init, allocates the model
    fn finishInit(&self) {
        let d = self.QModelBuilder_data();
        // allocate the default model
        let env = d.base.base.env();
        let m: Rc<dyn FirstOrderModel> = Rc::new_cyclic(|w: &Weak<FirstOrderModel_data>| {
            let this: Weak<dyn FirstOrderModel> = w.clone();
            FirstOrderModel_data::new(&env, &d.d_qstate, &d.d_qreg, &d.d_treg, &this)
        });
        *d.d_model.borrow_mut() = Some(Rc::downgrade(&m));
        *d.d_modelAloc.borrow_mut() = Some(m);
    }

    /// do exhaustive instantiation, which returns
    /// - 0: failed, but resorting to true exhaustive instantiation may work
    /// - more than 0: success
    /// - less than 0: failed
    fn doExhaustiveInstantiation(&self, _fm: &dyn FirstOrderModel, _f: &Node, _effort: i32) -> i32 {
        0
    }

    /// whether to construct model
    fn optUseModel(&self) -> bool {
        let d = self.QModelBuilder_data();
        let options = d.base.base.options();
        let options = options.borrow();
        options.quantifiers().fmfMbqiMode != crate::options::FmfMbqiMode::NONE
            || options.quantifiers().fmfBound
            || options.strings().stringExp
    }

    /// statistics
    fn getNumAddedLemmas(&self) -> u32 {
        self.QModelBuilder_data().d_addedLemmas.get()
    }

    fn getNumTriedLemmas(&self) -> u32 {
        self.QModelBuilder_data().d_triedLemmas.get()
    }

    /// get the model we are using
    fn getModel(&self) -> Rc<dyn FirstOrderModel> {
        self.QModelBuilder_data()
            .d_model
            .borrow()
            .as_ref()
            .expect("QModelBuilder::finishInit")
            .get()
    }

    // must call preProcessBuildModelStd
    fn preProcessBuildModelStd(&self, _m: &dyn TheoryModel) -> bool {
        let d = self.QModelBuilder_data();
        d.d_addedLemmas.set(0);
        d.d_triedLemmas.set(0);
        // eikon: --fmf-fun-rlv is expert, so it is false (see the header).
        true
    }
}

impl TheoryEngineModelBuilder for QModelBuilder_data {
    fn TheoryEngineModelBuilder_data(&self) -> &TheoryEngineModelBuilder_data {
        &self.base
    }

    fn preProcessBuildModel(&self, m: &dyn TheoryModel) -> bool {
        self.preProcessBuildModelStd(m)
    }
}

impl QModelBuilder for QModelBuilder_data {
    fn QModelBuilder_data(&self) -> &QModelBuilder_data {
        self
    }
}
