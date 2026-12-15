//! Port of src/theory/quantifiers/quantifiers_inference_manager.{h,cpp}.
//!
//! Utility for quantifiers inference manager.
//!
//! It derives from InferenceManagerBuffered, so it holds that class's members
//! (`base`) and implements its trait and TheoryInferenceManager's
//! (docs/porting.md, "Inheritance and virtual methods"). It is made in an
//! `Rc` that knows itself, which Instantiate points to. The module of a
//! debug call is kept by its name (identify), which is all that is printed
//! of it. The time of a call is measured with the wall clock where cvc5
//! uses the processor's (`clock()`): it is printed only by
//! `-o inst-strategy`. Trace output is omitted, as in the safe build.

use std::cell::{Cell, RefCell};
use std::rc::{Rc, Weak};
use std::time::Instant;

use crate::base::ostream::endl;
use crate::options::base_options::OutputTag;
use crate::smt::env::Env;
use crate::theory::inference_manager_buffered::{
    InferenceManagerBuffered, InferenceManagerBuffered_data,
    InferenceManagerBuffered_notifyInConflict,
};
use crate::theory::quantifiers::instantiate::Instantiate;
use crate::theory::quantifiers::quant_module::QuantifiersModule;
use crate::theory::quantifiers::quantifiers_registry::QuantifiersRegistry;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::skolemize::Skolemize;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::theory::Theory;
use crate::theory::theory_inference_manager::{
    TheoryInferenceManager, TheoryInferenceManager_data,
};
use crate::theory::theory_state::TheoryState;
use crate::{Assert, stream};

/// Quantifiers inference manager
pub struct QuantifiersInferenceManager {
    base: InferenceManagerBuffered_data,
    /// Instantiate utility
    d_instantiate: Rc<Instantiate>,
    /// Skolemize utility
    d_skolemize: Rc<Skolemize>,
    /// The current module we are debugging
    d_debugQm: RefCell<Option<String>>,
    /// The number of pending lemmas when we called beginCallDebug
    d_debugNumPendingLemmas: Cell<usize>,
    /// The time stamp when we called beginCallDebug
    d_debugTimeStamp: Cell<Option<Instant>>,
}

impl QuantifiersInferenceManager {
    pub fn new(
        env: &Rc<Env>,
        t: &Weak<dyn Theory>,
        state: &Weak<QuantifiersState>,
        qr: &Weak<QuantifiersRegistry>,
        tr: &Weak<TermRegistry>,
    ) -> Rc<Self> {
        Rc::new_cyclic(|this: &Weak<QuantifiersInferenceManager>| {
            let tstate: Weak<dyn TheoryState> = state.clone();
            let base =
                InferenceManagerBuffered_data::new(env, t, &tstate, "theory::quantifiers::", None);
            Self {
                base,
                d_instantiate: Rc::new(Instantiate::new(env, state, this, qr, tr)),
                d_skolemize: Rc::new(Skolemize::new(env, state, tr)),
                d_debugQm: RefCell::new(None),
                d_debugNumPendingLemmas: Cell::new(0),
                d_debugTimeStamp: Cell::new(None),
            }
        })
    }

    /// get instantiate utility
    pub fn getInstantiate(&self) -> Rc<Instantiate> {
        self.d_instantiate.clone()
    }

    /// get skolemize utility
    pub fn getSkolemize(&self) -> Rc<Skolemize> {
        self.d_skolemize.clone()
    }

    /// Do all pending lemmas, then do all pending phase requirements.
    pub fn doPending(&self) {
        self.doPendingLemmas();
        self.doPendingPhaseRequirements();
    }

    /// Called during QuantifiersEngine::check, before the given module is
    /// run.
    pub fn beginCallDebug(&self, qm: &dyn QuantifiersModule) {
        if !self.base.base.base.isOutputOn(OutputTag::INST_STRATEGY) {
            return;
        }
        Assert!(self.d_debugQm.borrow().is_none());
        *self.d_debugQm.borrow_mut() = Some(qm.identify());
        self.d_debugNumPendingLemmas.set(self.numPendingLemmas());
        self.d_debugTimeStamp.set(Some(Instant::now()));
    }

    /// Called during QuantifiersEngine::check, after the module above is run.
    pub fn endCallDebug(&self) {
        let Some(qm) = self.d_debugQm.borrow_mut().take() else {
            // trace and output is not enabled
            return;
        };
        Assert!(self.numPendingLemmas() >= self.d_debugNumPendingLemmas.get());
        let numLemmas = self.numPendingLemmas() - self.d_debugNumPendingLemmas.get();
        let time = self
            .d_debugTimeStamp
            .get()
            .map(|t| t.elapsed().as_secs_f64())
            .unwrap_or(0.0);
        let isConflict = self.base.base.theoryState().isInConflict();
        if self.base.base.base.isOutputOn(OutputTag::INST_STRATEGY) {
            let out = self.base.base.base.output(OutputTag::INST_STRATEGY);
            let out = &mut *out.borrow_mut();
            stream!(out, "(inst-strategy ", qm);
            if numLemmas > 0 {
                stream!(out, " :inst ", numLemmas);
            }
            stream!(out, " :time ", time);
            if isConflict {
                stream!(out, " :conflict");
            }
            stream!(out, ")", endl);
        }
    }
}

impl TheoryInferenceManager for QuantifiersInferenceManager {
    fn TheoryInferenceManager_data(&self) -> &TheoryInferenceManager_data {
        &self.base.base
    }

    /// InferenceManagerBuffered's override.
    fn notifyInConflict(&self) {
        InferenceManagerBuffered_notifyInConflict(self)
    }
}

impl InferenceManagerBuffered for QuantifiersInferenceManager {
    fn InferenceManagerBuffered_data(&self) -> &InferenceManagerBuffered_data {
        &self.base
    }
}
