//! Port of src/preprocessing/preprocessing_pass.{h,cpp}.
//!
//! The preprocessing pass super class.
//!
//! Implementation of the preprocessing pass super class. Preprocessing passes
//! that inherit from this class, need to pass their name to the constructor to
//! register the pass appropriately. The core of a preprocessing pass lives
//! in applyInternal which operates on a list of assertions and is called from
//! apply() in the super class. The apply() method automatically takes care of
//! the following:
//!
//! - Dumping assertions before and after the pass
//! - Initializing the timer
//! - Tracing and verbosity output
//!
//! Optionally, preprocessing passes can overwrite the initInternal() method to
//! do work that only needs to be done once.
//!
//! eikon: a class with virtual methods, so a trait whose members are in
//! `PreprocessingPass_data` (docs/porting.md, "Inheritance and virtual
//! methods"). The pass context, which cvc5's pass points to without owning,
//! is a `Weak`.

use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::preprocessing::assertion_pipeline::AssertionPipeline;
use crate::preprocessing::preprocessing_pass_context::PreprocessingPassContext;
use crate::smt::env_obj::EnvObj;
use crate::theory::trust_substitutions::TrustSubstitutionMap;
use crate::util::statistics_stats::{CodeTimer, TimerStat};
use crate::{Kind, TNode, stream};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PreprocessingPassResult {
    CONFLICT,
    NO_CONFLICT,
}

pub trait PreprocessingPass {
    fn PreprocessingPass_data(&self) -> &PreprocessingPass_data;

    /// Abstract method that each pass implements to do the actual
    /// preprocessing.
    fn applyInternal(
        &self,
        assertionsToPreprocess: &mut AssertionPipeline,
    ) -> PreprocessingPassResult;
}

impl dyn PreprocessingPass {
    /// Preprocesses a list of assertions assertionsToPreprocess
    pub fn apply(&self, assertionsToPreprocess: &mut AssertionPipeline) -> PreprocessingPassResult {
        let d = self.PreprocessingPass_data();
        let _codeTimer = CodeTimer::new(&d.d_timer, None);
        let verbose = d.base.verbose(2);
        stream!(&mut *verbose.borrow_mut(), &d.d_name, "...\n");
        self.applyInternal(assertionsToPreprocess)
    }
}

pub struct PreprocessingPass_data {
    pub base: EnvObj,
    /// Context for Preprocessing Passes that initializes necessary variables
    pub d_preprocContext: Weak<PreprocessingPassContext>,
    /// Name of pass
    d_name: String,
    /// Timer for registering the preprocessing time of this pass
    d_timer: TimerStat,
}

impl PreprocessingPass_data {
    pub fn new(preprocContext: &Rc<PreprocessingPassContext>, name: &str) -> Self {
        let base = EnvObj::new(&preprocContext.getEnv());
        let d_timer = base
            .statisticsRegistry()
            .registerTimer(&format!("preprocessing::{name}"), None);
        Self {
            base,
            d_preprocContext: Rc::downgrade(preprocContext),
            d_name: name.to_owned(),
            d_timer,
        }
    }

    /// eikon: `d_preprocContext`, followed.
    pub fn preprocContext(&self) -> Rc<PreprocessingPassContext> {
        self.d_preprocContext.get()
    }

    /// Add top level substitutions and update skolem metadata in assertions.
    pub fn addSubstitutions(
        &self,
        assertionsToPreprocess: &mut AssertionPipeline,
        tm: &TrustSubstitutionMap,
    ) {
        let subs = tm.get().getSubstitutions();
        for first in subs.keys() {
            if first.getKind() == Kind::SKOLEM {
                assertionsToPreprocess.removeIteSkolem(&TNode::from(first));
            }
        }
        self.preprocContext().addSubstitutions(tm);
    }
}
