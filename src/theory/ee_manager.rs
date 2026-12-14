//! Port of src/theory/ee_manager.{h,cpp}.
//!
//! EqEngineManager declares virtual methods, so it is a trait whose members
//! are in `EqEngineManager_data` (docs/porting.md, "Inheritance and virtual
//! methods"). An `EeTheoryInfo` owns the equality engine it allocates, in an
//! `Rc` since theories point to it, and points to the one its theory uses with
//! a `Weak`. The map of infos changes during `initializeTheories`, so it is in
//! a `RefCell`, and `getEeTheoryInfo` returns a borrow of an info. The theory
//! engine and the shared solver, which the manager does not own, are `Weak`s.

use std::cell::{Ref, RefCell};
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::context::context::Context;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::ee_setup_info::EeSetupInfo;
use crate::theory::shared_solver::SharedSolver;
use crate::theory::theory_engine::TheoryEngine;
use crate::theory::theory_id::TheoryId;
use crate::theory::uf::equality_engine::EqualityEngine;

/// This is (theory-agnostic) information associated with the management of
/// an equality engine for a single theory. This information is maintained
/// by the manager class below.
///
/// Currently, this simply is the equality engine itself, for memory
/// management purposes.
#[derive(Default)]
pub struct EeTheoryInfo {
    /// Equality engine that is used (if it exists)
    pub d_usedEe: Option<Weak<EqualityEngine>>,
    /// Equality engine allocated specifically for this theory (if it exists)
    pub d_allocEe: Option<Rc<EqualityEngine>>,
}

/// Virtual base class for equality engine managers
pub trait EqEngineManager {
    fn EqEngineManager_data(&self) -> &EqEngineManager_data;

    /// Initialize theories, called during TheoryEngine::finishInit after theory
    /// objects have been created but prior to their final initialization. This
    /// sets up equality engines for all theories.
    ///
    /// This method is context-independent, and is applied once during
    /// the lifetime of TheoryEngine (during finishInit).
    fn initializeTheories(&self);

    /// Get the equality engine theory information for theory with the given id.
    fn getEeTheoryInfo(&self, tid: TheoryId) -> Option<Ref<'_, EeTheoryInfo>> {
        Ref::filter_map(self.EqEngineManager_data().d_einfo.borrow(), |einfo| {
            einfo.get(&tid)
        })
        .ok()
    }

    /// Allocate equality engine that is context-dependent on c with info esi
    fn allocateEqualityEngine(&self, esi: &EeSetupInfo, c: &Context) -> Rc<EqualityEngine> {
        let env = self.EqEngineManager_data().base.env();
        // if the notify is null, the theory doesn't care about explicit
        // notifications
        EqualityEngine::new(
            &env,
            c,
            &esi.d_name,
            esi.d_notify.as_ref(),
            esi.d_constantsAreTriggers,
            true,
        )
    }

    /// Notify this class that we are about to terminate with a model. This method
    /// is for debugging only.
    ///
    /// @param incomplete Whether we are answering "unknown" instead of "sat".
    fn notifyModel(&self, _incomplete: bool) {}
}

pub struct EqEngineManager_data {
    pub(crate) base: EnvObj,
    /// Reference to the theory engine
    pub(crate) d_te: Weak<dyn TheoryEngine>,
    /// Reference to the shared solver
    pub(crate) d_sharedSolver: Weak<dyn SharedSolver>,
    /// Information related to the equality engine, per theory.
    pub(crate) d_einfo: RefCell<BTreeMap<TheoryId, EeTheoryInfo>>,
}

impl EqEngineManager_data {
    /// @param te Reference to the theory engine
    /// @param sharedSolver The shared solver that is being used in combination
    /// with this equality engine manager
    pub fn new(env: &Rc<Env>, te: &Rc<dyn TheoryEngine>, shs: &Rc<dyn SharedSolver>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_te: Rc::downgrade(te),
            d_sharedSolver: Rc::downgrade(shs),
            d_einfo: RefCell::new(BTreeMap::new()),
        }
    }

    pub(crate) fn te(&self) -> Rc<dyn TheoryEngine> {
        self.d_te.get()
    }

    pub(crate) fn sharedSolver(&self) -> Rc<dyn SharedSolver> {
        self.d_sharedSolver.get()
    }
}
