//! Port of src/theory/ee_manager_distributed.{h,cpp}.

use std::cell::RefCell;
use std::rc::{Rc, Weak};

use crate::smt::env::Env;
use crate::theory::ee_manager::{EeTheoryInfo, EqEngineManager, EqEngineManager_data};
use crate::theory::ee_setup_info::EeSetupInfo;
use crate::theory::quantifiers::master_eq_notify::MasterNotifyClass;
use crate::theory::shared_solver::SharedSolver;
use crate::theory::theory_engine::TheoryEngine;
use crate::theory::theory_id::{THEORY_FIRST, THEORY_LAST, TheoryId};
use crate::theory::uf::equality_engine::EqualityEngine;
use crate::theory::uf::equality_engine_notify::EqualityEngineNotify;
use crate::{AlwaysAssert, Assert, Unhandled};

/// The (distributed) equality engine manager. This encapsulates an architecture
/// in which all theories maintain their own copy of an equality engine.
///
/// This class is not responsible for actually initializing equality engines in
/// theories (since this class does not have access to the internals of Theory).
/// Instead, it is only responsible for the construction of the equality
/// engine objects themselves. TheoryEngine is responsible for querying this
/// class during finishInit() to determine the equality engines to pass to each
/// theories based on getEeTheoryInfo.
///
/// This class is also responsible for setting up the master equality engine,
/// which is used as a special communication channel to quantifiers engine (e.g.
/// for ensuring quantifiers E-matching is aware of terms from all theories).
pub struct EqEngineManagerDistributed {
    base: EqEngineManager_data,
    /// The master equality engine notify class
    d_masterEENotify: RefCell<Option<Rc<dyn EqualityEngineNotify>>>,
    /// The master equality engine.
    d_masterEqualityEngine: RefCell<Option<Rc<EqualityEngine>>>,
    /// The equality engine of the shared solver / shared terms database.
    d_stbEqualityEngine: RefCell<Option<Rc<EqualityEngine>>>,
}

impl EqEngineManagerDistributed {
    pub fn new(env: &Rc<Env>, te: &Rc<TheoryEngine>, shs: &Rc<dyn SharedSolver>) -> Self {
        Self {
            base: EqEngineManager_data::new(env, te, shs),
            d_masterEENotify: RefCell::new(None),
            d_masterEqualityEngine: RefCell::new(None),
            d_stbEqualityEngine: RefCell::new(None),
        }
    }
}

impl EqEngineManager for EqEngineManagerDistributed {
    fn EqEngineManager_data(&self) -> &EqEngineManager_data {
        &self.base
    }

    /// Initialize theories. This method allocates unique equality engines
    /// per theories and connects them to a master equality engine.
    fn initializeTheories(&self) {
        let c = self.base.base.context();
        // initialize the shared solver
        let sharedSolver = self.base.sharedSolver();
        let mut esis = EeSetupInfo::default();
        if sharedSolver.needsEqualityEngine(&mut esis) {
            // allocate an equality engine for the shared terms database
            let ee = self.allocateEqualityEngine(&esis, &c);
            *self.d_stbEqualityEngine.borrow_mut() = Some(ee.clone());
            sharedSolver.setEqualityEngine(&ee);
        } else {
            Unhandled!("Expected shared solver to use equality engine");
        }

        let logicInfo = self.base.base.logicInfo();
        if logicInfo.isQuantified() {
            // construct the master equality engine
            Assert!(self.d_masterEqualityEngine.borrow().is_none());
            let qe = self.base.te().getQuantifiersEngine();
            Assert!(qe.is_some());
            let qe = qe.expect("a quantifiers engine");
            let notify: Rc<dyn EqualityEngineNotify> =
                Rc::new(MasterNotifyClass::new(&Rc::downgrade(&qe)));
            *self.d_masterEENotify.borrow_mut() = Some(notify.clone());
            *self.d_masterEqualityEngine.borrow_mut() = Some(EqualityEngine::new(
                &self.base.base.env(),
                &c,
                "theory::master",
                Some(&notify),
                false,
                true,
            ));
        }
        let master = self.d_masterEqualityEngine.borrow().clone();
        let te = self.base.te();
        // allocate equality engines per theory
        for theoryId in THEORY_FIRST.0..THEORY_LAST.0 {
            let theoryId = TheoryId(theoryId);
            let Some(t) = te.theoryOf_id(theoryId) else {
                // theory not active, skip
                continue;
            };
            // always allocate an object in d_einfo here
            self.base
                .d_einfo
                .borrow_mut()
                .insert(theoryId, EeTheoryInfo::default());
            let mut esi = EeSetupInfo::default();
            if !t.needsEqualityEngine(&mut esi) {
                // the theory said it doesn't need an equality engine, skip
                continue;
            }
            if esi.d_useMaster {
                // the theory said it wants to use the master equality engine
                let used: Option<Weak<EqualityEngine>> = master.as_ref().map(Rc::downgrade);
                if let Some(eet) = self.base.d_einfo.borrow_mut().get_mut(&theoryId) {
                    eet.d_usedEe = used;
                }
                continue;
            }
            // allocate the equality engine
            let ee = self.allocateEqualityEngine(&esi, &c);
            if let Some(eet) = self.base.d_einfo.borrow_mut().get_mut(&theoryId) {
                eet.d_allocEe = Some(ee.clone());
                // the theory uses the equality engine
                eet.d_usedEe = Some(Rc::downgrade(&ee));
            }
            // if there is a master equality engine
            if let Some(master) = &master {
                // set the master equality engine of the theory's equality engine
                ee.setMasterEqualityEngine(Some(master));
            }
        }
    }

    /// Notify model
    fn notifyModel(&self, _incomplete: bool) {
        // should have a consistent master equality engine
        if let Some(master) = self.d_masterEqualityEngine.borrow().as_ref() {
            AlwaysAssert!(master.consistent());
        }
    }
}
