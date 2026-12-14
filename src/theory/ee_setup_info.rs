//! Port of src/theory/ee_setup_info.h.

use std::rc::Rc;

use crate::theory::uf::equality_engine_notify::EqualityEngineNotify;

/// This is a helper class that encapsulates instructions for how a Theory
/// wishes to initialize and setup notifications with its official equality
/// engine, e.g. via a notification class (eq::EqualityEngineNotify).
///
/// This includes (at a basic level) the arguments to the equality engine
/// constructor that theories may wish to modify. This information is determined
/// by the Theory during needsEqualityEngine.
pub struct EeSetupInfo {
    /// The notification class of the theory. The theory owns it; eikon lends
    /// its `Rc`, from which the equality engine keeps a `Weak`.
    pub d_notify: Option<Rc<dyn EqualityEngineNotify>>,
    /// The name of the equality engine
    pub d_name: String,
    /// Constants are triggers
    pub d_constantsAreTriggers: bool,
    //-------------------------- fine grained notifications
    /// Whether we need to be notified of new equivalence classes
    pub d_notifyNewClass: bool,
    /// Whether we need to be notified of merged equivalence classes
    pub d_notifyMerge: bool,
    /// Whether we need to be notified of disequal equivalence classes
    pub d_notifyDisequal: bool,
    //-------------------------- end fine grained notifications
    /// Whether we want our state to use the master equality engine. This should
    /// be true exclusively for the theory of quantifiers.
    pub d_useMaster: bool,
}

impl Default for EeSetupInfo {
    fn default() -> Self {
        Self {
            d_notify: None,
            d_name: String::new(),
            d_constantsAreTriggers: true,
            d_notifyNewClass: false,
            d_notifyMerge: false,
            d_notifyDisequal: false,
            d_useMaster: false,
        }
    }
}

impl EeSetupInfo {
    /// Does it need notifications when equivalence classes are created?
    pub fn needsNotifyNewClass(&self) -> bool {
        self.d_notifyNewClass
    }
    /// Does it need notifications when equivalence classes are merged?
    pub fn needsNotifyMerge(&self) -> bool {
        self.d_notifyMerge
    }
    /// Does it need notifications when disequalities are generated?
    pub fn needsNotifyDisequal(&self) -> bool {
        self.d_notifyDisequal
    }
}
