//! Port of src/theory/quantifiers/ematching/inst_strategy.{h,cpp}.
//!
//! Instantiation engine strategy base class
//!
//! InstStrategy declares virtual methods, so it is a trait whose members are
//! in `InstStrategy_data` (docs/porting.md, "Inheritance and virtual
//! methods"). A strategy is in a `RefCell`, which the instantiation engine
//! holds, so the methods that change it take `&mut self`. The trigger
//! database, which the instantiation engine owns, the state, the inference
//! manager and the registries are `Weak`s.

use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::node::Node;
use crate::options::quantifiers_options::UserPatMode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::quantifiers::ematching::trigger_database::TriggerDatabase;
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_registry::QuantifiersRegistry;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::theory::Effort;

/// A status response to process
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InstStrategyStatus {
    // the strategy is not finished
    STATUS_UNFINISHED,
    // the status of the strategy is unknown
    STATUS_UNKNOWN,
}

/// The members of InstStrategy.
pub struct InstStrategy_data {
    pub base: EnvObj,
    /// reference to the trigger database
    pub d_td: Weak<TriggerDatabase>,
    /// The quantifiers state object
    pub d_qstate: Weak<QuantifiersState>,
    /// The quantifiers inference manager object
    pub d_qim: Weak<QuantifiersInferenceManager>,
    /// Reference to the quantifiers registry
    pub d_qreg: Weak<QuantifiersRegistry>,
    /// Reference to the term registry
    #[allow(dead_code)]
    pub d_treg: Weak<TermRegistry>,
}

impl InstStrategy_data {
    pub fn new(
        env: &Rc<Env>,
        td: &Weak<TriggerDatabase>,
        qs: &Weak<QuantifiersState>,
        qim: &Weak<QuantifiersInferenceManager>,
        qr: &Weak<QuantifiersRegistry>,
        tr: &Weak<TermRegistry>,
    ) -> Self {
        Self {
            base: EnvObj::new(env),
            d_td: td.clone(),
            d_qstate: qs.clone(),
            d_qim: qim.clone(),
            d_qreg: qr.clone(),
            d_treg: tr.clone(),
        }
    }
}

/// A base class for instantiation strategies within E-matching.
pub trait InstStrategy {
    fn InstStrategy_data(&self) -> &InstStrategy_data;

    /// presolve
    fn presolve(&mut self) {}
    /// reset instantiation
    fn processResetInstantiationRound(&mut self, effort: Effort);
    /// process method, returns a status
    fn process(&mut self, f: &Node, effort: Effort, e: i32) -> InstStrategyStatus;
    /// identify
    fn identify(&self) -> String {
        "Unknown".to_string()
    }

    /// Get the current user pat mode, which may be interleaved based on counters
    /// maintained by the quantifiers state.
    fn getInstUserPatMode(&self) -> UserPatMode {
        let d = self.InstStrategy_data();
        let upm = d.base.options().borrow().quantifiers().userPatternsQuant;
        if upm == UserPatMode::INTERLEAVE {
            return if d.d_qstate.get().getInstRounds() % 2 == 0 {
                UserPatMode::USE
            } else {
                UserPatMode::RESORT
            };
        }
        upm
    }
}
