//! Port of src/theory/quantifiers/quant_module.{h,cpp}.
//!
//! quantifier module
//!
//! QuantifiersModule declares virtual methods, so it is a trait whose
//! members are in `QuantifiersModule_data` (docs/porting.md, "Inheritance
//! and virtual methods"). Its references to the state, inference manager and
//! registries, which the quantifiers theory owns, are `Weak`s, and its
//! getters return the `Rc`s. `beginCallDebug` and `endCallDebug` pass the
//! module itself on, so they are provided for the modules' own types
//! (`where Self: Sized`), from which the modules call them.

use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::node::{Node, TNode};
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::incomplete_id::IncompleteId;
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_registry::QuantifiersRegistry;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::term_database::TermDb;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::theory::{EFFORT_LAST_CALL, Effort};
use crate::theory::theory_engine::TheoryEngine;
use crate::theory::theory_state::TheoryState;
use crate::theory::uf::equality_engine::EqualityEngine;

/// effort levels for quantifiers modules check
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum QEffort {
    /// conflict effort, for conflict-based instantiation
    QEFFORT_CONFLICT,
    /// standard effort, for heuristic instantiation
    QEFFORT_STANDARD,
    /// model effort, for model-based instantiation
    QEFFORT_MODEL,
    /// last call effort, for last resort techniques
    QEFFORT_LAST_CALL,
    /// none
    QEFFORT_NONE,
}
pub use QEffort::*;

impl QEffort {
    /// The effort of the given number, in the order above.
    pub fn from_u32(i: u32) -> QEffort {
        match i {
            0 => QEFFORT_CONFLICT,
            1 => QEFFORT_STANDARD,
            2 => QEFFORT_MODEL,
            3 => QEFFORT_LAST_CALL,
            _ => QEFFORT_NONE,
        }
    }
}

/// The members of QuantifiersModule.
pub struct QuantifiersModule_data {
    pub base: EnvObj,
    /// Reference to the state of the quantifiers engine
    pub d_qstate: Weak<QuantifiersState>,
    /// Reference to the quantifiers inference manager
    pub d_qim: Weak<QuantifiersInferenceManager>,
    /// Reference to the quantifiers registry
    pub d_qreg: Weak<QuantifiersRegistry>,
    /// Reference to the term registry
    pub d_treg: Weak<TermRegistry>,
}

impl QuantifiersModule_data {
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        qim: &Weak<QuantifiersInferenceManager>,
        qr: &Weak<QuantifiersRegistry>,
        tr: &Weak<TermRegistry>,
    ) -> Self {
        Self {
            base: EnvObj::new(env),
            d_qstate: qs.clone(),
            d_qim: qim.clone(),
            d_qreg: qr.clone(),
            d_treg: tr.clone(),
        }
    }
}

/// QuantifiersModule class
/// This is the virtual class for defining subsolvers of the quantifiers
/// theory. It has a similar interface to a Theory object.
pub trait QuantifiersModule {
    fn QuantifiersModule_data(&self) -> &QuantifiersModule_data;

    /// Presolve.
    /// Called at the beginning of check-sat call.
    fn presolve(&self) {}

    /// Needs check.
    /// Returns true if this module wishes a call to be made
    /// to check(e) during QuantifiersEngine::check(e).
    fn needsCheck(&self, e: Effort) -> bool {
        e >= EFFORT_LAST_CALL
    }

    /// Needs model.
    /// Whether this module needs a model built during a
    /// call to QuantifiersEngine::check(e)
    /// It returns one of QEFFORT_* from the enumeration above.
    /// which specifies the quantifiers effort in which it requires the model
    /// to be built.
    fn needsModel(&self, _e: Effort) -> QEffort {
        QEFFORT_NONE
    }

    /// Reset.
    /// Called at the beginning of QuantifiersEngine::check(e).
    fn reset_round(&self, _e: Effort) {}

    /// Check.
    ///   Called during QuantifiersEngine::check(e) depending
    ///   if needsCheck(e) returns true.
    fn check(&self, e: Effort, quant_e: QEffort);

    /// Check complete?
    /// Returns false if the module's reasoning was globally incomplete
    /// (e.g. "sat" must be replaced with "incomplete").
    /// This is called just before the quantifiers engine will return
    /// with no lemmas added during a LAST_CALL effort check.
    /// If this method returns false, it should update incId to the reason for
    /// why the module was incomplete.
    fn checkComplete(&self, _incId: &mut IncompleteId) -> bool {
        true
    }

    /// Check was complete for quantified formula q
    /// If for each quantified formula q, some module returns true for
    /// checkCompleteFor( q ),
    /// and no lemmas are added by the quantifiers theory, then we may answer
    /// "sat", unless
    /// we are incomplete for other reasons.
    fn checkCompleteFor(&self, _q: &Node) -> bool {
        false
    }

    /// Check ownership
    /// Called once for new quantified formulas that are registered by the
    /// quantifiers theory. The primary purpose of this function is to
    /// establish if this module is the owner of quantified formula q.
    fn checkOwnership(&self, _q: &Node) {}

    /// Register quantifier
    /// Called once for new quantified formulas q that are pre-registered by
    /// the quantifiers theory, after internal ownership of quantified formulas
    /// is finalized. This does context-independent initialization of this
    /// module for quantified formula q.
    fn registerQuantifier(&self, _q: &Node) {}

    /// Pre-register quantifier
    /// Called once for new quantified formulas that are
    /// pre-registered by the quantifiers theory, after
    /// internal ownership of quantified formulas is finalized.
    fn preRegisterQuantifier(&self, _q: &Node) {}

    /// Assert node.
    /// Called when a quantified formula q is asserted to the quantifiers
    /// theory
    fn assertNode(&self, _q: &Node) {}

    /// notify preprocessed assertion
    fn ppNotifyAssertions(&self, _assertions: &[Node]) {}

    /// Called when the quantifiers engine is initialized, for the theory
    /// engine te.
    fn finishInit(&self, _te: &Rc<TheoryEngine>) {}

    /// Identify this module (for debugging, dynamic configuration, etc..).
    /// This name is printed in -o inst-strategy.
    fn identify(&self) -> String;

    //----------------------------general queries
    /// get currently used the equality engine
    fn getEqualityEngine(&self) -> Rc<EqualityEngine> {
        self.getState()
            .getEqualityEngine()
            .expect("the quantifiers state has an equality engine")
    }

    /// are n1 and n2 equal in the current used equality engine?
    fn areEqual(&self, n1: &TNode, n2: &TNode) -> bool {
        self.getState().areEqual(n1, n2)
    }

    /// are n1 and n2 disequal in the current used equality engine?
    fn areDisequal(&self, n1: &TNode, n2: &TNode) -> bool {
        self.getState().areDisequal(n1, n2)
    }

    /// get the representative of n in the current used equality engine
    fn getRepresentative(&self, n: &TNode) -> TNode {
        self.getState().getRepresentative(n)
    }

    /// get currently used term database
    fn getTermDatabase(&self) -> Rc<TermDb> {
        self.getTermRegistry().getTermDatabase()
    }

    /// get the quantifiers state
    fn getState(&self) -> Rc<QuantifiersState> {
        self.QuantifiersModule_data().d_qstate.get()
    }

    /// get the quantifiers inference manager
    fn getInferenceManager(&self) -> Rc<QuantifiersInferenceManager> {
        self.QuantifiersModule_data().d_qim.get()
    }

    /// get the quantifiers registry
    fn getQuantifiersRegistry(&self) -> Rc<QuantifiersRegistry> {
        self.QuantifiersModule_data().d_qreg.get()
    }

    /// get the term registry
    fn getTermRegistry(&self) -> Rc<TermRegistry> {
        self.QuantifiersModule_data().d_treg.get()
    }
    //----------------------------end general queries

    /// Begin debug call for -t inst-strategy and -o inst-strategy
    fn beginCallDebug(&self)
    where
        Self: Sized,
    {
        self.getInferenceManager().beginCallDebug(self);
    }

    /// End debug call for -t inst-strategy and -o inst-strategy
    fn endCallDebug(&self) {
        self.getInferenceManager().endCallDebug();
    }
}
