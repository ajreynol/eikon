//! Port of src/theory/quantifiers/master_eq_notify.{h,cpp}.
//!
//! Notification class for the master equality engine.
//!
//! The quantifiers engine, which the quantifiers theory owns, is a `Weak`.

use std::rc::Weak;

use crate::TNode;
use crate::base::pointer::Pointer;
use crate::theory::TheoryId;
use crate::theory::quantifiers_engine::QuantifiersEngine;
use crate::theory::uf::equality_engine_notify::EqualityEngineNotify;

/// notify class for master equality engine
pub struct MasterNotifyClass {
    /// Pointer to quantifiers engine
    d_quantEngine: Weak<QuantifiersEngine>,
}

impl MasterNotifyClass {
    pub fn new(qe: &Weak<QuantifiersEngine>) -> Self {
        Self {
            d_quantEngine: qe.clone(),
        }
    }
}

impl EqualityEngineNotify for MasterNotifyClass {
    /// Called when a new equivalence class is created in the master equality
    /// engine.
    fn eqNotifyNewClass(&self, t: &TNode) {
        self.d_quantEngine.get().eqNotifyNewClass(t);
    }

    fn eqNotifyTriggerPredicate(&self, _predicate: &TNode, _value: bool) -> bool {
        true
    }

    fn eqNotifyTriggerTermEquality(
        &self,
        _tag: TheoryId,
        _t1: &TNode,
        _t2: &TNode,
        _value: bool,
    ) -> bool {
        true
    }

    fn eqNotifyConstantTermMerge(&self, _t1: &TNode, _t2: &TNode) {}

    /// Merges are not forwarded to the quantifiers engine, so that relevant
    /// terms in the term database come only from facts.
    fn eqNotifyMerge(&self, _t1: &TNode, _t2: &TNode) {}

    fn eqNotifyDisequal(&self, _t1: &TNode, _t2: &TNode, _reason: &TNode) {}
}
