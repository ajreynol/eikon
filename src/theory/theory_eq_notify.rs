//! Port of src/theory/theory_eq_notify.h.
//!
//! A theory's own notification class derives from this one in cvc5; in eikon
//! it holds a `TheoryEqNotifyClass` as `base` and calls it for the methods it
//! does not override.

use std::rc::{Rc, Weak};

use crate::TNode;
use crate::base::pointer::Pointer;
use crate::theory::theory_id::TheoryId;
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::theory::uf::equality_engine_notify::EqualityEngineNotify;

/// The default class for equality engine callbacks for a theory. This forwards
/// calls for trigger predicates, trigger term equalities and conflicts due to
/// constant merges to the provided theory inference manager.
pub struct TheoryEqNotifyClass {
    /// Reference to the theory inference manager
    pub(crate) d_im: Weak<dyn TheoryInferenceManager>,
}

impl TheoryEqNotifyClass {
    pub fn new(im: &Weak<dyn TheoryInferenceManager>) -> Self {
        Self { d_im: im.clone() }
    }

    fn im(&self) -> Rc<dyn TheoryInferenceManager> {
        self.d_im.get()
    }
}

impl EqualityEngineNotify for TheoryEqNotifyClass {
    fn eqNotifyTriggerPredicate(&self, predicate: &TNode, value: bool) -> bool {
        if value {
            return self.im().propagateLit(predicate);
        }
        self.im().propagateLit(&predicate.notNode())
    }

    fn eqNotifyTriggerTermEquality(
        &self,
        _tag: TheoryId,
        t1: &TNode,
        t2: &TNode,
        value: bool,
    ) -> bool {
        if value {
            return self.im().propagateLit(&t1.eqNode(t2));
        }
        self.im().propagateLit(&t1.eqNode(t2).notNode())
    }

    fn eqNotifyConstantTermMerge(&self, t1: &TNode, t2: &TNode) {
        self.im().conflictEqConstantMerge(t1, t2);
    }

    fn eqNotifyNewClass(&self, _t: &TNode) {
        // do nothing
    }

    fn eqNotifyMerge(&self, _t1: &TNode, _t2: &TNode) {
        // do nothing
    }

    fn eqNotifyDisequal(&self, _t1: &TNode, _t2: &TNode, _reason: &TNode) {
        // do nothing
    }
}
