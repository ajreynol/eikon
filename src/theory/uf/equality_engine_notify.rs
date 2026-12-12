//! Port of src/theory/uf/equality_engine_notify.h, through class, merge,
//! constant conflict and disequality notifications. Trigger callbacks wait
//! for trigger registration.

use crate::TNode;

pub trait EqualityEngineNotify {
    fn eqNotifyConstantTermMerge(&self, t1: &TNode, t2: &TNode);
    fn eqNotifyNewClass(&self, t: &TNode);
    fn eqNotifyMerge(&self, t1: &TNode, t2: &TNode);
    fn eqNotifyDisequal(&self, t1: &TNode, t2: &TNode, reason: &TNode);
}
