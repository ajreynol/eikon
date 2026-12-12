//! Port of src/theory/uf/equality_engine_notify.h.

use crate::TNode;
use crate::theory::TheoryId;

pub trait EqualityEngineNotify {
    fn eqNotifyTriggerPredicate(&self, predicate: &TNode, value: bool) -> bool;
    fn eqNotifyTriggerTermEquality(
        &self,
        tag: TheoryId,
        t1: &TNode,
        t2: &TNode,
        value: bool,
    ) -> bool;
    fn eqNotifyConstantTermMerge(&self, t1: &TNode, t2: &TNode);
    fn eqNotifyNewClass(&self, t: &TNode);
    fn eqNotifyMerge(&self, t1: &TNode, t2: &TNode);
    fn eqNotifyDisequal(&self, t1: &TNode, t2: &TNode, reason: &TNode);
}
