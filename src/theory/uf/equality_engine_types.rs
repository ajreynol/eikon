//! Port of src/theory/uf/equality_engine_types.h.
//!
//! IDs index the engine's vectors and missing links use `Option`. The
//! transitivity reason waits for EqProof. Cached disequalities own their
//! premise lists, which removes the need for DisequalityReasonRef.

use crate::{Assert, Node, TNode};

pub(super) type EqualityNodeId = usize;
pub(super) type UseListNodeId = usize;
pub(super) type EqualityEdgeId = usize;
pub(super) type TriggerId = usize;
pub(super) type EqualityPair = (EqualityNodeId, EqualityNodeId);

#[derive(Clone, Copy)]
pub(super) enum MergeReasonType {
    MERGED_THROUGH_CONGRUENCE,
    MERGED_THROUGH_EQUALITY,
    MERGED_THROUGH_REFLEXIVITY,
    MERGED_THROUGH_CONSTANTS,
}

pub(super) struct MergeCandidate {
    pub(super) d_t1Id: EqualityNodeId,
    pub(super) d_t2Id: EqualityNodeId,
    pub(super) d_type: MergeReasonType,
    pub(super) d_reason: TNode,
}

impl MergeCandidate {
    pub(super) fn new(
        d_t1Id: EqualityNodeId,
        d_t2Id: EqualityNodeId,
        d_type: MergeReasonType,
        d_reason: TNode,
    ) -> Self {
        Self {
            d_t1Id,
            d_t2Id,
            d_type,
            d_reason,
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct UseListNode {
    pub(super) d_applicationId: EqualityNodeId,
    pub(super) d_nextUseListNodeId: Option<UseListNodeId>,
}

/// A member of a circular class list. The representative carries its size.
#[derive(Clone, Copy)]
pub(super) struct EqualityNode {
    pub(super) d_size: usize,
    pub(super) d_findId: EqualityNodeId,
    pub(super) d_nextId: EqualityNodeId,
    pub(super) d_useList: Option<UseListNodeId>,
}

impl EqualityNode {
    pub(super) fn new(nodeId: EqualityNodeId) -> Self {
        Self {
            d_size: 1,
            d_findId: nodeId,
            d_nextId: nodeId,
            d_useList: None,
        }
    }

    pub(super) fn merge<const ADD_SIZE: bool>(&mut self, other: &mut Self) {
        std::mem::swap(&mut self.d_nextId, &mut other.d_nextId);
        if ADD_SIZE {
            self.d_size += other.d_size;
        } else {
            self.d_size -= other.d_size;
        }
    }

    pub(super) fn usedIn(&mut self, funId: EqualityNodeId, memory: &mut Vec<UseListNode>) {
        let newUseId = memory.len();
        memory.push(UseListNode {
            d_applicationId: funId,
            d_nextUseListNodeId: self.d_useList,
        });
        self.d_useList = Some(newUseId);
    }

    pub(super) fn removeTopFromUseList(&mut self, memory: &mut Vec<UseListNode>) {
        Assert!(self.d_useList == Some(memory.len() - 1));
        self.d_useList = memory
            .pop()
            .expect("application use list entry")
            .d_nextUseListNodeId;
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum FunctionApplicationType {
    APP_EQUALITY,
    APP_UNINTERPRETED,
    APP_INTERPRETED,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct FunctionApplication {
    pub(super) d_type: FunctionApplicationType,
    pub(super) d_a: EqualityNodeId,
    pub(super) d_b: EqualityNodeId,
}

impl FunctionApplication {
    pub(super) fn new(
        d_type: FunctionApplicationType,
        d_a: EqualityNodeId,
        d_b: EqualityNodeId,
    ) -> Self {
        Self { d_type, d_a, d_b }
    }

    pub(super) fn isEquality(self) -> bool {
        self.d_type == FunctionApplicationType::APP_EQUALITY
    }

    pub(super) fn isInterpreted(self) -> bool {
        self.d_type == FunctionApplicationType::APP_INTERPRETED
    }
}

#[derive(Clone, Copy)]
pub(super) struct FunctionApplicationPair {
    pub(super) d_original: FunctionApplication,
    pub(super) d_normalized: FunctionApplication,
}

#[derive(Clone)]
pub(super) struct TriggerInfo {
    pub(super) d_trigger: Node,
    pub(super) d_polarity: bool,
}
