//! Port of src/theory/uf/equality_engine_types.h.
//!
//! IDs index the engine's vectors and missing links use `Option`. Cached
//! disequalities own their premise lists, replacing DisequalityReasonRef.

use crate::{Assert, Node, TNode};

pub(super) type EqualityNodeId = usize;
pub(super) type UseListNodeId = usize;
pub(super) type EqualityEdgeId = usize;
pub(super) type TriggerId = usize;
pub(super) type EqualityPair = (EqualityNodeId, EqualityNodeId);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MergeReasonType {
    MERGED_THROUGH_CONGRUENCE,
    MERGED_THROUGH_EQUALITY,
    MERGED_THROUGH_REFLEXIVITY,
    MERGED_THROUGH_CONSTANTS,
    MERGED_THROUGH_TRANS,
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

/// cvc5 at the pin has only the first three: a proper prefix of an
/// application has the type of the application, so that it is merged with
/// the term it spells, and congruence over two n-ary operators is unsound
/// (cvc5-changes.md, "Congruence takes a prefix of an n-ary application for
/// a term"). eikon takes cvc5's fix of that, made after the pin.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum FunctionApplicationType {
    /// This application is an equality a = b
    APP_EQUALITY,
    /// This is an uninterpreted application f(t1, ...., tn)
    APP_UNINTERPRETED,
    /// This is an interpreted application f(t1, ..., tn)
    APP_INTERPRETED,
    /// This is a proper prefix f(t1, ..., ti), i < n, of an uninterpreted
    /// application f(t1, ..., tn).
    ///
    /// Prefixes are distinguished from (full) applications since f may be
    /// n-ary, in which case f(t1, ..., ti) may also be a term. The two must
    /// not be merged by congruence: the term may be equal to an application
    /// g(s1, ..., sj) of another n-ary function, from which we would
    /// unsoundly conclude e.g. that f(t1, ..., ti, t) = g(s1, ..., sj, t).
    APP_PREFIX_UNINTERPRETED,
    /// Same as above, for interpreted applications
    APP_PREFIX_INTERPRETED,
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

    /// Is this (a prefix of) an interpreted application (equality is special,
    /// i.e. not interpreted)
    pub(super) fn isInterpreted(self) -> bool {
        matches!(
            self.d_type,
            FunctionApplicationType::APP_INTERPRETED
                | FunctionApplicationType::APP_PREFIX_INTERPRETED
        )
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
