//! Port of src/theory/uf/equality_engine.{h,cpp}.
//!
//! Term registration, congruence closure, interpreted applications, triggers
//! and the explanation graph. The engine restores its tables after the
//! context restores their counters. It reconstructs intermediate equality
//! proofs for conversion to CDProof in eq_proof.rs.

use std::cell::{Cell, RefCell};
use std::collections::VecDeque;
use std::rc::{Rc, Weak};

use super::eq_proof::EqProof;
use super::equality_engine_notify::EqualityEngineNotify;
use super::equality_engine_types::*;
use super::proof_equality_engine::ProofEqEngine;
use FunctionApplicationType::*;
use MergeReasonType::*;

use crate::context::cdhashmap::CDHashMap;
use crate::context::cdo::CDO;
use crate::context::context::{Context, ContextNotifyObj};
use crate::expr::metakind::MetaKind;
use crate::expr::metakind::metakind::getMinArityForKind;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::{THEORY_LAST, TheoryId, TheoryIdSet, TheoryIdSetUtil};
use crate::util::hash::{HashMap, HashSet};
use crate::util::statistics_stats::IntStat;
use crate::{
    AlwaysAssert, Assert, Kind, KindMap, Node, NodeBuilder, NodeManager, TNode, Unreachable,
};

struct Statistics {
    d_mergesCount: IntStat,
    d_termsCount: IntStat,
    d_functionTermsCount: IntStat,
}

struct BfsData {
    d_nodeId: EqualityNodeId,
    d_edgeId: Option<EqualityEdgeId>,
    d_previousIndex: usize,
}

/// Walks the chosen explanation path from its target back to its source.
struct ExplanationPath {
    d_queue: Vec<BfsData>,
    d_currentIndex: usize,
    d_currentEdge: Option<EqualityEdgeId>,
}

impl Iterator for ExplanationPath {
    type Item = (EqualityNodeId, EqualityEdgeId);

    fn next(&mut self) -> Option<Self::Item> {
        let edge = self.d_currentEdge?;
        let current = &self.d_queue[self.d_currentIndex];
        self.d_currentEdge = current.d_edgeId;
        self.d_currentIndex = current.d_previousIndex;
        Some((current.d_nodeId, edge))
    }
}

type EqProofCache = HashMap<EqualityPair, Option<Rc<EqProof>>>;

struct ScopedBool<'a> {
    d_watch: &'a Cell<bool>,
    d_oldValue: bool,
}

impl Drop for ScopedBool<'_> {
    fn drop(&mut self) {
        self.d_watch.set(self.d_oldValue);
    }
}

struct EqualityEdge {
    d_nodeId: EqualityNodeId,
    d_nextId: Option<EqualityEdgeId>,
    d_mergeType: MergeReasonType,
    d_reason: TNode,
}

/// Two consecutive entries watch the two sides of a single trigger.
struct Trigger {
    d_classId: EqualityNodeId,
    d_nextTrigger: Option<TriggerId>,
    d_info: TriggerInfo,
}

#[derive(Clone, Default)]
struct PropagatedDisequality {
    d_tags: TheoryIdSet,
    d_reasons: Rc<[EqualityPair]>,
}

#[derive(Default, Clone)]
struct TriggerTermSet {
    d_tags: TheoryIdSet,
    d_triggers: Vec<EqualityNodeId>,
}

impl TriggerTermSet {
    fn getTrigger(&self, tag: TheoryId) -> Option<EqualityNodeId> {
        TheoryIdSetUtil::setContains(tag, self.d_tags)
            .then(|| self.d_triggers[TheoryIdSetUtil::setIndex(tag, self.d_tags)])
    }

    fn insert(&mut self, tag: TheoryId, id: EqualityNodeId) {
        Assert!(self.getTrigger(tag).is_none());
        self.d_tags = TheoryIdSetUtil::setInsert(tag, self.d_tags);
        self.d_triggers
            .insert(TheoryIdSetUtil::setIndex(tag, self.d_tags), id);
    }
}

struct TriggerSetUpdate {
    d_classId: EqualityNodeId,
    d_oldValue: Option<Rc<TriggerTermSet>>,
}

struct TaggedEquality {
    d_equalityId: EqualityNodeId,
    d_triggerSet: Rc<TriggerTermSet>,
    d_lhs: bool,
}

/// The trigger sets and disequalities seen before the class lists are spliced.
struct TriggerTermMerge {
    d_classId: EqualityNodeId,
    d_class1: Option<Rc<TriggerTermSet>>,
    d_class2: Option<Rc<TriggerTermSet>>,
    d_class1Disequalities: Vec<TaggedEquality>,
    d_class2Disequalities: Vec<TaggedEquality>,
}

#[derive(Default)]
struct EqualityEngineState {
    d_congruenceKinds: KindMap,
    d_congruenceKindsInterpreted: KindMap,
    d_congruenceKindsExtOperators: KindMap,
    d_nodeIds: HashMap<TNode, EqualityNodeId>,
    d_applicationLookup: HashMap<FunctionApplication, EqualityNodeId>,
    d_applicationLookups: Vec<FunctionApplication>,
    d_nodes: Vec<Node>,
    d_applications: Vec<Option<FunctionApplicationPair>>,
    d_equalityNodes: Vec<EqualityNode>,
    d_useListNodes: Vec<UseListNode>,
    d_assertedEqualities: Vec<Option<EqualityPair>>,
    d_equalityEdges: Vec<EqualityEdge>,
    d_equalityGraph: Vec<Option<EqualityEdgeId>>,
    d_equalityTriggers: Vec<Trigger>,
    d_nodeTriggers: Vec<Option<TriggerId>>,
    d_nodeIndividualTrigger: Vec<Option<Rc<TriggerTermSet>>>,
    d_triggerTermSetUpdates: Vec<TriggerSetUpdate>,
    d_isConstant: Vec<bool>,
    d_subtermsToEvaluate: Vec<usize>,
    d_evaluationQueue: VecDeque<EqualityNodeId>,
    d_subtermEvaluates: Vec<EqualityNodeId>,
    d_isEquality: Vec<bool>,
    d_isInternal: Vec<bool>,
    d_propagationQueue: VecDeque<MergeCandidate>,
}

/// Incremental congruence closure over registered terms.
pub struct EqualityEngine {
    d_env: EnvObj,
    d_masterEqualityEngine: RefCell<Option<Weak<EqualityEngine>>>,
    /// Proof equality engine, which an inference manager owns.
    d_proofEqualityEngine: RefCell<Option<Weak<ProofEqEngine>>>,
    d_state: RefCell<EqualityEngineState>,
    d_done: CDO<bool>,
    d_notify: Option<Weak<dyn EqualityEngineNotify>>,
    d_applicationLookupsCount: CDO<usize>,
    d_nodesCount: CDO<usize>,
    d_assertedEqualitiesCount: CDO<usize>,
    d_equalityTriggersCount: CDO<usize>,
    d_triggerTermSetUpdatesSize: CDO<usize>,
    d_subtermEvaluatesSize: CDO<usize>,
    d_propagatedDisequalities: CDHashMap<EqualityPair, PropagatedDisequality>,
    d_stats: Statistics,
    d_inPropagate: Cell<bool>,
    d_constantsAreTriggers: bool,
    d_anyTermsAreTriggers: bool,
    d_true: Node,
    d_false: Node,
    d_name: String,
    // The context keeps a weak notification link and outlives the counters.
    _d_context: Rc<Context>,
}

impl EqualityEngine {
    // True and false are registered while the tables are still empty.
    const TRUE_ID: EqualityNodeId = 0;
    const FALSE_ID: EqualityNodeId = 1;

    pub fn new(
        env: &Rc<Env>,
        context: &Context,
        name: &str,
        notify: Option<&Rc<dyn EqualityEngineNotify>>,
        constantsAreTriggers: bool,
        anyTermTriggers: bool,
    ) -> Rc<Self> {
        let sr = env.getStatisticsRegistry();
        let d_stats = Statistics {
            d_mergesCount: sr.registerInt(&format!("{name}::mergesCount"), None),
            d_termsCount: sr.registerInt(&format!("{name}::termsCount"), None),
            d_functionTermsCount: sr.registerInt(&format!("{name}::functionTermsCount"), None),
        };
        // cvc5 publishes this statistic but never updates it.
        sr.registerInt(&format!("{name}::constantTermsCount"), None);
        let nm = env.getNodeManager();
        let mut ee = Self {
            d_env: EnvObj::new(env),
            d_masterEqualityEngine: RefCell::default(),
            d_proofEqualityEngine: RefCell::default(),
            d_state: RefCell::default(),
            d_done: CDO::new(context, Some(&false)),
            d_notify: None,
            d_applicationLookupsCount: CDO::new(context, Some(&0)),
            d_nodesCount: CDO::new(context, Some(&0)),
            d_assertedEqualitiesCount: CDO::new(context, Some(&0)),
            d_equalityTriggersCount: CDO::new(context, Some(&0)),
            d_triggerTermSetUpdatesSize: CDO::new(context, Some(&0)),
            d_subtermEvaluatesSize: CDO::new(context, Some(&0)),
            d_propagatedDisequalities: CDHashMap::new(context),
            d_stats,
            d_inPropagate: Cell::new(false),
            d_constantsAreTriggers: constantsAreTriggers,
            d_anyTermsAreTriggers: anyTermTriggers,
            d_true: nm.mkConst(&true),
            d_false: nm.mkConst(&false),
            d_name: name.to_owned(),
            _d_context: context.this(),
        };
        ee.addTermInternal(&ee.d_true, false);
        ee.addTermInternal(&ee.d_false, false);
        Assert!(ee.d_state.borrow().getNodeId(&ee.d_true) == Self::TRUE_ID);
        Assert!(ee.d_state.borrow().getNodeId(&ee.d_false) == Self::FALSE_ID);
        ee.d_notify = notify.map(Rc::downgrade);
        let ee = Rc::new(ee);
        let contextNotify: Rc<dyn ContextNotifyObj> = ee.clone();
        context.addNotifyObjPost(Rc::downgrade(&contextNotify));
        ee
    }

    pub fn setMasterEqualityEngine(&self, master: Option<&Rc<EqualityEngine>>) {
        let mut current = self.d_masterEqualityEngine.borrow_mut();
        Assert!(current.is_none());
        *current = master.map(Rc::downgrade);
    }

    /// Set the proof equality engine for this one.
    pub fn setProofEqualityEngine(&self, pfee: Option<&Rc<ProofEqEngine>>) {
        let mut current = self.d_proofEqualityEngine.borrow_mut();
        Assert!(current.is_none());
        *current = pfee.map(Rc::downgrade);
    }

    /// Get the proof equality engine, if it exists.
    pub fn getProofEqualityEngine(&self) -> Option<Rc<ProofEqEngine>> {
        self.d_proofEqualityEngine.borrow().as_ref().map(|pfee| {
            pfee.upgrade()
                .expect("proof equality engine must outlive its equality engine")
        })
    }

    fn masterEqualityEngine(&self) -> Option<Rc<EqualityEngine>> {
        self.d_masterEqualityEngine.borrow().as_ref().map(|master| {
            master
                .upgrade()
                .expect("master equality engine must outlive its clients")
        })
    }

    fn notify(&self) -> Option<Rc<dyn EqualityEngineNotify>> {
        self.d_notify
            .as_ref()
            .map(|n| n.upgrade().expect("equality engine notification owner"))
    }

    pub fn addFunctionKind(&self, fun: Kind, interpreted: bool, extOperator: bool) {
        let mut state = self.d_state.borrow_mut();
        state.d_congruenceKinds.set(fun);
        if fun != Kind::EQUAL {
            if interpreted {
                state.d_congruenceKindsInterpreted.set(fun);
            }
            if extOperator {
                state.d_congruenceKindsExtOperators.set(fun);
            }
        }
    }

    pub fn isFunctionKind(&self, fun: Kind) -> bool {
        self.d_state.borrow().d_congruenceKinds.test(fun)
    }

    pub fn isInterpretedFunctionKind(&self, fun: Kind) -> bool {
        self.d_state.borrow().d_congruenceKindsInterpreted.test(fun)
    }

    pub fn isExternalOperatorKind(&self, fun: Kind) -> bool {
        self.d_state
            .borrow()
            .d_congruenceKindsExtOperators
            .test(fun)
    }

    pub fn addTerm(&self, t: &TNode) {
        self.addTermInternal(t, false);
    }

    fn newNode(&self, state: &mut EqualityEngineState, node: &TNode) -> EqualityNodeId {
        self.d_stats.d_termsCount.inc();
        let id = state.d_nodes.len();
        state.d_nodeIds.insert(node.clone(), id);
        state.d_nodes.push(Node::from(node));
        state.d_applications.push(None);
        state.d_equalityGraph.push(None);
        state.d_nodeTriggers.push(None);
        state.d_nodeIndividualTrigger.push(None);
        state.d_isConstant.push(false);
        state.d_subtermsToEvaluate.push(0);
        state.d_isEquality.push(false);
        state.d_isInternal.push(true);
        state.d_equalityNodes.push(EqualityNode::new(id));
        self.d_nodesCount.set(&state.d_nodes.len());
        id
    }

    fn newApplicationNode(
        &self,
        original: &TNode,
        t1: EqualityNodeId,
        t2: EqualityNodeId,
        ty: FunctionApplicationType,
    ) -> EqualityNodeId {
        self.d_stats.d_functionTermsCount.inc();
        let mut state = self.d_state.borrow_mut();
        let funId = self.newNode(&mut state, original);
        let funOriginal = FunctionApplication::new(ty, t1, t2);
        let funNormalized = state.normalize(funOriginal);
        state.d_applications[funId] = Some(FunctionApplicationPair {
            d_original: funOriginal,
            d_normalized: funNormalized,
        });
        state.updateApplicationLookup(funNormalized, funId);
        self.d_applicationLookupsCount
            .set(&state.d_applicationLookups.len());
        let EqualityEngineState {
            d_equalityNodes,
            d_useListNodes,
            ..
        } = &mut *state;
        d_equalityNodes[t1].usedIn(funId, d_useListNodes);
        d_equalityNodes[t2].usedIn(funId, d_useListNodes);
        funId
    }

    fn addTermInternal(&self, t: &TNode, isOperator: bool) {
        if self.hasTerm(t) || !self.consistent() {
            return;
        }
        let tk = t.getKind();
        let result = if tk == Kind::EQUAL {
            self.addTermInternal(&t[0], false);
            self.addTermInternal(&t[1], false);
            if !self.consistent() {
                return;
            }
            let (t0id, t1id) = {
                let state = self.d_state.borrow();
                (state.getNodeId(&t[0]), state.getNodeId(&t[1]))
            };
            let id = self.newApplicationNode(t, t0id, t1id, APP_EQUALITY);
            let mut state = self.d_state.borrow_mut();
            state.d_isInternal[id] = false;
            state.d_isEquality[id] = true;
            id
        } else if t.getNumChildren() > 0 && self.isFunctionKind(tk) {
            let tOp = t.getOperator();
            self.addTermInternal(&tOp, !self.isExternalOperatorKind(tk));
            if !self.consistent() {
                return;
            }
            let mut id = self.d_state.borrow().getNodeId(&tOp);
            let interpreted = self.isInterpretedFunctionKind(tk);
            // cvc5 at the pin gives every prefix the full application's type
            // (cvc5-changes.md, "Congruence takes a prefix of an n-ary
            // application for a term"); this is its fix, made after the pin.
            let (prefixType, fullType) = if interpreted {
                (APP_PREFIX_INTERPRETED, APP_INTERPRETED)
            } else {
                (APP_PREFIX_UNINTERPRETED, APP_UNINTERPRETED)
            };
            let nchild = t.getNumChildren();
            for (i, child) in t.into_iter().enumerate() {
                self.addTermInternal(child, false);
                if !self.consistent() {
                    return;
                }
                let childId = self.d_state.borrow().getNodeId(child);
                // Add the application. Note that only the last one represents
                // t, the others are prefixes, which must not be merged with
                // actual terms.
                let ty = if i + 1 < nchild { prefixType } else { fullType };
                id = self.newApplicationNode(t, id, childId, ty);
            }
            let mut state = self.d_state.borrow_mut();
            state.d_isInternal[id] = false;
            state.d_isConstant[id] = t.isConst();
            if interpreted {
                state.d_subtermsToEvaluate[id] = t.getNumChildren();
                for child in t {
                    if state.isConstant(state.getNodeId(child)) {
                        state.subtermEvaluates(id);
                    }
                }
                self.d_subtermEvaluatesSize
                    .set(&state.d_subtermEvaluates.len());
            }
            id
        } else {
            let mut state = self.d_state.borrow_mut();
            let id = self.newNode(&mut state, t);
            state.d_isInternal[id] = isOperator;
            state.d_isConstant[id] = !isOperator && t.isConst();
            id
        };

        if tk != Kind::EQUAL {
            if let Some(notify) = self.notify() {
                notify.eqNotifyNewClass(t);
            }
            if self.d_constantsAreTriggers && self.d_state.borrow().d_isConstant[result] {
                let set = TriggerTermSet {
                    d_tags: TheoryIdSetUtil::AllTheories,
                    d_triggers: vec![result; THEORY_LAST.0 as usize],
                };
                self.setTriggerTermSet(result, Rc::new(set));
            }
        }
        let isInternal = self.d_state.borrow().d_isInternal[result];
        if !isInternal && let Some(master) = self.masterEqualityEngine() {
            master.addTermInternal(t, false);
        }
        self.propagate();
        Assert!(self.d_state.borrow().getNodeId(t) == result);
    }

    pub fn hasTerm(&self, t: &TNode) -> bool {
        self.d_state.borrow().d_nodeIds.contains_key(t)
    }

    fn assertEqualityInternal(&self, t1: &TNode, t2: &TNode, reason: &TNode) {
        if !self.consistent() {
            return;
        }
        self.addTermInternal(t1, false);
        self.addTermInternal(t2, false);
        if !self.consistent() {
            return;
        }
        let mut state = self.d_state.borrow_mut();
        let t1Id = state.getNodeId(t1);
        let t2Id = state.getNodeId(t2);
        state.d_propagationQueue.push_back(MergeCandidate::new(
            t1Id,
            t2Id,
            MERGED_THROUGH_EQUALITY,
            reason.clone(),
        ));
    }

    /// The caller keeps `reason` alive until this assertion is backtracked.
    pub fn assertPredicate(&self, t: &TNode, polarity: bool, reason: &TNode) -> bool {
        Assert!(t.getKind() != Kind::EQUAL);
        let b = if polarity {
            &self.d_true
        } else {
            &self.d_false
        };
        if self.hasTerm(t) && self.areEqual(t, b) {
            return false;
        }
        self.assertEqualityInternal(t, b, reason);
        self.propagate();
        true
    }

    /// The caller keeps `reason` alive until this assertion is backtracked.
    pub fn assertEquality(&self, eq: &TNode, polarity: bool, reason: &TNode) -> bool {
        Assert!(eq.getKind() == Kind::EQUAL);
        let (a, b) = (&eq[0], &eq[1]);
        if polarity {
            if self.hasTerm(a) && self.hasTerm(b) && self.areEqual(a, b) {
                return false;
            }
            self.assertEqualityInternal(a, b, reason);
        } else {
            if self.hasTerm(a) && self.hasTerm(b) && self.areDisequal(a, b, false) {
                return false;
            }
            if let Some(notify) = self.notify() {
                notify.eqNotifyDisequal(a, b, reason);
            }
            self.assertEqualityInternal(eq, &self.d_false, reason);
        }
        self.propagate();
        if !polarity && self.consistent() {
            self.notifyAssertedDisequality(eq);
        }
        true
    }

    fn notifyAssertedDisequality(&self, eq: &TNode) {
        let (a, b, eqId, aTriggers, bTriggers) = {
            let state = self.d_state.borrow();
            let a = state.getNodeId(&eq[0]);
            let b = state.getNodeId(&eq[1]);
            if state.isConstant(a) && state.isConstant(b) {
                return;
            }
            let Some(aTriggers) = state.d_nodeIndividualTrigger[state.find(a)].clone() else {
                return;
            };
            let Some(bTriggers) = state.d_nodeIndividualTrigger[state.find(b)].clone() else {
                return;
            };
            (a, b, state.getNodeId(eq), aTriggers, bTriggers)
        };
        let mut tags = TheoryIdSetUtil::setIntersection(aTriggers.d_tags, bTriggers.d_tags);
        loop {
            let tag = TheoryIdSetUtil::setPop(&mut tags);
            if tag == THEORY_LAST {
                break;
            }
            let aSharedId = aTriggers.getTrigger(tag).unwrap();
            let bSharedId = bTriggers.getTrigger(tag).unwrap();
            let added = self.storePropagatedDisequality(tag, aSharedId, bSharedId, || {
                [(aSharedId, a), (bSharedId, b), (eqId, Self::FALSE_ID)]
            });
            if added && !self.notifyTriggerTermEquality(tag, aSharedId, bSharedId, false) {
                break;
            }
        }
    }

    pub fn getRepresentative(&self, t: &TNode) -> TNode {
        let state = self.d_state.borrow();
        let representativeId = state.find(state.getNodeId(t));
        Assert!(!state.d_isInternal[representativeId]);
        TNode::from(&state.d_nodes[representativeId])
    }

    // Access for the iterator classes, which are friends of EqualityEngine in
    // cvc5. Each advance reads the current class lists.
    pub(super) fn getNextClass(&self, cursor: &mut EqualityNodeId) -> Option<Node> {
        let state = self.d_state.borrow();
        while *cursor < state.d_nodes.len() {
            let id = *cursor;
            *cursor += 1;
            if !state.d_isInternal[id] && state.find(id) == id {
                return Some(state.d_nodes[id].clone());
            }
        }
        None
    }

    pub(super) fn getClassId(&self, rep: &TNode) -> EqualityNodeId {
        let state = self.d_state.borrow();
        let id = state.getNodeId(rep);
        Assert!(state.find(id) == id && !state.d_isInternal[id]);
        id
    }

    pub(super) fn getNextClassMember(
        &self,
        start: EqualityNodeId,
        previous: Option<EqualityNodeId>,
    ) -> Option<(EqualityNodeId, Node)> {
        let state = self.d_state.borrow();
        let Some(previous) = previous else {
            return Some((start, state.d_nodes[start].clone()));
        };
        Assert!(state.find(previous) == start && !state.d_isInternal[previous]);
        let mut id = state.d_equalityNodes[previous].d_nextId;
        while state.d_isInternal[id] {
            id = state.d_equalityNodes[id].d_nextId;
        }
        Assert!(state.find(id) == start);
        (id != start).then(|| (id, state.d_nodes[id].clone()))
    }

    fn backtrack(&self) {
        let mut state = self.d_state.borrow_mut();
        let assertedEqualitiesCount = *self.d_assertedEqualitiesCount.get();
        if state.d_assertedEqualities.len() > assertedEqualitiesCount {
            state.d_propagationQueue.clear();
            while state.d_assertedEqualities.len() > assertedEqualitiesCount {
                if let Some((class1, class2)) = state.d_assertedEqualities.pop().unwrap() {
                    state.undoMerge(class1, class2);
                }
            }
            while state.d_equalityEdges.len() > 2 * assertedEqualitiesCount {
                let edge2 = state.d_equalityEdges.pop().unwrap();
                let edge1 = state.d_equalityEdges.pop().unwrap();
                state.d_equalityGraph[edge2.d_nodeId] = edge1.d_nextId;
                state.d_equalityGraph[edge1.d_nodeId] = edge2.d_nextId;
            }
        }
        let triggerTermSetUpdatesSize = *self.d_triggerTermSetUpdatesSize.get();
        while state.d_triggerTermSetUpdates.len() > triggerTermSetUpdatesSize {
            let update = state.d_triggerTermSetUpdates.pop().unwrap();
            state.d_nodeIndividualTrigger[update.d_classId] = update.d_oldValue;
        }
        let equalityTriggersCount = *self.d_equalityTriggersCount.get();
        while state.d_equalityTriggers.len() > equalityTriggersCount {
            let trigger = state.d_equalityTriggers.pop().unwrap();
            state.d_nodeTriggers[trigger.d_classId] = trigger.d_nextTrigger;
        }
        let applicationLookupsCount = *self.d_applicationLookupsCount.get();
        while state.d_applicationLookups.len() > applicationLookupsCount {
            let app = state.d_applicationLookups.pop().unwrap();
            state.d_applicationLookup.remove(&app);
        }
        let subtermEvaluatesSize = *self.d_subtermEvaluatesSize.get();
        while state.d_subtermEvaluates.len() > subtermEvaluatesSize {
            let id = state.d_subtermEvaluates.pop().unwrap();
            state.d_subtermsToEvaluate[id] += 1;
        }
        let nodesCount = *self.d_nodesCount.get();
        for id in (nodesCount..state.d_nodes.len()).rev() {
            let node = TNode::from(&state.d_nodes[id]);
            state.d_nodeIds.remove(&node);
            if let Some(app) = state.d_applications[id] {
                let EqualityEngineState {
                    d_equalityNodes,
                    d_useListNodes,
                    ..
                } = &mut *state;
                d_equalityNodes[app.d_original.d_b].removeTopFromUseList(d_useListNodes);
                d_equalityNodes[app.d_original.d_a].removeTopFromUseList(d_useListNodes);
            }
        }
        while state.d_nodes.len() > nodesCount {
            state.d_nodes.pop();
        }
        state.d_applications.truncate(nodesCount);
        state.d_isConstant.truncate(nodesCount);
        state.d_subtermsToEvaluate.truncate(nodesCount);
        state.d_isEquality.truncate(nodesCount);
        state.d_isInternal.truncate(nodesCount);
        state.d_equalityGraph.truncate(nodesCount);
        state.d_nodeTriggers.truncate(nodesCount);
        state.d_nodeIndividualTrigger.truncate(nodesCount);
        state.d_equalityNodes.truncate(nodesCount);
    }

    pub fn explainEquality(
        &self,
        t1: &TNode,
        t2: &TNode,
        polarity: bool,
        equalities: &mut Vec<TNode>,
    ) {
        let state = self.d_state.borrow();
        let t1Id = state.getNodeId(t1);
        let t2Id = state.getNodeId(t2);
        let mut cache = HashSet::default();
        if polarity {
            state.getExplanation(t1Id, t2Id, equalities, &mut cache);
            return;
        }
        let reason = self
            .d_propagatedDisequalities
            .find(&orderedPair(t1Id, t2Id))
            .expect("disequality to explain must have stored premises");
        for &(a, b) in reason.get().d_reasons.iter() {
            state.getExplanation(a, b, equalities, &mut cache);
        }
    }

    pub fn explainPredicate(&self, p: &TNode, polarity: bool, assertions: &mut Vec<TNode>) {
        let state = self.d_state.borrow();
        let id = if polarity {
            Self::TRUE_ID
        } else {
            Self::FALSE_ID
        };
        state.getExplanation(state.getNodeId(p), id, assertions, &mut HashSet::default());
    }

    /// Builds the intermediate EqProof for an equality or cached disequality.
    pub fn explainEquality_proof(
        &self,
        t1: &TNode,
        t2: &TNode,
        polarity: bool,
        equalities: &mut Vec<TNode>,
    ) -> Rc<EqProof> {
        let state = self.d_state.borrow();
        let t1Id = state.getNodeId(t1);
        let t2Id = state.getNodeId(t2);
        let mut cache = EqProofCache::default();
        if polarity {
            return state.getExplanation_proof(t1Id, t2Id, equalities, &mut cache);
        }
        let d_node = t1.eqNode(t2).notNode();
        let reason = self
            .d_propagatedDisequalities
            .find(&orderedPair(t1Id, t2Id))
            .expect("disequality to explain must have stored premises");
        let mut d_children = Vec::new();
        for &(a, b) in reason.get().d_reasons.iter() {
            if a == b {
                continue;
            }
            let eqpc = state.getExplanation_proof(a, b, equalities, &mut cache);
            if eqpc.d_id != MERGED_THROUGH_TRANS {
                d_children.push(eqpc);
                continue;
            }
            // Split null-conclusion congruences at the ends of the chain.
            let mut ordered = VecDeque::new();
            let mut split = false;
            for child in &eqpc.d_children {
                if child.d_id == MERGED_THROUGH_CONGRUENCE && child.d_node.isNull() {
                    ordered.push_front(Rc::clone(&child.d_children[0]));
                    ordered.push_back(Rc::clone(&child.d_children[1]));
                    split = true;
                } else {
                    ordered.push_back(Rc::clone(child));
                }
            }
            d_children.push(if split {
                Rc::new(EqProof {
                    d_id: eqpc.d_id,
                    d_node: eqpc.d_node.clone(),
                    d_children: ordered.into(),
                })
            } else {
                eqpc
            });
        }
        if d_children.is_empty() {
            Assert!(t1.isConst() && t2.isConst());
            return Rc::new(EqProof {
                d_id: MERGED_THROUGH_CONSTANTS,
                d_node,
                d_children,
            });
        }
        if let [only] = d_children.as_slice() {
            // An equality x = c2 can justify x != c1 together with c1 != c2.
            let cnode = &only.d_node;
            let (c1, nc) = if t1.isConst() { (t1, t2) } else { (t2, t1) };
            let c2 = if c1.isConst() && cnode.getKind() == Kind::EQUAL {
                (0..2).find_map(|i| (cnode[i].isConst() && cnode[1 - i] == *nc).then(|| &cnode[i]))
            } else {
                None
            };
            let Some(c2) = c2 else {
                return Rc::clone(only);
            };
            Assert!(c1.getType(None) == c2.getType(None));
            d_children.push(Rc::new(EqProof {
                d_id: MERGED_THROUGH_CONSTANTS,
                d_node: c1.eqNode(c2).eqNode(&self.d_false),
                d_children: Vec::new(),
            }));
        }
        Rc::new(EqProof {
            d_id: MERGED_THROUGH_TRANS,
            d_node,
            d_children,
        })
    }

    pub fn explainPredicate_proof(
        &self,
        p: &TNode,
        polarity: bool,
        assertions: &mut Vec<TNode>,
    ) -> Rc<EqProof> {
        let state = self.d_state.borrow();
        let constant = if polarity {
            Self::TRUE_ID
        } else {
            Self::FALSE_ID
        };
        state.getExplanation_proof(
            state.getNodeId(p),
            constant,
            assertions,
            &mut EqProofCache::default(),
        )
    }

    pub fn explainLit(&self, lit: &TNode, assumptions: &mut Vec<TNode>) {
        Assert!(lit.getKind() != Kind::AND);
        let polarity = lit.getKind() != Kind::NOT;
        let atom = if polarity { lit } else { &lit[0] };
        let mut tassumptions = Vec::new();
        if atom.getKind() == Kind::EQUAL {
            Assert!(self.hasTerm(&atom[0]) && self.hasTerm(&atom[1]));
            if !polarity {
                AlwaysAssert!(self.areDisequal(&atom[0], &atom[1], true));
            } else if atom[0] == atom[1] {
                return;
            }
            self.explainEquality(&atom[0], &atom[1], polarity, &mut tassumptions);
        } else {
            self.explainPredicate(atom, polarity, &mut tassumptions);
        }
        for a in tassumptions {
            if !assumptions.contains(&a) {
                Assert!(!a.isNull());
                assumptions.push(a);
            }
        }
    }

    pub fn mkExplainLit(&self, lit: &TNode) -> Node {
        let mut assumptions = Vec::new();
        self.explainLit(lit, &mut assumptions);
        self.d_env.nodeManager().mkAnd(&assumptions)
    }

    fn notifyTriggerPredicate(&self, predicate: &TNode, value: bool) -> bool {
        self.notify()
            .is_none_or(|notify| notify.eqNotifyTriggerPredicate(predicate, value))
    }

    fn notifyTriggerTermEquality(
        &self,
        tag: TheoryId,
        a: EqualityNodeId,
        b: EqualityNodeId,
        value: bool,
    ) -> bool {
        let Some(notify) = self.notify() else {
            return true;
        };
        let (a, b) = {
            let state = self.d_state.borrow();
            (state.d_nodes[a].clone(), state.d_nodes[b].clone())
        };
        if a > b {
            notify.eqNotifyTriggerTermEquality(tag, &b, &a, value)
        } else {
            notify.eqNotifyTriggerTermEquality(tag, &a, &b, value)
        }
    }

    fn addTriggerEquality(&self, eq: &TNode) {
        if !self.consistent() {
            return;
        }
        let (a, b) = (&eq[0], &eq[1]);
        self.addTermInternal(a, false);
        self.addTermInternal(b, false);
        if !self.consistent() {
            return;
        }
        let mut skipTrigger = false;
        if self.areEqual(a, b) {
            self.notifyTriggerPredicate(eq, true);
            skipTrigger = true;
        }
        if self.areDisequal(a, b, true) {
            self.notifyTriggerPredicate(eq, false);
            skipTrigger = true;
        }
        if skipTrigger {
            return;
        }
        self.addTermInternal(eq, false);
        self.addTriggerEqualityInternal(a, b, eq, true);
        self.addTriggerEqualityInternal(eq, &self.d_false, eq, false);
    }

    pub fn addTriggerPredicate(&self, predicate: &TNode) {
        Assert!(predicate.getKind() != Kind::NOT);
        if predicate.getKind() == Kind::EQUAL {
            self.addTriggerEquality(predicate);
            return;
        }
        Assert!(self.isFunctionKind(predicate.getKind()));
        if !self.consistent() {
            return;
        }
        self.addTermInternal(predicate, false);
        if !self.consistent() {
            return;
        }
        let mut skipTrigger = false;
        if self.areEqual(predicate, &self.d_true) {
            self.notifyTriggerPredicate(predicate, true);
            skipTrigger = true;
        }
        if self.areEqual(predicate, &self.d_false) {
            self.notifyTriggerPredicate(predicate, false);
            skipTrigger = true;
        }
        if skipTrigger {
            return;
        }
        self.addTriggerEqualityInternal(predicate, &self.d_true, predicate, true);
        self.addTriggerEqualityInternal(predicate, &self.d_false, predicate, false);
    }

    fn addTriggerEqualityInternal(&self, t1: &TNode, t2: &TNode, trigger: &TNode, polarity: bool) {
        if !self.consistent() {
            return;
        }
        let mut state = self.d_state.borrow_mut();
        let classes = [t1, t2].map(|t| state.find(state.getNodeId(t)));
        let next = classes.map(|classId| state.d_nodeTriggers[classId]);
        for (classId, next) in classes.into_iter().zip(next) {
            let id = state.d_equalityTriggers.len();
            state.d_equalityTriggers.push(Trigger {
                d_classId: classId,
                d_nextTrigger: next,
                d_info: TriggerInfo {
                    d_trigger: Node::from(trigger),
                    d_polarity: polarity,
                },
            });
            state.d_nodeTriggers[classId] = Some(id);
        }
        self.d_equalityTriggersCount
            .set(&state.d_equalityTriggers.len());
    }

    fn propagateTriggers(&self, triggers: Vec<TriggerId>) {
        for id in triggers {
            if !self.consistent() {
                return;
            }
            let info = self.d_state.borrow().d_equalityTriggers[id].d_info.clone();
            let trigger = &info.d_trigger;
            if trigger.getKind() == Kind::EQUAL && !info.d_polarity {
                let (eqId, lhsId, rhsId) = {
                    let state = self.d_state.borrow();
                    (
                        state.getNodeId(trigger),
                        state.getNodeId(&trigger[0]),
                        state.getNodeId(&trigger[1]),
                    )
                };
                if !self.storePropagatedDisequality(THEORY_LAST, lhsId, rhsId, || {
                    [(eqId, Self::FALSE_ID)]
                }) {
                    continue;
                }
            }
            if !self.notifyTriggerPredicate(trigger, info.d_polarity) {
                self.d_done.set(&true);
            }
        }
    }

    /// Both orientations share premises and notification tags. The first
    /// derivation fixes premise order, as in cvc5's disequality reason table.
    fn storePropagatedDisequality<const N: usize>(
        &self,
        tag: TheoryId,
        lhsId: EqualityNodeId,
        rhsId: EqualityNodeId,
        reasons: impl FnOnce() -> [EqualityPair; N],
    ) -> bool {
        let pair = orderedPair(lhsId, rhsId);
        let mut entry = self
            .d_propagatedDisequalities
            .find(&pair)
            .map(|entry| entry.get().clone())
            .unwrap_or_else(|| PropagatedDisequality {
                d_tags: 0,
                d_reasons: Rc::from(reasons()),
            });
        if TheoryIdSetUtil::setContains(tag, entry.d_tags) {
            return false;
        }
        entry.d_tags = TheoryIdSetUtil::setInsert(tag, entry.d_tags);
        self.d_propagatedDisequalities.insert(&pair, &entry);
        true
    }

    fn evaluateTerm(&self, node: &TNode) -> Node {
        let mut builder = NodeBuilder::new(&self.d_env.nodeManager(), Some(node.getKind()));
        if node.getMetaKind() == MetaKind::PARAMETERIZED {
            builder.append(node.getOperator());
        }
        for child in node {
            let rep = self.getRepresentative(child);
            Assert!(rep.isConst());
            builder.append(rep);
        }
        self.d_env.rewrite(&builder.constructNode())
    }

    fn processEvaluationQueue(&self) {
        loop {
            let Some(id) = self.d_state.borrow_mut().d_evaluationQueue.pop_front() else {
                break;
            };
            let node = self.d_state.borrow().d_nodes[id].clone();
            let evaluated = self.evaluateTerm(&node);
            Assert!(evaluated.isConst());
            self.addTermInternal(&evaluated, false);
            let mut state = self.d_state.borrow_mut();
            let nodeEvaluatedId = state.getNodeId(&evaluated);
            state.d_propagationQueue.push_back(MergeCandidate::new(
                id,
                nodeEvaluatedId,
                MERGED_THROUGH_CONSTANTS,
                TNode::null(),
            ));
        }
    }

    fn propagate(&self) {
        if self.d_inPropagate.get() {
            return;
        }
        let _inPropagate = ScopedBool {
            d_watch: &self.d_inPropagate,
            d_oldValue: self.d_inPropagate.replace(true),
        };
        loop {
            if !self.consistent() {
                let mut state = self.d_state.borrow_mut();
                state.d_propagationQueue.clear();
                state.d_evaluationQueue.clear();
                return;
            }
            if !self.d_state.borrow().d_evaluationQueue.is_empty() {
                self.processEvaluationQueue();
                continue;
            }
            let Some(current) = self.d_state.borrow_mut().d_propagationQueue.pop_front() else {
                return;
            };
            let (t1, t2, conflict, notifyMerge, triggers, termMerge, forward) = {
                let mut state = self.d_state.borrow_mut();
                let a = state.find(current.d_t1Id);
                let b = state.find(current.d_t2Id);
                if a == b {
                    continue;
                }
                state.addGraphEdge(current);
                let conflict = state.d_isConstant[a] && state.d_isConstant[b];
                let (class1, class2) = if conflict {
                    self.d_done.set(&true);
                    state.d_assertedEqualities.push(None);
                    (a, b)
                } else {
                    let (class1, class2) = state.mergeOrder(a, b);
                    state.d_assertedEqualities.push(Some((class1, class2)));
                    (class1, class2)
                };
                self.d_assertedEqualitiesCount
                    .set(&state.d_assertedEqualities.len());
                let n1 = state.d_nodes[class1].clone();
                let n2 = state.d_nodes[class2].clone();
                let notifyMerge = !conflict
                    && class1 == state.find(state.getNodeId(&n1))
                    && class2 == state.find(state.getNodeId(&n2));
                let forward = (!conflict && !state.d_isInternal[a] && !state.d_isInternal[b])
                    .then_some((a, b));
                let (triggers, termMerge) = if conflict {
                    (Vec::new(), None)
                } else {
                    let termMerge = state.prepareTriggerTermMerge(class1, class2);
                    self.d_stats.d_mergesCount.inc();
                    let triggers = state.merge(class1, class2);
                    self.d_applicationLookupsCount
                        .set(&state.d_applicationLookups.len());
                    self.d_subtermEvaluatesSize
                        .set(&state.d_subtermEvaluates.len());
                    (triggers, termMerge)
                };
                (n1, n2, conflict, notifyMerge, triggers, termMerge, forward)
            };
            // The callback may query the committed graph and enqueue more work.
            if let Some(notify) = self.notify() {
                if conflict {
                    notify.eqNotifyConstantTermMerge(&t1, &t2);
                } else if notifyMerge {
                    notify.eqNotifyMerge(&t1, &t2);
                }
            }
            if let Some(termMerge) = termMerge {
                self.mergeTriggerTerms(termMerge);
            }
            if let Some((a, b)) = forward
                && let Some(master) = self.masterEqualityEngine()
            {
                let (a, b) = {
                    let state = self.d_state.borrow();
                    (state.d_nodes[a].clone(), state.d_nodes[b].clone())
                };
                master.assertEqualityInternal(&a, &b, &TNode::null());
                master.propagate();
            }
            self.propagateTriggers(triggers);
        }
    }

    pub fn areEqual(&self, t1: &TNode, t2: &TNode) -> bool {
        let state = self.d_state.borrow();
        state.find(state.getNodeId(t1)) == state.find(state.getNodeId(t2))
    }

    pub fn areDisequal(&self, t1: &TNode, t2: &TNode, ensureProof: bool) -> bool {
        let state = self.d_state.borrow();
        let t1Id = state.getNodeId(t1);
        let t2Id = state.getNodeId(t2);
        if self
            .d_propagatedDisequalities
            .find(&orderedPair(t1Id, t2Id))
            .is_some()
        {
            return true;
        }
        let a = state.find(t1Id);
        let b = state.find(t2Id);
        if a != b && state.d_isConstant[a] && state.d_isConstant[b] {
            if ensureProof {
                self.storePropagatedDisequality(THEORY_LAST, t1Id, t2Id, || [(t1Id, a), (t2Id, b)]);
            }
            return true;
        }
        let equality = state
            .falseEquality(a, b)
            .map(|id| (id, t1Id, t2Id))
            .or_else(|| state.falseEquality(b, a).map(|id| (id, t2Id, t1Id)));
        let Some((eqId, lhs, rhs)) = equality else {
            return false;
        };
        if ensureProof {
            let app = state.d_applications[eqId].unwrap().d_original;
            self.storePropagatedDisequality(THEORY_LAST, t1Id, t2Id, || {
                [(lhs, app.d_a), (eqId, Self::FALSE_ID), (rhs, app.d_b)]
            });
        }
        true
    }

    pub fn consistent(&self) -> bool {
        !*self.d_done.get()
    }

    pub fn identify(&self) -> &str {
        &self.d_name
    }

    pub fn addTriggerTerm(&self, t: &TNode, tag: TheoryId) {
        Assert!(tag < THEORY_LAST);
        if !self.consistent() {
            return;
        }
        self.addTermInternal(t, false);
        if !self.d_anyTermsAreTriggers || !self.consistent() {
            return;
        }
        let (id, classId, existing) = {
            let state = self.d_state.borrow();
            let id = state.getNodeId(t);
            let classId = state.find(id);
            (id, classId, state.d_nodeIndividualTrigger[classId].clone())
        };
        if let Some(trigger) = existing.as_ref().and_then(|set| set.getTrigger(tag)) {
            if id != trigger && !self.notifyTriggerTermEquality(tag, id, trigger, true) {
                self.d_done.set(&true);
            }
            return;
        }
        let tags = TheoryIdSetUtil::setInsert(tag, 0);
        let disequalities = {
            let state = self.d_state.borrow();
            state.getDisequalities(!state.d_isConstant[classId], classId, tags)
        };
        let mut newSet = existing.as_deref().cloned().unwrap_or_default();
        newSet.insert(tag, id);
        let set = Rc::new(newSet);
        self.setTriggerTermSet(classId, Rc::clone(&set));
        self.propagateTriggerTermDisequalities(tags, &set, &disequalities);
    }

    pub fn isTriggerTerm(&self, t: &TNode, tag: TheoryId) -> bool {
        let state = self.d_state.borrow();
        state.d_nodeIds.get(t).is_some_and(|&id| {
            state.d_nodeIndividualTrigger[state.find(id)]
                .as_ref()
                .is_some_and(|set| set.getTrigger(tag).is_some())
        })
    }

    pub fn getTriggerTermRepresentative(&self, t: &TNode, tag: TheoryId) -> TNode {
        let state = self.d_state.borrow();
        let classId = state.find(state.getNodeId(t));
        let id = state.d_nodeIndividualTrigger[classId]
            .as_ref()
            .and_then(|set| set.getTrigger(tag))
            .expect("term has no trigger for this theory");
        TNode::from(&state.d_nodes[id])
    }

    fn setTriggerTermSet(&self, classId: EqualityNodeId, set: Rc<TriggerTermSet>) {
        let mut state = self.d_state.borrow_mut();
        let oldValue = state.d_nodeIndividualTrigger[classId].replace(set);
        state.d_triggerTermSetUpdates.push(TriggerSetUpdate {
            d_classId: classId,
            d_oldValue: oldValue,
        });
        self.d_triggerTermSetUpdatesSize
            .set(&state.d_triggerTermSetUpdates.len());
    }

    fn mergeTriggerTerms(&self, merge: TriggerTermMerge) {
        let TriggerTermMerge {
            d_classId,
            d_class1,
            d_class2,
            d_class1Disequalities,
            d_class2Disequalities,
        } = merge;
        let tags1 = d_class1.as_ref().map_or(0, |set| set.d_tags);
        let tags2 = d_class2.as_ref().map_or(0, |set| set.d_tags);
        let class1OnlyTags = TheoryIdSetUtil::setDifference(tags1, tags2);
        let class2OnlyTags = TheoryIdSetUtil::setDifference(tags2, tags1);
        if let Some(first) = &d_class1
            && !self.propagateTriggerTermDisequalities(
                class1OnlyTags,
                first,
                &d_class2Disequalities,
            )
        {
            return;
        }
        if let Some(second) = &d_class2
            && !self.propagateTriggerTermDisequalities(
                class2OnlyTags,
                second,
                &d_class1Disequalities,
            )
        {
            return;
        }
        let Some(second) = d_class2 else {
            return;
        };
        let Some(first) = d_class1 else {
            self.setTriggerTermSet(d_classId, second);
            return;
        };
        let newTags = TheoryIdSetUtil::setUnion(tags1, tags2);
        let mut newTriggers = Vec::new();
        let mut tags = newTags;
        loop {
            let tag = TheoryIdSetUtil::setPop(&mut tags);
            if tag == THEORY_LAST {
                break;
            }
            let a = first.getTrigger(tag);
            let b = second.getTrigger(tag);
            newTriggers.push(a.or(b).unwrap());
            if let (Some(a), Some(b)) = (a, b)
                && !self.notifyTriggerTermEquality(tag, a, b, true)
            {
                self.d_done.set(&true);
                return;
            }
        }
        if tags1 != tags2 {
            self.setTriggerTermSet(
                d_classId,
                Rc::new(TriggerTermSet {
                    d_tags: newTags,
                    d_triggers: newTriggers,
                }),
            );
        }
    }

    fn propagateTriggerTermDisequalities(
        &self,
        tags: TheoryIdSet,
        triggerSet: &TriggerTermSet,
        disequalities: &[TaggedEquality],
    ) -> bool {
        for info in disequalities {
            if !self.consistent() {
                return false;
            }
            let (myCompare, toCompare) = {
                let state = self.d_state.borrow();
                let app = state.d_applications[info.d_equalityId].unwrap().d_original;
                if state.find(app.d_a) == state.find(app.d_b) {
                    return self.consistent();
                }
                if info.d_lhs {
                    (app.d_b, app.d_a)
                } else {
                    (app.d_a, app.d_b)
                }
            };
            let mut common = TheoryIdSetUtil::setIntersection(tags, info.d_triggerSet.d_tags);
            loop {
                let tag = TheoryIdSetUtil::setPop(&mut common);
                if tag == THEORY_LAST {
                    break;
                }
                let myRep = triggerSet.getTrigger(tag).unwrap();
                let tagRep = info.d_triggerSet.getTrigger(tag).unwrap();
                let added = self.storePropagatedDisequality(tag, myRep, tagRep, || {
                    [
                        (myCompare, myRep),
                        (toCompare, tagRep),
                        (info.d_equalityId, Self::FALSE_ID),
                    ]
                });
                if added && !self.notifyTriggerTermEquality(tag, myRep, tagRep, false) {
                    self.d_done.set(&true);
                }
                if !self.consistent() {
                    return false;
                }
            }
        }
        self.consistent()
    }
}

impl ContextNotifyObj for EqualityEngine {
    fn contextNotifyPop(&self) {
        self.backtrack();
    }
}

fn orderedPair(a: EqualityNodeId, b: EqualityNodeId) -> EqualityPair {
    (a.min(b), a.max(b))
}

impl EqualityEngineState {
    fn prepareTriggerTermMerge(
        &self,
        class1: EqualityNodeId,
        class2: EqualityNodeId,
    ) -> Option<TriggerTermMerge> {
        let d_class1 = self.d_nodeIndividualTrigger[class1].clone();
        let d_class2 = self.d_nodeIndividualTrigger[class2].clone();
        if d_class1.is_none() && d_class2.is_none() {
            return None;
        }
        let tags1 = d_class1.as_ref().map_or(0, |set| set.d_tags);
        let tags2 = d_class2.as_ref().map_or(0, |set| set.d_tags);
        let d_class2Disequalities = self.getDisequalities(
            !self.d_isConstant[class1],
            class2,
            TheoryIdSetUtil::setDifference(tags1, tags2),
        );
        let d_class1Disequalities = self.getDisequalities(
            !self.d_isConstant[class2],
            class1,
            TheoryIdSetUtil::setDifference(tags2, tags1),
        );
        Some(TriggerTermMerge {
            d_classId: class1,
            d_class1,
            d_class2,
            d_class1Disequalities,
            d_class2Disequalities,
        })
    }

    fn getDisequalities(
        &self,
        allowConstants: bool,
        classId: EqualityNodeId,
        inputTags: TheoryIdSet,
    ) -> Vec<TaggedEquality> {
        let mut out = Vec::new();
        if inputTags == 0 {
            return out;
        }
        let mut alreadyVisited = HashSet::default();
        let mut currentId = classId;
        loop {
            let node = self.d_equalityNodes[currentId];
            let mut nextUse = node.d_useList;
            while let Some(useId) = nextUse {
                let useNode = self.d_useListNodes[useId];
                nextUse = useNode.d_nextUseListNodeId;
                let funId = useNode.d_applicationId;
                let fun = self.d_applications[funId].unwrap().d_original;
                if !fun.isEquality() || self.find(funId) != self.find(EqualityEngine::FALSE_ID) {
                    continue;
                }
                let lhs = fun.d_b == currentId;
                let toCompare = if lhs { fun.d_a } else { fun.d_b };
                let toCompareRep = self.find(toCompare);
                if toCompareRep == classId {
                    return Vec::new();
                }
                if alreadyVisited.insert(toCompareRep)
                    && (allowConstants || !self.d_isConstant[toCompareRep])
                    && let Some(set) = &self.d_nodeIndividualTrigger[toCompareRep]
                    && TheoryIdSetUtil::setIntersection(inputTags, set.d_tags) != 0
                {
                    out.push(TaggedEquality {
                        d_equalityId: funId,
                        d_triggerSet: Rc::clone(set),
                        d_lhs: lhs,
                    });
                }
            }
            currentId = node.d_nextId;
            if currentId == classId {
                return out;
            }
        }
    }

    fn getNodeId(&self, t: &TNode) -> EqualityNodeId {
        self.d_nodeIds[t]
    }

    fn find(&self, id: EqualityNodeId) -> EqualityNodeId {
        self.d_equalityNodes[id].d_findId
    }

    fn isConstant(&self, id: EqualityNodeId) -> bool {
        self.d_isConstant[self.find(id)]
    }

    fn normalize(&self, app: FunctionApplication) -> FunctionApplication {
        FunctionApplication::new(app.d_type, self.find(app.d_a), self.find(app.d_b))
    }

    fn subtermEvaluates(&mut self, id: EqualityNodeId) {
        Assert!(!self.d_isInternal[id]);
        self.d_subtermsToEvaluate[id] -= 1;
        if self.d_subtermsToEvaluate[id] == 0 {
            self.d_evaluationQueue.push_back(id);
        }
        self.d_subtermEvaluates.push(id);
    }

    fn updateApplicationLookup(
        &mut self,
        funNormalized: FunctionApplication,
        funId: EqualityNodeId,
    ) {
        if let Some(&other) = self.d_applicationLookup.get(&funNormalized) {
            if self.find(funId) != self.find(other) {
                self.d_propagationQueue.push_back(MergeCandidate::new(
                    funId,
                    other,
                    MERGED_THROUGH_CONGRUENCE,
                    TNode::null(),
                ));
            }
            return;
        }
        self.d_applicationLookup.insert(funNormalized, funId);
        self.d_applicationLookups.push(funNormalized);
        if funNormalized.isEquality() {
            let FunctionApplication { d_a: a, d_b: b, .. } = funNormalized;
            if a == b {
                self.d_propagationQueue.push_back(MergeCandidate::new(
                    funId,
                    EqualityEngine::TRUE_ID,
                    MERGED_THROUGH_REFLEXIVITY,
                    TNode::null(),
                ));
            } else if self.d_isConstant[a] && self.d_isConstant[b] {
                self.d_propagationQueue.push_back(MergeCandidate::new(
                    funId,
                    EqualityEngine::FALSE_ID,
                    MERGED_THROUGH_CONSTANTS,
                    TNode::null(),
                ));
            }
        }
    }

    fn falseEquality(&self, a: EqualityNodeId, b: EqualityNodeId) -> Option<EqualityNodeId> {
        let app = FunctionApplication::new(APP_EQUALITY, a, b);
        let id = *self.d_applicationLookup.get(&app)?;
        (self.find(id) == self.find(EqualityEngine::FALSE_ID)).then_some(id)
    }

    fn mergeOrder(&self, a: EqualityNodeId, b: EqualityNodeId) -> EqualityPair {
        let preference = |id: EqualityNodeId| {
            (
                !self.d_isInternal[id],
                self.d_isConstant[id],
                self.d_equalityNodes[id].d_size,
            )
        };
        if preference(b) > preference(a) {
            (b, a)
        } else {
            (a, b)
        }
    }

    fn setClassFind(
        &mut self,
        classId: EqualityNodeId,
        repId: EqualityNodeId,
        mut triggersFired: Option<&mut Vec<TriggerId>>,
    ) {
        let mut current = classId;
        loop {
            let node = &mut self.d_equalityNodes[current];
            node.d_findId = repId;
            let mut next = self.d_nodeTriggers[current];
            while let Some(id) = next {
                let otherClassId = self.d_equalityTriggers[id ^ 1].d_classId;
                let trigger = &mut self.d_equalityTriggers[id];
                if let Some(fired) = triggersFired.as_deref_mut() {
                    if otherClassId != trigger.d_classId {
                        trigger.d_classId = repId;
                        if otherClassId == repId {
                            fired.push(id);
                        }
                    }
                } else {
                    trigger.d_classId = repId;
                }
                next = trigger.d_nextTrigger;
            }
            current = node.d_nextId;
            if current == classId {
                break;
            }
        }
    }

    fn merge(&mut self, class1: EqualityNodeId, class2: EqualityNodeId) -> Vec<TriggerId> {
        let mut fired = Vec::new();
        self.setClassFind(class2, class1, Some(&mut fired));
        if !self.d_isEquality[class2] {
            let mut current = class2;
            loop {
                let node = self.d_equalityNodes[current];
                let mut nextUse = node.d_useList;
                while let Some(useId) = nextUse {
                    let useNode = self.d_useListNodes[useId];
                    let funId = useNode.d_applicationId;
                    let fun = self.d_applications[funId].unwrap().d_normalized;
                    if fun.isInterpreted()
                        && self.d_isConstant[class1]
                        && !self.d_isInternal[current]
                    {
                        self.subtermEvaluates(self.getNodeId(&self.d_nodes[funId]));
                    }
                    self.updateApplicationLookup(self.normalize(fun), funId);
                    nextUse = useNode.d_nextUseListNodeId;
                }
                current = node.d_nextId;
                if current == class2 {
                    break;
                }
            }
        }
        let [first, second] = self
            .d_equalityNodes
            .get_disjoint_mut([class1, class2])
            .unwrap();
        first.merge::<true>(second);
        fired
    }

    fn undoMerge(&mut self, class1: EqualityNodeId, class2: EqualityNodeId) {
        let [first, second] = self
            .d_equalityNodes
            .get_disjoint_mut([class1, class2])
            .unwrap();
        first.merge::<false>(second);
        self.setClassFind(class2, class2, None);
    }

    fn addGraphEdge(&mut self, candidate: MergeCandidate) {
        let MergeCandidate {
            d_t1Id: t1,
            d_t2Id: t2,
            d_type,
            d_reason,
        } = candidate;
        let id = self.d_equalityEdges.len();
        self.d_equalityEdges.push(EqualityEdge {
            d_nodeId: t2,
            d_nextId: self.d_equalityGraph[t1],
            d_mergeType: d_type,
            d_reason: d_reason.clone(),
        });
        self.d_equalityEdges.push(EqualityEdge {
            d_nodeId: t1,
            d_nextId: self.d_equalityGraph[t2],
            d_mergeType: d_type,
            d_reason,
        });
        self.d_equalityGraph[t1] = Some(id);
        self.d_equalityGraph[t2] = Some(id + 1);
    }

    fn getExplanation(
        &self,
        t1Id: EqualityNodeId,
        t2Id: EqualityNodeId,
        equalities: &mut Vec<TNode>,
        cache: &mut HashSet<EqualityPair>,
    ) {
        let key = orderedPair(t1Id, t2Id);
        if !cache.insert(key) || t1Id == t2Id {
            return;
        }
        for (current, edge) in self.getExplanationPath(t1Id, t2Id) {
            self.explainEdge(current, &self.d_equalityEdges[edge], equalities, cache);
        }
    }

    fn getExplanationPath(&self, t1Id: EqualityNodeId, t2Id: EqualityNodeId) -> ExplanationPath {
        let mut bfsQueue = vec![BfsData {
            d_nodeId: t1Id,
            d_edgeId: None,
            d_previousIndex: 0,
        }];
        let mut currentIndex = 0;
        while currentIndex < bfsQueue.len() {
            let BfsData {
                d_nodeId, d_edgeId, ..
            } = bfsQueue[currentIndex];
            let mut currentEdge = self.d_equalityGraph[d_nodeId];
            while let Some(edgeId) = currentEdge {
                let edge = &self.d_equalityEdges[edgeId];
                if d_edgeId != Some(edgeId ^ 1) {
                    if edge.d_nodeId == t2Id {
                        return ExplanationPath {
                            d_queue: bfsQueue,
                            d_currentIndex: currentIndex,
                            d_currentEdge: currentEdge,
                        };
                    }
                    bfsQueue.push(BfsData {
                        d_nodeId: edge.d_nodeId,
                        d_edgeId: Some(edgeId),
                        d_previousIndex: currentIndex,
                    });
                }
                currentEdge = edge.d_nextId;
            }
            currentIndex += 1;
        }
        Unreachable!("equality graph must contain a path between explained terms");
    }

    fn explainEdge(
        &self,
        current: EqualityNodeId,
        edge: &EqualityEdge,
        equalities: &mut Vec<TNode>,
        cache: &mut HashSet<EqualityPair>,
    ) {
        let target = edge.d_nodeId;
        match edge.d_mergeType {
            MERGED_THROUGH_CONGRUENCE => {
                let f1 = self.d_applications[current].unwrap().d_original;
                let f2 = self.d_applications[target].unwrap().d_original;
                self.getExplanation(f1.d_a, f2.d_a, equalities, cache);
                self.getExplanation(f1.d_b, f2.d_b, equalities, cache);
            }
            MERGED_THROUGH_REFLEXIVITY => {
                let id = if current == EqualityEngine::TRUE_ID {
                    target
                } else {
                    current
                };
                let eq = self.d_applications[id].unwrap().d_original;
                self.getExplanation(eq.d_a, eq.d_b, equalities, cache);
            }
            MERGED_THROUGH_CONSTANTS => {
                let interpreted = if self.d_nodes[current].isConst() {
                    &self.d_nodes[target]
                } else {
                    &self.d_nodes[current]
                };
                for child in interpreted {
                    let id = self.getNodeId(child);
                    self.getExplanation(id, self.find(id), equalities, cache);
                }
            }
            MERGED_THROUGH_EQUALITY => equalities.push(edge.d_reason.clone()),
            MERGED_THROUGH_TRANS => {
                Unreachable!("transitivity is an explanation, not a merge edge")
            }
        }
    }

    /// Build the term corresponding to a full or partially curried endpoint.
    fn buildEqConclusion(&self, id1: EqualityNodeId, id2: EqualityNodeId) -> Node {
        let k1 = self.d_nodes[id1].getKind();
        let k2 = self.d_nodes[id2].getKind();
        if (self.d_isInternal[id1] || self.d_isInternal[id2])
            && (k1 != k2
                || matches!(
                    k1,
                    Kind::APPLY_UF
                        | Kind::APPLY_CONSTRUCTOR
                        | Kind::APPLY_SELECTOR
                        | Kind::APPLY_TESTER
                )
                || !NodeManager::isNAryKind(k1))
        {
            return Node::null();
        }
        let endpoints = [id1, id2].map(|id| {
            let node = &self.d_nodes[id];
            if !self.d_isInternal[id] {
                return node.clone();
            }
            let fullAppId = self.getNodeId(node);
            Assert!(fullAppId > id);
            let separation = self.d_nodes[id + 1..=fullAppId]
                .iter()
                .filter(|n| *n == node)
                .count();
            let numChildren = node.getNumChildren() - separation;
            if numChildren < getMinArityForKind(k1) as usize {
                return Node::null();
            }
            let children: Vec<_> = node.begin().take(numChildren).collect();
            node.getNodeManager().mkNode(k1, children)
        });
        if endpoints.iter().any(|n| n.isNull()) {
            Node::null()
        } else {
            endpoints[0].eqNode(&endpoints[1])
        }
    }

    fn getExplanation_proof(
        &self,
        t1Id: EqualityNodeId,
        t2Id: EqualityNodeId,
        equalities: &mut Vec<TNode>,
        cache: &mut EqProofCache,
    ) -> Rc<EqProof> {
        let key = (t1Id, t2Id);
        if let Some(entry) = cache.get(&key) {
            return Rc::clone(entry.as_ref().expect("recursive equality explanation"));
        }
        cache.insert(key, None);
        let proof = if t1Id == t2Id {
            let node = &self.d_nodes[t1Id];
            let d_node = if self.d_isInternal[t1Id]
                && node.getNumChildren() == 0
                && !self.d_isConstant[t1Id]
            {
                Node::null()
            } else {
                Assert!(node.getKind() != Kind::BUILTIN);
                node.eqNode(node)
            };
            Rc::new(EqProof {
                d_id: MERGED_THROUGH_REFLEXIVITY,
                d_node,
                d_children: Vec::new(),
            })
        } else {
            let mut d_children: Vec<_> = self
                .getExplanationPath(t1Id, t2Id)
                .map(|(current, id)| {
                    self.explainEdge_proof(current, &self.d_equalityEdges[id], equalities, cache)
                })
                .collect();
            if d_children.len() == 1 {
                d_children.pop().unwrap()
            } else {
                Rc::new(EqProof {
                    d_id: MERGED_THROUGH_TRANS,
                    d_node: self.buildEqConclusion(t1Id, t2Id),
                    d_children,
                })
            }
        };
        cache.insert(key, Some(Rc::clone(&proof)));
        proof
    }

    fn explainEdge_proof(
        &self,
        current: EqualityNodeId,
        edge: &EqualityEdge,
        equalities: &mut Vec<TNode>,
        cache: &mut EqProofCache,
    ) -> Rc<EqProof> {
        let target = edge.d_nodeId;
        let a = &self.d_nodes[current];
        let b = &self.d_nodes[target];
        let (d_node, d_children) = match edge.d_mergeType {
            MERGED_THROUGH_CONGRUENCE => {
                let f1 = self.d_applications[current].unwrap().d_original;
                let f2 = self.d_applications[target].unwrap().d_original;
                let left = self.getExplanation_proof(f1.d_a, f2.d_a, equalities, cache);
                let right = self.getExplanation_proof(f1.d_b, f2.d_b, equalities, cache);
                let node = if self.d_congruenceKinds.test(a.getKind()) {
                    self.buildEqConclusion(current, target)
                } else {
                    Assert!(a.getKind() == Kind::EQUAL);
                    Node::null()
                };
                (node, vec![left, right])
            }
            MERGED_THROUGH_REFLEXIVITY => {
                let id = if current == EqualityEngine::TRUE_ID {
                    target
                } else {
                    current
                };
                let eq = self.d_applications[id].unwrap().d_original;
                // The source flattens this reflexivity step into its child.
                return self.getExplanation_proof(eq.d_a, eq.d_b, equalities, cache);
            }
            MERGED_THROUGH_CONSTANTS => {
                let (interpreted, constant) = if a.isConst() { (b, a) } else { (a, b) };
                let node = interpreted.eqNode(constant);
                let children = interpreted
                    .begin()
                    .map(|child| {
                        let id = self.getNodeId(child);
                        self.getExplanation_proof(id, self.find(id), equalities, cache)
                    })
                    .collect();
                (node, children)
            }
            MERGED_THROUGH_EQUALITY => {
                equalities.push(edge.d_reason.clone());
                (b.eqNode(a), Vec::new())
            }
            MERGED_THROUGH_TRANS => {
                Unreachable!("transitivity is an explanation, not a merge edge")
            }
        };
        Rc::new(EqProof {
            d_id: edge.d_mergeType,
            d_node,
            d_children,
        })
    }
}
