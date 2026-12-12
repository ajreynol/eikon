//! Port of src/theory/uf/equality_engine.{h,cpp}.
//!
//! Term registration, congruence closure, interpreted applications and the
//! explanation graph. The engine restores its tables after the context has
//! restored their counters. Trigger sets, master forwarding and EqProof
//! construction wait for their callers.

use std::cell::{Cell, RefCell};
use std::collections::VecDeque;
use std::rc::{Rc, Weak};

use super::equality_engine_notify::EqualityEngineNotify;
use super::equality_engine_types::*;
use FunctionApplicationType::*;
use MergeReasonType::*;

use crate::context::cdhashmap::CDHashMap;
use crate::context::cdo::CDO;
use crate::context::context::{Context, ContextNotifyObj};
use crate::expr::metakind::MetaKind;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::util::hash::{HashMap, HashSet};
use crate::util::statistics_stats::IntStat;
use crate::{AlwaysAssert, Assert, Kind, KindMap, Node, NodeBuilder, TNode, Unreachable};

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
    d_state: RefCell<EqualityEngineState>,
    d_done: CDO<bool>,
    d_notify: Option<Weak<dyn EqualityEngineNotify>>,
    d_applicationLookupsCount: CDO<usize>,
    d_nodesCount: CDO<usize>,
    d_assertedEqualitiesCount: CDO<usize>,
    d_subtermEvaluatesSize: CDO<usize>,
    d_disequalityReasonsMap: CDHashMap<EqualityPair, Vec<EqualityPair>>,
    d_stats: Statistics,
    d_inPropagate: Cell<bool>,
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
            d_state: RefCell::default(),
            d_done: CDO::new(context, Some(&false)),
            d_notify: None,
            d_applicationLookupsCount: CDO::new(context, Some(&0)),
            d_nodesCount: CDO::new(context, Some(&0)),
            d_assertedEqualitiesCount: CDO::new(context, Some(&0)),
            d_subtermEvaluatesSize: CDO::new(context, Some(&0)),
            d_disequalityReasonsMap: CDHashMap::new(context),
            d_stats,
            d_inPropagate: Cell::new(false),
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
            let ty = if interpreted {
                APP_INTERPRETED
            } else {
                APP_UNINTERPRETED
            };
            for child in t {
                self.addTermInternal(child, false);
                if !self.consistent() {
                    return;
                }
                let childId = self.d_state.borrow().getNodeId(child);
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

        if tk != Kind::EQUAL
            && let Some(notify) = self.notify()
        {
            notify.eqNotifyNewClass(t);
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
        true
    }

    pub fn getRepresentative(&self, t: &TNode) -> TNode {
        let state = self.d_state.borrow();
        let representativeId = state.find(state.getNodeId(t));
        Assert!(!state.d_isInternal[representativeId]);
        TNode::from(&state.d_nodes[representativeId])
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
            .d_disequalityReasonsMap
            .find(&orderedPair(t1Id, t2Id))
            .expect("disequality to explain must have stored premises");
        for &(a, b) in reason.get().iter() {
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
            let (t1, t2, conflict, notifyMerge) = {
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
                if !conflict {
                    self.d_stats.d_mergesCount.inc();
                    state.merge(class1, class2);
                    self.d_applicationLookupsCount
                        .set(&state.d_applicationLookups.len());
                    self.d_subtermEvaluatesSize
                        .set(&state.d_subtermEvaluates.len());
                }
                (n1, n2, conflict, notifyMerge)
            };
            // The callback may query the committed graph and enqueue more work.
            if let Some(notify) = self.notify() {
                if conflict {
                    notify.eqNotifyConstantTermMerge(&t1, &t2);
                } else if notifyMerge {
                    notify.eqNotifyMerge(&t1, &t2);
                }
            }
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
        let pair = orderedPair(t1Id, t2Id);
        if self.d_disequalityReasonsMap.find(&pair).is_some() {
            return true;
        }
        let a = state.find(t1Id);
        let b = state.find(t2Id);
        if a != b && state.d_isConstant[a] && state.d_isConstant[b] {
            if ensureProof {
                self.d_disequalityReasonsMap
                    .insert(&pair, &vec![(t1Id, a), (t2Id, b)]);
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
            self.d_disequalityReasonsMap.insert(
                &pair,
                &vec![(lhs, app.d_a), (eqId, Self::FALSE_ID), (rhs, app.d_b)],
            );
        }
        true
    }

    pub fn consistent(&self) -> bool {
        !*self.d_done.get()
    }

    pub fn identify(&self) -> &str {
        &self.d_name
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

    fn setClassFind(&mut self, classId: EqualityNodeId, repId: EqualityNodeId) {
        let mut current = classId;
        loop {
            let node = &mut self.d_equalityNodes[current];
            node.d_findId = repId;
            current = node.d_nextId;
            if current == classId {
                break;
            }
        }
    }

    fn merge(&mut self, class1: EqualityNodeId, class2: EqualityNodeId) {
        self.setClassFind(class2, class1);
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
    }

    fn undoMerge(&mut self, class1: EqualityNodeId, class2: EqualityNodeId) {
        let [first, second] = self
            .d_equalityNodes
            .get_disjoint_mut([class1, class2])
            .unwrap();
        first.merge::<false>(second);
        self.setClassFind(class2, class2);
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
                        while let Some(id) = currentEdge {
                            let current = &bfsQueue[currentIndex];
                            self.explainEdge(
                                current.d_nodeId,
                                &self.d_equalityEdges[id],
                                equalities,
                                cache,
                            );
                            currentEdge = current.d_edgeId;
                            currentIndex = current.d_previousIndex;
                        }
                        return;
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
        }
    }
}
