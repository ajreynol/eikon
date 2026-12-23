//! Port of src/theory/sets/theory_sets_private.{h,cpp}.
//!
//! Sets theory implementation.
//!
//! TheorySetsPrivate is owned by TheorySets, in an `Rc` that knows itself, as
//! its strategy and the notification class of the equality engine point to
//! it; TheorySets and what it owns (the state, the inference manager, the
//! skolem cache and the care pair argument callback) are `Weak`s here. The
//! information of an equivalence class, which cvc5 allocates and keeps for
//! the life of the solver, is an `Rc<EqcInfo>`, and cvc5's `EqcInfo*` is an
//! `Option<Rc<EqcInfo>>`. What cvc5 keeps in `std::map`s and `std::set`s is in
//! `BTreeMap`s and `BTreeSet`s, which iterate in the same order. No borrow is
//! held across a call out of the solver, since a lemma can come back (its
//! terms are preregistered, and their new classes notified).
//!
//! Left out, as safe mode never reaches them (docs/porting.md, "Safe mode
//! decides the scope"):
//! - set cardinality (`sets-card-exp` is expert, and false in safe mode) and
//!   relations (`rels-exp`, likewise), whose kinds eikon does not have: the
//!   solvers `d_cardSolver` and `d_rels`, `ensureCardinalityEnabled`,
//!   `ensureRelationsEnabled`, `checkCardinality`, `checkRelations`,
//!   `checkTransitiveClosureDown` and `checkTransitiveClosureUp`, the flags
//!   `d_hasEnabledRels`, `d_rels_enabled`, `d_hasEnabledCard`,
//!   `d_card_enabled` and `d_higher_order_kinds_enabled` with
//!   `isHigherOrderKind`, the cases of `checkBasic`, `collectModelValues` and
//!   `preRegisterTerm` for them, and `d_zero`, `d_true` and `d_false`; and, since only cardinality
//!   sets them, `d_fullCheckIncomplete` and `d_fullCheckIncompleteId`, with
//!   the incompleteness check at the end of `postCheck`;
//! - the operators that take a function (`set.filter`, `set.map`,
//!   `rel.group`), which safe mode excludes: `checkFilters`, `checkFilterUp`,
//!   `checkFilterDown`, `checkMaps`, `checkMapUp`, `checkMapDown`,
//!   `mkApplyFunction`, `checkGroups`, `checkGroup` and the group rules
//!   (`groupEmpty` to `groupSamePart`), `defineSkolemPartFunction` and
//!   `registerAndAssertSkolemLemma`;
//! - the extended set operators (`sets-exp` is false in safe mode): the
//!   universe set part of `checkUpwardsClosure`, and
//!   `checkReduceComprehensions`;
//! - the branch of the expert option `setsProxyLemmas` in
//!   `checkDownwardsClosure`, which keeps its default (false);
//! - the case of `VARIABLE` in `preRegisterTerm`, which refuses a pool used
//!   as a set: only `TermPools::registerPool` marks a pool, for
//!   `declare-pool`, which safe mode refuses (`SolverEngine::declarePool`),
//!   so a variable is added to the equality engine, as by the default case;
//! - `getSolverState`, which only the relations solver calls.
//!
//! Trace output is omitted, as in the safe build.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::context::cdhashmap::CDHashMap;
use crate::context::cdhashset::CDHashSet;
use crate::context::cdo::CDO;
use crate::context::context::Context;
use crate::expr::node::{Node, TNode};
use crate::expr::node_trie::TNodeTrie;
use crate::expr::node_trie_algorithm::nodeTriePathPairProcess;
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::logic_exception::LogicException;
use crate::theory::care_pair_argument_callback::CarePairArgumentCallback;
use crate::theory::inference_id::InferenceId;
use crate::theory::inference_manager_buffered::InferenceManagerBuffered;
use crate::theory::sets::inference_manager::InferenceManager;
use crate::theory::sets::normal_form::NormalForm;
use crate::theory::sets::set_reduction::SetReduction;
use crate::theory::sets::skolem_cache::SkolemCache;
use crate::theory::sets::solver_state::SolverState;
use crate::theory::sets::strategy::Strategy;
use crate::theory::sets::term_registry::TermRegistry;
use crate::theory::sets::theory_sets::TheorySets;
use crate::theory::strategy::StrategyBase;
use crate::theory::theory::{EFFORT_FULL, Effort, Theory};
use crate::theory::theory_id::THEORY_SETS;
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::theory::theory_model::TheoryModel;
use crate::theory::theory_state::TheoryState;
use crate::theory::uf::equality_engine::EqualityEngine;
use crate::theory::uf::equality_engine_iterator::{EqClassIterator, EqClassesIterator};
use crate::theory::valuation::Valuation;
use crate::{Assert, Kind, SkolemId, throw};

type NodeBoolMap = CDHashMap<Node, bool>;
type NodeSet = CDHashSet<Node>;

pub struct EqcInfo {
    // singleton or emptyset equal to this eqc
    pub d_singleton: CDO<Node>,
}

impl EqcInfo {
    pub fn new(c: &Context) -> Self {
        Self {
            d_singleton: CDO::new(c, Some(&Node::null())),
        }
    }
}

type EqcInfoP = Option<Rc<EqcInfo>>;

pub struct TheorySetsPrivate {
    base: EnvObj,
    d_deq: NodeBoolMap,
    /// The set of terms that we have reduced via a lemma in the current user
    /// context.
    d_termProcessed: NodeSet,
    /// information necessary for equivalence classes
    d_eqc_info: RefCell<BTreeMap<Node, Rc<EqcInfo>>>,
    d_external: Weak<TheorySets>,
    /// The state of the sets solver at full effort
    d_state: Weak<SolverState>,
    /// The inference manager of the sets solver
    d_im: Weak<InferenceManager>,
    /// The term registry
    d_treg: TermRegistry,
    /// Pointer to the equality engine of theory of sets
    d_equalityEngine: RefCell<Option<Weak<EqualityEngine>>>,
    /// Reference to care pair argument callback, used for theory combination
    d_cpacb: Weak<CarePairArgumentCallback>,
    /// The relevant terms for the current full-effort check. Collected once
    /// per postCheck and reused by checkBasic while registering terms on each
    /// strategy pass (mirrors the hoist that used to live at the top of
    /// fullEffortCheck).
    d_relevantTerms: RefCell<BTreeSet<Node>>,
    /// The strategy that drives the full-effort check loop.
    d_strategy: Strategy,
}

impl TheorySetsPrivate {
    /// Constructs a new instance of TheorySetsPrivate w.r.t. the provided
    /// contexts.
    pub fn new(
        env: &Rc<Env>,
        external: &Weak<TheorySets>,
        state: &Weak<SolverState>,
        im: &Weak<InferenceManager>,
        skc: &Weak<SkolemCache>,
        cpacb: &Weak<CarePairArgumentCallback>,
    ) -> Rc<Self> {
        Rc::new_cyclic(|this: &Weak<TheorySetsPrivate>| {
            let base = EnvObj::new(env);
            let d_deq = CDHashMap::new(&base.context());
            let d_termProcessed = CDHashSet::new(&base.userContext());
            let d_treg = TermRegistry::new(env, im, skc);
            let tstate: Weak<dyn TheoryState> = state.clone();
            let tim: Weak<dyn InferenceManagerBuffered> = im.clone();
            let d_strategy = Strategy::new(this, &tstate, &tim);
            Self {
                base,
                d_deq,
                d_termProcessed,
                d_eqc_info: RefCell::new(BTreeMap::new()),
                d_external: external.clone(),
                d_state: state.clone(),
                d_im: im.clone(),
                d_treg,
                d_equalityEngine: RefCell::new(None),
                d_cpacb: cpacb.clone(),
                d_relevantTerms: RefCell::new(BTreeSet::new()),
                d_strategy,
            }
        })
    }

    /// The equality engine of theory of sets, which finishInit sets.
    fn ee(&self) -> Rc<EqualityEngine> {
        let ee = self.d_equalityEngine.borrow();
        Assert!(ee.is_some());
        ee.as_ref()
            .expect("the sets solver without an equality engine")
            .get()
    }

    /// Finish initialize, called after the equality engine of theory sets has
    /// been determined.
    pub fn finishInit(&self) {
        let ee = self.d_external.get().getEqualityEngine();
        Assert!(ee.is_some());
        *self.d_equalityEngine.borrow_mut() = ee.as_ref().map(Rc::downgrade);
        // build the full-effort strategy (step ordering)
        self.d_strategy.initializeStrategy();
    }

    pub fn eqNotifyNewClass(&self, t: &TNode) {
        if t.getKind() == Kind::SET_SINGLETON || t.getKind() == Kind::SET_EMPTY {
            let e = self
                .getOrMakeEqcInfo(t, Some(true))
                .expect("a made eqc info");
            e.d_singleton.set(&Node::from(t));
        }
    }

    pub fn eqNotifyMerge(&self, t1: &TNode, t2: &TNode) {
        let state = self.d_state.get();
        let im = self.d_im.get();
        if !state.isInConflict() && t1.getType(None).isSet() {
            let mut s1 = Node::null();
            let mut s2 = Node::null();
            let e2 = self.getOrMakeEqcInfo(t2, None);
            if let Some(e2) = &e2 {
                s2 = e2.d_singleton.get().clone();
                let e1 = self.getOrMakeEqcInfo(t1, None);
                if let Some(e1) = &e1 {
                    s1 = e1.d_singleton.get().clone();
                    if !s1.isNull() && !s2.isNull() {
                        if s1.getKind() == s2.getKind() {
                            // infer equality between elements of singleton
                            let exp = s1.eqNode(&s2);
                            let eq = s1[0].eqNode(&s2[0]);
                            im.assertSetsFact(&eq, true, InferenceId::SETS_SINGLETON_EQ, &exp);
                        } else {
                            // singleton equal to emptyset, conflict
                            let eqs = s1.eqNode(&s2);
                            im.assertSetsConflict(&eqs, InferenceId::SETS_EQ_CONFLICT);
                            return;
                        }
                    }
                } else {
                    // copy information
                    let e1 = self
                        .getOrMakeEqcInfo(t1, Some(true))
                        .expect("a made eqc info");
                    let s = e2.d_singleton.get().clone();
                    e1.d_singleton.set(&s);
                }
            }
            // merge membership list
            // if s1 has a singleton or empty set and s2 does not, we may have
            // new inferences to process.
            let checkSingleton = if s2.isNull() { s1 } else { Node::null() };
            let mut facts: Vec<Node> = Vec::new();
            // merge the membership list in the state, which may produce facts
            // or conflicts to propagate
            if !state.merge(t1, t2, &mut facts, &TNode::from(&checkSingleton)) {
                // conflict case
                Assert!(facts.len() == 1);
                im.assertSetsConflict(&facts[0], InferenceId::SETS_EQ_MEM_CONFLICT);
                return;
            }
            for f in &facts {
                Assert!(f.getKind() == Kind::IMPLIES);
                im.assertSetsFact(
                    &Node::from(&f[1]),
                    true,
                    InferenceId::SETS_EQ_MEM,
                    &Node::from(&f[0]),
                );
            }
        }
    }

    pub fn eqNotifyDisequal(&self, t1: &TNode, t2: &TNode, _reason: &TNode) {
        if t1.getType(None).isSet() {
            let eq = t1.eqNode(t2);
            if self.d_deq.find(&eq).is_none() {
                self.d_deq.insert(&eq, &true);
            }
        }
    }

    /// get or make eqc info
    fn getOrMakeEqcInfo(&self, n: &TNode, doMake: Option<bool>) -> EqcInfoP {
        let n = Node::from(n);
        if let Some(ei) = self.d_eqc_info.borrow().get(&n) {
            return Some(ei.clone());
        }
        if doMake.unwrap_or(false) {
            let ei = Rc::new(EqcInfo::new(&self.base.context()));
            self.d_eqc_info.borrow_mut().insert(n, ei.clone());
            return Some(ei);
        }
        None
    }

    /// Reset the per-pass full-effort state (solver state, inference manager,
    /// cardinality solver and incompleteness flags). Runs first on every
    /// strategy pass, before checkBasic registers terms.
    pub fn fullEffortReset(&self) {
        Assert!(self.ee().consistent());
        // reset the state object
        self.d_state.get().reset();
        // reset the inference manager
        let im = self.d_im.get();
        im.reset();
        im.clearPendingLemmas();
    }

    /// Register the relevant terms with the solver state and run the
    /// membership downwards/upwards closure schemas. Returns as soon as a
    /// fact or lemma has been produced, so the strategy can flush and
    /// restart.
    pub fn checkBasic(&self) {
        let ee = self.ee();
        let state = self.d_state.get();
        let im = self.d_im.get();
        // eikon: cvc5 counts the equivalence classes of each type here, for
        // trace output only.
        for eqc in EqClassesIterator::new(&ee) {
            let tn = eqc.getType(None);
            state.registerEqc(&tn, &eqc);
            for n in EqClassIterator::new(&TNode::from(&eqc), &ee) {
                // if it is not relevant, don't register it
                if !self.d_relevantTerms.borrow().contains(&n) {
                    continue;
                }
                let tnn = n.getType(None);
                // register it with the state
                state.registerTerm(&eqc, &tnn, &n);
                let nk = n.getKind();
                if nk == Kind::SET_SINGLETON {
                    // ensure the proxy has been introduced
                    self.d_treg.getProxy(&n);
                }
            }
        }

        im.doPendingLemmas();
        if im.hasSent() {
            return;
        }
        // check downwards closure
        self.checkDownwardsClosure();
        im.doPendingLemmas();
        if im.hasSent() {
            return;
        }
        // check upwards closure
        self.checkUpwardsClosure();
        im.doPendingLemmas();
    }

    /// This implements an inference schema based on the "downwards closure"
    /// of set membership. This roughly corresponds to the rules SET_UNION
    /// DOWN I and II, INTER DOWN I and II from Bansal et al IJCAR 2016, as
    /// well as rules for set difference.
    fn checkDownwardsClosure(&self) {
        let state = self.d_state.get();
        let im = self.d_im.get();
        let nm = self.base.nodeManager();
        // downwards closure
        let sec = state.getSetsEqClasses();
        for s in &sec {
            let nvsets = state.getNonVariableSets(s);
            if !nvsets.is_empty() {
                let smem = state.getMembers(s);
                for nv in &nvsets {
                    for mem in smem.values() {
                        let eq_set = nv;
                        Assert!(self.ee().areEqual(&mem[1], &TNode::from(eq_set)));
                        if mem[1] != *eq_set {
                            // eikon: setsProxyLemmas is expert, and false in
                            // safe mode (see the header)
                            let nmem = nm.mkNode(Kind::SET_MEMBER, (&mem[0], eq_set));
                            let nmem = self.base.rewrite(&nmem);
                            let exp = vec![mem.clone(), mem[1].eqNode(eq_set)];
                            im.assertInference_exps(
                                &nmem,
                                InferenceId::SETS_DOWN_CLOSURE,
                                &exp,
                                None,
                            );
                            if state.isInConflict() {
                                return;
                            }
                        }
                    }
                }
            }
        }
    }

    /// This implements an inference schema based on the "upwards closure" of
    /// set membership. This roughly corresponds to the rules SET_UNION UP,
    /// INTER UP I and II from Bansal et al IJCAR 2016, as well as rules for
    /// set difference.
    fn checkUpwardsClosure(&self) {
        let state = self.d_state.get();
        let im = self.d_im.get();
        // upwards closure
        let nm = self.base.nodeManager();
        let boi = state.getBinaryOpIndex();
        for (&k, itb) in &boi {
            for (r1i, it) in itb {
                let r1 = Node::from(&state.getRepresentative(&TNode::from(r1i)));
                // see if there are members in first argument r1
                let r1mem = state.getMembers(&r1);
                if !r1mem.is_empty() || k == Kind::SET_UNION {
                    for (r2i, term) in it {
                        let r2 = Node::from(&state.getRepresentative(&TNode::from(r2i)));
                        // see if there are members in second argument
                        let r2mem = state.getMembers(&r2);
                        let r2nmem = state.getNegativeMembers(&r2);
                        if !r2mem.is_empty() || k != Kind::SET_INTER {
                            // for all members of r1
                            if !r1mem.is_empty() {
                                for (xr, m1) in &r1mem {
                                    let x = Node::from(&m1[0]);
                                    let mut exp: Vec<Node> = vec![m1.clone()];
                                    state.addEqualityToExp(
                                        &Node::from(&term[0]),
                                        &Node::from(&m1[1]),
                                        &mut exp,
                                    );
                                    let mut valid = false;
                                    let mut inferType = 0;
                                    if k == Kind::SET_UNION {
                                        valid = true;
                                    } else if k == Kind::SET_INTER {
                                        // conclude x is in term
                                        // if also existing in members of r2
                                        if let Some(m2) = r2mem.get(xr) {
                                            exp.push(m2.clone());
                                            state.addEqualityToExp(
                                                &Node::from(&term[1]),
                                                &Node::from(&m2[1]),
                                                &mut exp,
                                            );
                                            state.addEqualityToExp(
                                                &x,
                                                &Node::from(&m2[0]),
                                                &mut exp,
                                            );
                                            valid = true;
                                        } else {
                                            // if not, check whether it is
                                            // definitely not a member, if
                                            // unknown, split
                                            if !r2nmem.contains_key(xr) {
                                                exp.push(
                                                    nm.mkNode(Kind::SET_MEMBER, (&x, &term[1])),
                                                );
                                                valid = true;
                                                inferType = 1;
                                            }
                                        }
                                    } else {
                                        Assert!(k == Kind::SET_MINUS);
                                        if !r2mem.contains_key(xr) {
                                            // must add lemma for set minus
                                            // since non-membership in this
                                            // case is not explained
                                            exp.push(
                                                nm.mkNode(Kind::SET_MEMBER, (&x, &term[1]))
                                                    .negate(),
                                            );
                                            valid = true;
                                            inferType = 1;
                                        }
                                    }
                                    if valid {
                                        let rr = self.ee().getRepresentative(&TNode::from(term));
                                        if !state.isMember(&TNode::from(&x), &rr) {
                                            let kk = self.d_treg.getProxy(term);
                                            let fact = nm.mkNode(Kind::SET_MEMBER, (&x, &kk));
                                            im.assertInference_exps(
                                                &fact,
                                                InferenceId::SETS_UP_CLOSURE,
                                                &exp,
                                                Some(inferType),
                                            );
                                            if state.isInConflict() {
                                                return;
                                            }
                                        }
                                    }
                                }
                            }
                            if k == Kind::SET_UNION && !r2mem.is_empty() {
                                // for all members of r2
                                for m2 in r2mem.values() {
                                    let x = Node::from(&m2[0]);
                                    let rr = self.ee().getRepresentative(&TNode::from(term));
                                    if !state.isMember(&TNode::from(&x), &rr) {
                                        let mut exp: Vec<Node> = vec![m2.clone()];
                                        state.addEqualityToExp(
                                            &Node::from(&term[1]),
                                            &Node::from(&m2[1]),
                                            &mut exp,
                                        );
                                        let r = self.d_treg.getProxy(term);
                                        let fact = nm.mkNode(Kind::SET_MEMBER, (&x, &r));
                                        im.assertInference_exps(
                                            &fact,
                                            InferenceId::SETS_UP_CLOSURE_2,
                                            &exp,
                                            None,
                                        );
                                        if state.isInConflict() {
                                            return;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        // eikon: cvc5 adds the memberships of the universe sets here, with
        // setsExp, which is false in safe mode (see the header).
    }

    /// Split on set disequalities (SET DISEQUALITY rule from Bansal et al
    /// IJCAR 2016). Runs after the operator rules to preserve the original
    /// inference order; running it earlier slows finite model finding (see
    /// strategy order).
    pub fn checkDisequalities(&self) {
        let state = self.d_state.get();
        let im = self.d_im.get();
        // disequalities
        let nm = self.base.nodeManager();
        let sm = nm.getSkolemManager();
        let ee = self.ee();
        for it in self.d_deq.begin() {
            if !*it.get() {
                // not active
                continue;
            }
            let deq = it.getKey().clone();
            // check if it is already satisfied
            Assert!(ee.hasTerm(&deq[0]) && ee.hasTerm(&deq[1]));
            let r1 = Node::from(&ee.getRepresentative(&deq[0]));
            let r2 = Node::from(&ee.getRepresentative(&deq[1]));
            let is_sat = state.isSetDisequalityEntailed(&r1, &r2);
            // will process regardless of sat/processed/unprocessed
            self.d_deq.insert(&deq, &false);

            if is_sat {
                // already satisfied
                continue;
            }
            if self.d_termProcessed.contains(&deq) {
                // already added lemma
                continue;
            }
            self.d_termProcessed.insert(&deq);
            self.d_termProcessed.insert(&deq[1].eqNode(&deq[0]));
            let x = sm.mkSkolemFunction_cacheVals(
                SkolemId::SETS_DEQ_DIFF,
                &[Node::from(&deq[0]), Node::from(&deq[1])],
            );
            let mem1 = nm.mkNode(Kind::SET_MEMBER, (&x, &deq[0]));
            let mem2 = nm.mkNode(Kind::SET_MEMBER, (&x, &deq[1]));
            let mdeq = nm.mkNode(Kind::EQUAL, (&mem1, &mem2)).negate();
            im.assertInference(&mdeq, InferenceId::SETS_DEQ, &deq.notNode(), Some(1));
            im.doPendingLemmas();
            if im.hasSent() {
                return;
            }
        }
    }

    /// Post-check, called after the fact queue of the theory is processed.
    pub fn postCheck(&self, level: Effort) {
        let state = self.d_state.get();
        // Decide once, from the pre-check state, whether this is a full-effort
        // check that should run. The old fullEffortCheck likewise read
        // isInConflict() and needCheck() a single time before running;
        // capturing it here keeps the incompleteness guard below structurally
        // identical to the old code and independent of whether these
        // predicates change while the strategy runs.
        let runFullCheck =
            level == EFFORT_FULL && !state.isInConflict() && !self.getValuation().needCheck();
        if runFullCheck {
            // Collect the relevant terms once for this check. checkBasic
            // reuses them while registering terms on every strategy pass;
            // this is the hoist that used to sit at the top of
            // fullEffortCheck.
            let external = self.d_external.get();
            let mut relevantTerms = BTreeSet::new();
            let irrKinds: BTreeSet<Kind> = BTreeSet::new();
            external.collectAssertedTerms(&mut relevantTerms, true, &irrKinds);
            external.computeRelevantTerms(&mut relevantTerms);
            *self.d_relevantTerms.borrow_mut() = relevantTerms;
        }
        // Run the strategy. This is the loop that used to be the body of
        // fullEffortCheck: it repeatedly runs the steps (checkBasic,
        // checkCardinality, checkRelations, ...) and flushes pending lemmas
        // until a conflict or lemma is produced or nothing new is asserted.
        // It is a no-op unless we are at a registered effort and not already
        // in conflict / needing a check.
        self.d_strategy.postCheck(level);
        // eikon: cvc5 reports the model as unsound here if full-effort
        // registration flagged a source of incompleteness, which only
        // cardinality does (see the header).
    }

    /// Notify new fact
    pub fn notifyFact(&self, atom: &TNode, polarity: bool, _fact: &TNode) {
        let state = self.d_state.get();
        if state.isInConflict() {
            return;
        }
        if atom.getKind() == Kind::SET_MEMBER && polarity {
            // check if set has a value, if so, we can propagate
            let r = self.ee().getRepresentative(&atom[1]);
            let e = self.getOrMakeEqcInfo(&r, Some(true));
            if let Some(e) = e {
                let s = e.d_singleton.get().clone();
                if !s.isNull() {
                    let nm = self.base.nodeManager();
                    let pexp = nm.mkNode(Kind::AND, (atom, &atom[1].eqNode(&s)));
                    let im = self.d_im.get();
                    if s.getKind() == Kind::SET_SINGLETON {
                        if s[0] != atom[0] {
                            let eq = s[0].eqNode(&atom[0]);
                            // triggers an internal inference
                            im.assertSetsFact(&eq, true, InferenceId::SETS_MEM_EQ, &pexp);
                        }
                    } else {
                        im.assertSetsConflict(&pexp, InferenceId::SETS_MEM_EQ_CONFLICT);
                    }
                }
            }
            // add to membership list
            state.addMember(&r, atom);
        }
    }
    //--------------------------------- end standard check

    pub fn computeCareGraph(&self) {
        let ee = self.ee();
        let ol = self.d_state.get().getOperatorList();
        for (&k, terms) in &ol {
            if k == Kind::SET_SINGLETON || k == Kind::SET_MEMBER || k == Kind::SET_CHOOSE {
                let mut index: BTreeMap<TypeNode, TNodeTrie> = BTreeMap::new();
                let mut arity: usize = 0;
                // populate indices
                for f1 in terms {
                    let f1 = TNode::from(f1);
                    Assert!(ee.hasTerm(&f1));
                    // break into index based on operator, and the type of the
                    // element type of the proper set, which notice must be
                    // safe wrt subtyping.
                    let tn = if k == Kind::SET_SINGLETON {
                        // get the type of the singleton set (not the type of
                        // its element)
                        f1.getType(None).getSetElementType()
                    } else if k == Kind::SET_MEMBER {
                        // get the element type of the set (not the type of
                        // the element)
                        f1[1].getType(None).getSetElementType()
                    } else {
                        Assert!(k == Kind::SET_CHOOSE);
                        f1.getType(None)
                    };
                    let mut reps: Vec<TNode> = Vec::new();
                    let mut hasCareArg = false;
                    for j in 0..f1.getNumChildren() {
                        reps.push(ee.getRepresentative(&f1[j]));
                        if self.isCareArg(&Node::from(&f1), j) {
                            hasCareArg = true;
                        }
                    }
                    if hasCareArg {
                        index.entry(tn).or_default().addTerm(&f1, &reps);
                        arity = reps.len();
                    }
                }
                if arity > 0 {
                    // for each index
                    let cpacb = self.d_cpacb.get();
                    for t in index.values() {
                        nodeTriePathPairProcess(t, arity, &*cpacb);
                    }
                }
            }
        }
    }

    fn isCareArg(&self, n: &Node, a: usize) -> bool {
        if self.ee().isTriggerTerm(&n[a], THEORY_SETS) {
            true
        } else if (n.getKind() == Kind::SET_MEMBER || n.getKind() == Kind::SET_SINGLETON)
            && a == 0
            && n[0].getType(None).isSet()
        {
            // when the elements themselves are sets
            true
        } else {
            // set.choose is a function, we must split on whether its
            // arguments are equal
            n.getKind() == Kind::SET_CHOOSE
        }
    }

    /// Collect model values in m based on the relevant terms given by termSet
    pub fn collectModelValues(&self, m: &dyn TheoryModel, termSet: &BTreeSet<Node>) -> bool {
        let state = self.d_state.get();
        let nm = self.base.nodeManager();
        // eikon: cvc5 takes the ordered equivalence classes of the
        // cardinality solver when cardinality is enabled, and records the
        // values in `mvals` for it (see the header).
        let sec = state.getSetsEqClasses();
        // The representative of a sets equivalence class may not be relevant
        // even if other terms in it are. We map each representative to a
        // relevant term in its equivalence class, if one exists, preferring
        // the representative itself.
        let mut relTerm: BTreeMap<Node, Node> = BTreeMap::new();
        for t in termSet {
            if t.getType(None).isSet() {
                let r = Node::from(&state.getRepresentative(&TNode::from(t)));
                if r == *t {
                    relTerm.insert(r, t.clone());
                } else {
                    relTerm.entry(r).or_insert_with(|| t.clone());
                }
            }
        }
        for eqc in sec.iter().rev() {
            let Some(rt) = relTerm.get(eqc) else {
                continue;
            };
            let mut els: Vec<Node> = Vec::new();
            // members that must be in eqc
            let emems = state.getMembers(eqc);
            for m1 in emems.values() {
                // when we have y -> (set.member x S) where rep(x)=y, we use x
                // in the model here. Using y may not be legal with respect to
                // subtyping, since y may be real where x is an int.
                let t = nm.mkNode(Kind::SET_SINGLETON, &m1[0]);
                els.push(t);
            }

            let rep = NormalForm::mkBop(Kind::SET_UNION, &els, &eqc.getType(None), None);
            let rep = self.base.rewrite(&rep);
            if !m.assertEquality(&TNode::from(rt), &TNode::from(&rep), true) {
                return false;
            }
            m.assertSkeleton(&TNode::from(&rep));

            // we add the element terms (singletons) as representatives to
            // tell the model builder to evaluate them along with their union
            // (rep). This is needed to account for cases when members and rep
            // are not enough for the model builder to evaluate set terms.
            // e.g.
            // eqc(rep) = [(union (singleton skolem) (singleton 0))]
            // eqc(skolem) = [0]
            // The model builder would fail to evaluate rep as (singleton 0)
            // if (singleton skolem) is not registered as a representative in
            // the model
            for el in &els {
                m.assertSkeleton(&TNode::from(el));
            }
        }
        true
    }

    /********************** Helper functions ***************************/

    /// get the valuation
    pub fn getValuation(&self) -> Valuation {
        self.d_external.get().getValuation().clone()
    }

    /// Is formula n entailed to have polarity pol in the current context?
    pub fn isEntailed(&self, n: &Node, pol: bool) -> bool {
        self.d_state.get().isEntailed(n, pol)
    }

    /// Adds inferences for splitting on arguments of a and b that are not
    /// equal nor disequal and are sets.
    pub fn processCarePairArgs(&self, a: &TNode, b: &TNode) {
        let ee = self.ee();
        let an = Node::from(a);
        let bn = Node::from(b);
        for k in 0..a.getNumChildren() {
            let x = &a[k];
            let y = &b[k];
            if !ee.areEqual(x, y) && self.isCareArg(&an, k) && self.isCareArg(&bn, k) {
                // splitting on sets (necessary for handling set of sets
                // properly)
                if x.getType(None).isSet() {
                    Assert!(y.getType(None).isSet());
                    self.d_im
                        .get()
                        .split(&x.eqNode(y), InferenceId::SETS_CG_SPLIT);
                }
            }
        }
    }

    pub fn preRegisterTerm(&self, node: &TNode) {
        let tn = node.getType(None);
        if tn.isSet() {
            self.ensureFirstClassSetType(&tn);
        }
        match node.getKind() {
            Kind::EQUAL | Kind::SET_MEMBER => {
                // add trigger predicate for equality and membership
                self.d_state.get().addEqualityEngineTriggerPredicate(node);
            }
            Kind::SET_CHOOSE => {
                self.ee().addTerm(node);
                // send the axiom for set.choose
                let lem = SetReduction::mkChooseMemberAxiom(&Node::from(node));
                self.d_im
                    .get()
                    .sendAxiomLemma(&lem, InferenceId::SETS_CHOOSE_MEMBER);
            }
            _ => self.ee().addTerm(node),
        }
    }

    /// ensure that the set type is over first class type, throw logic
    /// exception if not
    fn ensureFirstClassSetType(&self, tn: &TypeNode) {
        Assert!(tn.isSet());
        if !tn.getSetElementType().isFirstClass() {
            throw!(LogicException::new(format!(
                "Cannot handle sets of non-first class types, offending set type is {}",
                tn.toString()
            )));
        }
    }

    pub fn presolve(&self) {
        self.d_state.get().reset();
    }
}
