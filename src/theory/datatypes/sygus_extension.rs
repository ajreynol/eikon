//! Port of src/theory/datatypes/sygus_extension.{h,cpp}.
//!
//! The sygus extension of the theory of datatypes.
//!
//! eikon: the extension points to the theory's state and inference manager,
//! and to the sygus term database, by `Weak`s (docs/porting.md, "Mutual
//! references"); its members are in `Cell`s and `RefCell`s, so that its
//! methods take `&self`. A lemma is sent while no member is borrowed: the
//! theory engine may pre-register the lemma's terms at once, which calls
//! back into `preRegisterTerm`. Where cvc5 iterates over a map while sending
//! lemmas, eikon iterates over a copy; no lemma's call-back writes the maps
//! so iterated. The `Trace` statements are not ported, with the blocks under
//! `TraceIsOn` (tracing is not built), and with them `getCurrentTemplate`,
//! which only such a block calls.
//!
//! The conjecture of each anchor (`d_anchor_to_conj`, a raw pointer in
//! cvc5) is a `Weak`, as the quantifiers engine owns the conjectures.
//!
//! Left out, for options safe mode never changes: `--sygus-sym-break-lazy`,
//! `--sygus-sym-break-rlv` and `--sygus-fair-max` are expert, so safe mode
//! refuses them, and cvc5 sets none of them; they are always true. The
//! branches for false are left out, and with them
//! `SygusSizeDecisionStrategy::getOrMkActiveMeasureValue` and
//! `d_measure_value_active`, which only the sum of the sizes (no
//! `--sygus-fair-max`) uses.
//!
//! Left out, as nothing reaches it in cvc5 (docs/cvc5-changes.md, "Code that
//! nothing reaches"): `getSearchSizeFor` and `getGuardStatus`, which have no
//! caller, and `d_anchor_to_active_guard` and
//! `SygusSizeDecisionStrategy::d_anchors`, which are written and never read.
//! `d_zero` is never read either, but is made, as cvc5 makes it
//! (docs/porting.md, "Nodes that left-out code makes").
//!
//! cvc5 keys `d_simple_sb_pred` by a `bool` while `getSimpleSymBreakPred`
//! computes a value from 0 to 3 for that key, so 1, 2 and 3 share an entry;
//! eikon does the same. Since `usingSymbolicConsForEnumerator` is always
//! false (docs/cvc5-changes.md, "Code that nothing reaches"), the value is 0
//! or 2, and 2 comes with an enumerator in the first key where 0 comes with
//! null, so no two cases share an entry.
//!
//! In the fairness conflict of `--sygus-fair=direct`, cvc5 lists the active
//! terms in the order of a hash table, and eikon in that of its own
//! (docs/porting.md, "Hash tables iterate in their own order").

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::context::cdhashmap::CDHashMap;
use crate::context::cdhashset::CDHashSet;
use crate::expr::dtype_cons::DTypeConstructor;
use crate::expr::metakind::MetaKind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::options::datatypes_options::{
    SygusFairMode, SygusRewriterMode, SygusSimpleSymBreakMode,
};
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::logic_exception::LogicException;
use crate::theory::datatypes::inference_manager::InferenceManager;
use crate::theory::datatypes::sygus_datatype_utils::{SygusSymBreakOkAttribute, getSygusTermSize};
use crate::theory::datatypes::sygus_simple_sym::SygusSimpleSymBreak;
use crate::theory::datatypes::utils;
use crate::theory::decision_manager::StrategyId;
use crate::theory::decision_strategy::{
    DecisionStrategy, DecisionStrategyFmf, DecisionStrategyFmf_data,
    DecisionStrategyFmf_getNextDecisionRequest, DecisionStrategyFmf_initialize,
    DecisionStrategySingleton,
};
use crate::theory::inference_id::InferenceId;
use crate::theory::quantifiers::sygus::sygus_invariance::{
    EquivSygusInvarianceTest, SygusInvarianceTest,
};
use crate::theory::quantifiers::sygus::synth_conjecture::SynthConjecture;
use crate::theory::quantifiers::sygus::term_database_sygus::TermDbSygus;
use crate::theory::quantifiers::term_util::TermUtil;
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::theory::theory_state::TheoryState;
use crate::util::hash::{HashMap, HashSet};
use crate::util::rational::Rational;
use crate::{AlwaysAssert, Assert, AssertEqual, Kind, throw};

type IntMap = CDHashMap<Node, i32>;
type NodeMap = CDHashMap<Node, Node>;
type NodeSet = CDHashSet<Node>;

/// This is the sygus extension of the decision procedure for quantifier-free
/// inductive datatypes.
///
/// This class implements symmetry breaking techniques for sygus enumerators
/// (see `TermDbSygus::registerEnumerator`), when the option is enabled, in
/// the decision procedure for inductive datatypes. It lazily adds lemmas
/// that rule out syntactically redundant terms, as well as terms that are
/// equivalent (via rewriting) to previously considered terms. It also adds
/// lemmas that enforce fairness on the size of sygus enumerators.
pub struct SygusExtension {
    base: EnvObj,
    /// Reference to the theory state of theory of datatypes.
    d_state: Weak<dyn TheoryState>,
    /// The inference manager of the theory of datatypes.
    d_im: Weak<InferenceManager>,
    /// Pointer to the sygus term database.
    d_tds: Weak<TermDbSygus>,
    /// the simple symmetry breaking utility
    d_ssb: SygusSimpleSymBreak,
    /// Map from terms to the index of the tester that is asserted for them in
    /// the current SAT context. In other words, if d_testers[n] = 2, then the
    /// tester is-C_2(n) is asserted in this SAT context.
    d_testers: IntMap,
    /// Map from terms to the tester asserted for them.
    d_testers_exp: NodeMap,
    /// The set of (selector chain) terms that are active in the current SAT
    /// context. A selector chain term S_n( ... S_1( x )... ) is active if
    /// either:
    /// (1) n=0 and x is a sygus enumerator,
    ///   or:
    /// (2.1) S_{n-1}( ... S_1( x )) is active,
    /// (2.2) is-C( S_{n-1}( ... S_1( x )) ) is asserted in this SAT context,
    ///   and
    /// (2.3) S_n is a selector for constructor C.
    d_active_terms: NodeSet,
    /// Map from enumerators to a lower bound on their size in the current SAT
    /// context.
    d_currTermSize: IntMap,
    /// zero
    /// eikon: unread (see the header).
    #[allow(dead_code)]
    d_zero: Node,
    /// true
    d_true: Node,
    /// Map from terms (selector chains) to their anchors. The anchor of a
    /// selector chain S1( ... Sn( x ) ... ) is x.
    d_term_to_anchor: RefCell<HashMap<Node, Node>>,
    /// Map from anchors to the conjecture they are associated with.
    d_anchor_to_conj: RefCell<BTreeMap<Node, Option<Weak<SynthConjecture>>>>,
    /// Map from selector chains to their depth. The depth of a selector chain
    /// S_1( ... S_n( x ) ... ) is:
    ///   weight( S_1 ) + ... + weight( S_n ),
    /// where weight is the selector weight of S_i (see
    /// SygusTypeInfo::getSelectorWeight).
    d_term_to_depth: RefCell<HashMap<Node, u32>>,
    /// Map from terms (selector chains) to whether they are the topmost term
    /// of their type. For example, if:
    ///   S1 : T1 -> T2
    ///   S2 : T2 -> T2
    ///   S3 : T2 -> T1
    ///   S4 : T1 -> T3
    /// Then, x, S1( x ), and S4( S3( S2( S1( x ) ) ) ) are top-level terms,
    /// whereas S2( S1( x ) ) and S3( S2( S1( x ) ) ) are not.
    d_is_top_level: RefCell<HashMap<Node, bool>>,
    /// An instance of the above cache, for each anchor
    d_cache: RefCell<BTreeMap<Node, SearchCache>>,
    /// Maps sygus types to the "pre" and "post" traversal predicates for
    /// each variable (see `getTraversalPredicate`), by `isPre ? 0 : 1`.
    d_traversal_pred: [RefCell<BTreeMap<TypeNode, BTreeMap<Node, Node>>>; 2],
    /// traversal applications to Boolean variables
    d_traversal_bool: RefCell<BTreeMap<Node, Node>>,
    /// Cache of the relevancy conditions of terms (see
    /// `getRelevancyCondition`).
    d_rlv_cond: RefCell<BTreeMap<Node, Node>>,
    /// Cache of the simple symmetry breaking predicates, indexed by the
    /// enumerator (null if not variable agnostic), the type, the constructor
    /// index, the options (a `bool`, see the header) and the depth.
    #[allow(clippy::type_complexity)]
    d_simple_sb_pred: RefCell<
        BTreeMap<Node, BTreeMap<TypeNode, BTreeMap<i32, BTreeMap<bool, BTreeMap<u32, Node>>>>>,
    >,
    /// For each term, we cache the depth at which we have called
    /// `getSimpleSymBreakPred` for it.
    d_simple_proc: RefCell<HashMap<Node, u32>>,
    /// Whether we have registered each term as a size term (see
    /// `registerSizeTerm`).
    d_register_st: RefCell<BTreeMap<Node, bool>>,
    /// Map from measure terms to their decision strategy for search size.
    d_szinfo: RefCell<BTreeMap<Node, Rc<SygusSizeDecisionStrategy>>>,
    /// Map from enumerators (anchors) to their associated measure term.
    d_anchor_to_measure_term: RefCell<BTreeMap<Node, Node>>,
    /// Map from enumerators to the strategy that decides their active guard.
    d_anchor_to_ag_strategy: RefCell<BTreeMap<Node, Rc<dyn DecisionStrategy>>>,
    /// Generic measure term. This is a global term that is used as the
    /// measure term for all sygus enumerators that do not have active guards.
    d_generic_measure_term: RefCell<Node>,
}

/// Search cache
///
/// This stores sygus terms in the search, as well as the symmetry breaking
/// lemmas that are relevant to them, for an anchor.
#[derive(Default)]
struct SearchCache {
    /// A cache of all search terms for (types, sizes). See
    /// `registerSearchTerm` for definition of search terms.
    d_search_terms: BTreeMap<TypeNode, BTreeMap<u32, Vec<Node>>>,
    /// A cache of all symmetry breaking lemma templates for (types, sizes).
    d_sbLemmas: BTreeMap<TypeNode, BTreeMap<u64, Vec<Node>>>,
    /// search value
    ///
    /// For each sygus type, a map from a builtin term to a sygus term for
    /// that type that we encountered during the search whose analog rewrites
    /// to that term. The range of this map can be updated if we later
    /// encounter a sygus term that also rewrites to the builtin value but
    /// has a smaller term size.
    d_search_val: BTreeMap<TypeNode, HashMap<Node, Node>>,
    /// the size of terms in the range of d_search val.
    d_search_val_sz: BTreeMap<TypeNode, HashMap<Node, u32>>,
    /// a set of search values (in canonical form) that we have registered
    d_search_val_proc: HashSet<Node>,
}

/// Sygus size decision strategy
///
/// This strategy enforces that the measure term of an anchor is bounded by
/// a fixed size, which is incremented as the search proceeds.
pub struct SygusSizeDecisionStrategy {
    base: DecisionStrategyFmf_data,
    /// The measure term
    d_this: Node,
    /// The search sizes that have been asserted for the measure term.
    d_search_size: RefCell<BTreeMap<u32, bool>>,
    /// the current search size for the measure term
    d_curr_search_size: Cell<u32>,
    /// The inference manager we are using
    d_im: Weak<InferenceManager>,
    /// the measure value
    d_measure_value: RefCell<Node>,
}

impl SygusExtension {
    pub fn new(
        env: &Rc<Env>,
        s: &Weak<dyn TheoryState>,
        im: &Weak<InferenceManager>,
        tds: &Rc<TermDbSygus>,
    ) -> Self {
        let base = EnvObj::new(env);
        let d_testers = CDHashMap::new(&base.context());
        let d_testers_exp = CDHashMap::new(&base.context());
        let d_active_terms = CDHashSet::new(&base.context());
        let d_currTermSize = CDHashMap::new(&base.context());
        let nm = base.nodeManager();
        let d_zero = nm.mkConstInt(&Rational::from(0));
        let d_true = nm.mkConst(&true);
        Self {
            base,
            d_state: s.clone(),
            d_im: im.clone(),
            d_tds: Rc::downgrade(tds),
            d_ssb: SygusSimpleSymBreak::new(tds),
            d_testers,
            d_testers_exp,
            d_active_terms,
            d_currTermSize,
            d_zero,
            d_true,
            d_term_to_anchor: RefCell::new(HashMap::default()),
            d_anchor_to_conj: RefCell::new(BTreeMap::new()),
            d_term_to_depth: RefCell::new(HashMap::default()),
            d_is_top_level: RefCell::new(HashMap::default()),
            d_cache: RefCell::new(BTreeMap::new()),
            d_traversal_pred: [RefCell::new(BTreeMap::new()), RefCell::new(BTreeMap::new())],
            d_traversal_bool: RefCell::new(BTreeMap::new()),
            d_rlv_cond: RefCell::new(BTreeMap::new()),
            d_simple_sb_pred: RefCell::new(BTreeMap::new()),
            d_simple_proc: RefCell::new(HashMap::default()),
            d_register_st: RefCell::new(BTreeMap::new()),
            d_szinfo: RefCell::new(BTreeMap::new()),
            d_anchor_to_measure_term: RefCell::new(BTreeMap::new()),
            d_anchor_to_ag_strategy: RefCell::new(BTreeMap::new()),
            d_generic_measure_term: RefCell::new(Node::null()),
        }
    }

    /// eikon: the inference manager, which must exist while this does.
    fn im(&self) -> Rc<InferenceManager> {
        self.d_im.get()
    }

    /// eikon: the sygus term database, which must exist while this does.
    fn tds(&self) -> Rc<TermDbSygus> {
        self.d_tds.get()
    }

    /// Notify this class that tester for constructor tindex has been asserted
    /// for n. Exp is the literal corresponding to this tester. This method
    /// may add lemmas to the vector lemmas, for details see
    /// assertTesterInternal below. These lemmas are sent out on the output
    /// channel of datatypes by the caller.
    pub fn assertTester(&self, tindex: i32, n: &TNode, exp: &Node) {
        let n = Node::from(n);
        self.registerTerm(&n);
        // check if this is a relevant (sygus) term
        if self.d_term_to_anchor.borrow().contains_key(&n) {
            // if not already active (may have duplicate calls for the same
            // tester)
            if !self.d_active_terms.contains(&n) {
                self.d_testers.insert(&n, &tindex);
                self.d_testers_exp.insert(&n, exp);

                // check if parent is active
                let mut do_add = true;
                // eikon: --sygus-sym-break-lazy is always on (see the header)
                if n.getKind() == Kind::APPLY_SELECTOR {
                    let n0 = Node::from(&n[0]);
                    if !self.d_active_terms.contains(&n0) {
                        do_add = false;
                    } else {
                        // this must be a proper selector
                        let itt = self.d_testers.find(&n0);
                        Assert!(itt.is_some());
                        let ptindex = itt.map_or(0, |e| *e.get());
                        let ptn = n0.getType(None);
                        let pdt = ptn.getDType();
                        let sindex_in_parent = pdt
                            .index(ptindex as usize)
                            .getSelectorIndexInternal(&n.getOperator());
                        // the tester is irrelevant in this branch
                        if sindex_in_parent == -1 {
                            do_add = false;
                        }
                    }
                }
                if do_add {
                    self.assertTesterInternal(tindex, &n, exp);
                }
            }
        }
    }

    /// Notify this class that literal n has been asserted with the given
    /// polarity. This method may add lemmas to the vector lemmas, for
    /// instance based on inferring consequences of (not) n. These lemmas are
    /// sent out on the output channel of datatypes by the caller.
    pub fn assertFact(&self, n: &Node, polarity: bool) {
        if n.getKind() == Kind::DT_SYGUS_BOUND {
            let m = Node::from(&n[0]);
            self.registerMeasureTerm(&m);
            if self.base.options().borrow().datatypes().sygusFair == SygusFairMode::DT_SIZE {
                let its = self.d_szinfo.borrow().get(&m).cloned();
                Assert!(its.is_some());
                if let Some(its) = its {
                    let mt = its.getOrMkMeasureValue();
                    // it relates the measure term to arithmetic
                    let nm = self.base.nodeManager();
                    let blem = n.eqNode(&nm.mkNode(Kind::LEQ, (&mt, &n[1])));
                    self.im()
                        .lemma(&blem, InferenceId::DATATYPES_SYGUS_FAIR_SIZE, None);
                }
            }
            if polarity {
                let s = u64::from(n[1].getConst::<Rational>().getNumerator().toUnsignedInt());
                self.notifySearchSize(&m, s);
            }
        } else if n.getKind() == Kind::DT_HEIGHT_BOUND || n.getKind() == Kind::DT_SIZE_BOUND {
            // reduce to arithmetic TODO ?
        }
    }

    /// Get term order predicate
    ///
    /// Assuming that n1 and n2 are children of a commutative operator, this
    /// returns a symmetry breaking predicate that can be instantiated for n1
    /// and n2 while preserving satisfiability. By default, this is the
    /// predicate ( DT_SIZE n1 ) >= ( DT_SIZE n2 )
    fn getTermOrderPredicate(&self, n1: &Node, n2: &Node) -> Node {
        let nm = self.base.nodeManager();
        // size of left is greater than or equal to the size of right
        nm.mkNode(
            Kind::GEQ,
            (
                &nm.mkNode(Kind::DT_SIZE, n1.clone()),
                &nm.mkNode(Kind::DT_SIZE, n2.clone()),
            ),
        )
    }

    /// Register term n of sygus-type tn
    ///
    /// This registers n as a term of sygus type tn, computes its anchor,
    /// depth and whether it is top-level, and registers it as a search term
    /// (see `registerSearchTerm`) if it is part of the sygus search.
    fn registerTerm(&self, n: &Node) {
        if self.d_is_top_level.borrow().contains_key(n) {
            return;
        }
        self.d_is_top_level.borrow_mut().insert(n.clone(), false);
        let tn = n.getType(None);
        let mut d: u32 = 0;
        let mut is_top_level = false;
        let mut success = false;
        if n.getKind() == Kind::APPLY_SELECTOR {
            let n0 = Node::from(&n[0]);
            self.registerTerm(&n0);
            let it = self.d_term_to_anchor.borrow().get(&n0).cloned();
            if let Some(a) = it {
                self.d_term_to_anchor.borrow_mut().insert(n.clone(), a);
                let sel_weight = self
                    .tds()
                    .getSelectorWeight(&n0.getType(None), &n.getOperator());
                let d0 = *self
                    .d_term_to_depth
                    .borrow_mut()
                    .entry(n0.clone())
                    .or_insert(0);
                d = d0 + sel_weight;
                is_top_level = self.computeTopLevel(&tn, &n0);
                success = true;
            }
        } else if n.isVar() {
            self.registerSizeTerm(n);
            let registered = *self
                .d_register_st
                .borrow_mut()
                .entry(n.clone())
                .or_insert(false);
            if registered {
                self.d_term_to_anchor
                    .borrow_mut()
                    .insert(n.clone(), n.clone());
                let conj = self
                    .tds()
                    .getConjectureForEnumerator(n)
                    .map(|c| Rc::downgrade(&c));
                self.d_anchor_to_conj.borrow_mut().insert(n.clone(), conj);
                // this assertion fails if we have a sygus term in the search
                // that is unmeasured
                d = 0;
                is_top_level = true;
                success = true;
            }
        }
        if success {
            self.d_term_to_depth.borrow_mut().insert(n.clone(), d);
            self.d_is_top_level
                .borrow_mut()
                .insert(n.clone(), is_top_level);
            self.registerSearchTerm(&tn, d, n, is_top_level);
        }
    }

    /// Computes the top-level status of n, which is the topmost term of its
    /// type among the selector chain it belongs to.
    fn computeTopLevel(&self, tn: &TypeNode, n: &Node) -> bool {
        if n.getType(None) == *tn {
            false
        } else if n.getKind() == Kind::APPLY_SELECTOR {
            self.computeTopLevel(tn, &Node::from(&n[0]))
        } else {
            true
        }
    }

    /// Assert tester internal
    ///
    /// This function is called when the tester with index tindex is asserted
    /// for n, exp is the tester predicate. For example, for grammar:
    ///   A -> A+A | x | 1 | 0
    /// when is_+( d ) is asserted,
    /// assertTesterInternal(0, s( d ), is_+( s( d ) ),...) is called. This
    /// function may add lemmas to lemmas, which are sent out on the output
    /// channel of datatypes by the caller.
    ///
    /// These lemmas are of various forms, including:
    /// (1) dynamic symmetry breaking clauses for subterms of n (those added
    /// to lemmas on calls to addSymBreakLemmasFor, see function below),
    /// (2) static symmetry breaking clauses for subterms of n (those added to
    /// lemmas on getSimpleSymBreakPred, see function below),
    /// (3) conjecture-specific symmetry breaking lemmas, see
    /// SynthConjecture::getSymmetryBreakingPredicate,
    /// (4) fairness conflicts if sygusFair() is SygusFairMode::DIRECT, e.g.:
    ///    size( d ) <= 1 V ~is-C1_T( d ) V ~is-C2_T( d.1 )
    /// where C1 and C2 are non-nullary constructors.
    fn assertTesterInternal(&self, tindex: i32, n: &Node, exp: &Node) {
        let ntn = n.getType(None);
        if !ntn.isDatatype() {
            // nothing to do for non-datatype types
            return;
        }
        let dt = ntn.getDType();
        if !dt.isSygus() {
            // nothing to do for non-sygus-datatype type
            return;
        }
        self.d_active_terms.insert(n);

        // get the search size for this
        let a = self.d_term_to_anchor.borrow().get(n).cloned();
        Assert!(a.is_some());
        let a = a.unwrap_or_default();
        let m = self.d_anchor_to_measure_term.borrow().get(&a).cloned();
        Assert!(m.is_some());
        let m = m.unwrap_or_default();
        let itsz = self.d_szinfo.borrow().get(&m).cloned();
        Assert!(itsz.is_some());
        let ssz = itsz.map_or(0, |s| s.d_curr_search_size.get());
        let nm = self.base.nodeManager();
        let tds = self.tds();

        let sygusFair = self.base.options().borrow().datatypes().sygusFair;
        if sygusFair == SygusFairMode::DIRECT {
            if dt.index(tindex as usize).getNumArgs() > 0 {
                let nti = tds.getTypeInfo(&ntn);
                // consider lower bounds for size of types
                let lb_add = nti.getMinConsTermSize(tindex as u32);
                let lb_rem = if *n == a { 0 } else { nti.getMinTermSize() };
                Assert!(lb_add >= lb_rem);
                let e = self.d_currTermSize.index(&a);
                let v = *e.get();
                e.set(&(v + (lb_add - lb_rem) as i32));
            }
            let currSize = *self.d_currTermSize.index(&a).get();
            if currSize as u32 > ssz {
                // conflict
                let mut conflict: Vec<Node> = Vec::new();
                let active: Vec<Node> = self.d_active_terms.begin().keys().cloned().collect();
                for x in active {
                    let xa = self
                        .d_term_to_anchor
                        .borrow_mut()
                        .entry(x.clone())
                        .or_default()
                        .clone();
                    if xa == a {
                        let ittv = self.d_testers.find(&x);
                        Assert!(ittv.is_some());
                        let tidx = ittv.map_or(0, |e| *e.get());
                        let dti = x.getType(None).getDType();
                        if dti.index(tidx as usize).getNumArgs() > 0 {
                            let itt = self.d_testers_exp.find(&x);
                            Assert!(itt.is_some());
                            if let Some(itt) = itt {
                                conflict.push(itt.get().clone());
                            }
                        }
                    }
                }
                // Notice that conflict.size() is typically equal to
                // d_currTermSize[a].get(), except in cases where the size
                // annotation is not equal to (0,1) for (nullary,
                // non-nullary) constructors.
                // include the fairness literal for the current size, which is
                // typically asserted in the current context.
                let fairLit = nm.mkNode(
                    Kind::DT_SYGUS_BOUND,
                    (&m, &nm.mkConstInt(&Rational::from(ssz))),
                );
                conflict.push(fairLit);
                let conf = nm.mkNode(Kind::AND, &conflict);
                let confn = conf.negate();
                self.im().lemma(
                    &confn,
                    InferenceId::DATATYPES_SYGUS_FAIR_SIZE_CONFLICT,
                    None,
                );
                return;
            }
        }

        // now, add all applicable symmetry breaking lemmas for this term
        Assert!(self.d_term_to_depth.borrow().contains_key(n));
        let d = *self
            .d_term_to_depth
            .borrow_mut()
            .entry(n.clone())
            .or_insert(0);
        // eikon: --sygus-sym-break-lazy is always on (see the header)
        // dynamic symmetry breaking
        self.addSymBreakLemmasFor(&ntn, n, d);

        let max_depth = ssz.saturating_sub(d);
        let min_depth = *self
            .d_simple_proc
            .borrow_mut()
            .entry(exp.clone())
            .or_insert(0);
        if min_depth <= max_depth {
            let x = self.getFreeVar(&ntn);
            let mut sbLemmas: Vec<(Node, InferenceId)> = Vec::new();
            // symmetry breaking lemmas requiring predicate elimination
            let mut sb_elim_pred: BTreeMap<Node, bool> = BTreeMap::new();
            let usingSymCons = tds.usingSymbolicConsForEnumerator(&m);
            let isVarAgnostic = tds.isVariableAgnosticEnumerator(&m);
            for ds in 0..=max_depth {
                // static conjecture-independent symmetry breaking
                let ipred =
                    self.getSimpleSymBreakPred(&m, &ntn, tindex, ds, usingSymCons, isVarAgnostic);
                if !ipred.isNull() {
                    sbLemmas.push((ipred.clone(), InferenceId::DATATYPES_SYGUS_SIMPLE_SYM_BREAK));
                    if ds == 0 && isVarAgnostic {
                        sb_elim_pred.insert(ipred, true);
                    }
                }
                // static conjecture-dependent symmetry breaking
                let itc = self.d_anchor_to_conj.borrow().get(&a).cloned();
                if let Some(conj) = itc
                    && let Some(conj) = conj.and_then(|c| c.upgrade())
                {
                    let dpred = conj.getSymmetryBreakingPredicate(
                        &Node::from(&x),
                        &a,
                        &ntn,
                        tindex as u32,
                        ds,
                    );
                    if !dpred.isNull() {
                        sbLemmas.push((dpred, InferenceId::DATATYPES_SYGUS_CDEP_SYM_BREAK));
                    }
                }
            }

            // add the above symmetry breaking predicates to lemmas
            let mut cache: HashMap<TNode, TNode> = HashMap::default();
            let rlv = self.getRelevancyCondition(n);
            for (slem, id) in &sbLemmas {
                let mut sslem = slem.substitute(&x, n, Some(&mut cache));
                // if we require predicate elimination
                if sb_elim_pred.contains_key(slem) {
                    sslem = self.eliminateTraversalPredicates(&sslem);
                }
                if !rlv.isNull() {
                    sslem = nm.mkNode(Kind::OR, (&rlv, &sslem));
                }
                self.im().lemma(&sslem, *id, None);
            }
        }
        self.d_simple_proc
            .borrow_mut()
            .insert(exp.clone(), max_depth + 1);

        // now activate the children those testers were previously asserted
        // in this context and are awaiting activation, if they exist.
        // eikon: --sygus-sym-break-lazy is always on (see the header)
        let dc = dt.index(tindex as usize);
        for j in 0..dc.getNumArgs() {
            let sel = nm.mkNode(
                Kind::APPLY_SELECTOR,
                (&self.getSelectorInternal(&ntn, &dc, j), n),
            );
            Assert!(!self.d_active_terms.contains(&sel));
            if let Some(itt) = self.d_testers.find(&sel) {
                Assert!(self.d_testers_exp.find(&sel).is_some());
                let t = *itt.get();
                let texp = self.d_testers_exp.index(&sel).get().clone();
                self.assertTesterInternal(t, &sel, &texp);
            }
        }
    }

    /// Get relevancy condition
    ///
    /// This returns (the negation of) a predicate that holds in the contexts
    /// in which the selector chain n is specified. For example, the negation
    /// of the relevancy condition for sel_{C2,1}( sel_{C1,1}( d ) ) is
    ///    ~( is-C1( d ) ^ is-C2( sel_{C1,1}( d ) ) )
    /// If shared selectors are enabled, this is a conjunction of disjunctions,
    /// since shared selectors may apply to multiple constructors.
    fn getRelevancyCondition(&self, n: &Node) -> Node {
        // eikon: --sygus-sym-break-rlv is always on (see the header)
        if let Some(c) = self.d_rlv_cond.borrow().get(n) {
            return c.clone();
        }
        let mut cond = Node::null();
        if n.getKind() == Kind::APPLY_SELECTOR {
            let nm = self.base.nodeManager();
            let n0 = Node::from(&n[0]);
            let ntn = n0.getType(None);
            let dt = ntn.getDType();
            let sel = n.getOperator();
            if self.base.options().borrow().datatypes().dtSharedSelectors {
                let mut disj: Vec<Node> = Vec::new();
                let mut excl = false;
                for i in 0..dt.getNumConstructors() {
                    let sindexi = dt.index(i).getSelectorIndexInternal(&sel);
                    if sindexi != -1 {
                        disj.push(utils::mkTester(&n0, i as i32, &dt).negate());
                    } else {
                        excl = true;
                    }
                }
                Assert!(!disj.is_empty());
                if excl {
                    cond = if disj.len() == 1 {
                        disj[0].clone()
                    } else {
                        nm.mkNode(Kind::AND, &disj)
                    };
                }
            } else {
                let sindex = utils::cindexOf(&sel);
                cond = utils::mkTester(&n0, sindex as i32, &dt).negate();
            }
            let c1 = self.getRelevancyCondition(&n0);
            if cond.isNull() {
                cond = c1;
            } else if !c1.isNull() {
                cond = nm.mkNode(Kind::OR, (&cond, &c1));
            }
        }
        self.d_rlv_cond.borrow_mut().insert(n.clone(), cond.clone());
        cond
    }

    /// Get traversal predicate
    ///
    /// Get the predicates (pre, post) whose truth denotes whether n (which is
    /// of sygus type tn) has been traversed in a pre/post-order traversal of
    /// an enumerator. These are used for variable agnostic symmetry breaking.
    fn getTraversalPredicate(&self, tn: &TypeNode, n: &Node, isPre: bool) -> Node {
        let index = if isPre { 0 } else { 1 };
        if let Some(p) = self.d_traversal_pred[index]
            .borrow_mut()
            .entry(tn.clone())
            .or_default()
            .get(n)
        {
            return p.clone();
        }
        let nm = self.base.nodeManager();
        let types = vec![tn.clone()];
        let ptn = nm.mkPredicateType(&types);
        let pred = NodeManager::mkDummySkolem(if isPre { "pre" } else { "post" }, &ptn, None);
        self.d_traversal_pred[index]
            .borrow_mut()
            .entry(tn.clone())
            .or_default()
            .insert(n.clone(), pred.clone());
        pred
    }

    /// eliminate traversal predicates
    ///
    /// This replaces all applications of traversal predicates P( x ) in n
    /// with unique Boolean variables, given by d_traversal_bool[ P( x ) ],
    /// and returns the result of this replacement.
    fn eliminateTraversalPredicates(&self, n: &Node) -> Node {
        let nm = self.base.nodeManager();
        let mut visited: HashMap<TNode, Node> = HashMap::default();
        let mut visit: Vec<TNode> = vec![TNode::from(n)];
        while let Some(cur) = visit.pop() {
            match visited.get(&cur).cloned() {
                None => {
                    if cur.getKind() == Kind::APPLY_UF {
                        Assert!(cur.getType(None).isBoolean());
                        Assert!(
                            cur.getNumChildren() == 1
                                && (cur[0].isVar() || cur[0].getKind() == Kind::APPLY_SELECTOR)
                        );
                        let key = Node::from(&cur);
                        let ittb = self.d_traversal_bool.borrow().get(&key).cloned();
                        let ret = match ittb {
                            Some(r) => r,
                            None => {
                                let name = format!("v_{}", key.toString());
                                let r = NodeManager::mkDummySkolem(&name, &cur.getType(None), None);
                                self.d_traversal_bool.borrow_mut().insert(key, r.clone());
                                r
                            }
                        };
                        visited.insert(cur, ret);
                    } else {
                        visited.insert(cur.clone(), Node::null());
                        visit.push(cur.clone());
                        for cn in cur.begin() {
                            visit.push(cn.clone());
                        }
                    }
                }
                Some(v) if v.isNull() => {
                    let mut ret = Node::from(&cur);
                    let mut childChanged = false;
                    let mut children: Vec<Node> = Vec::new();
                    if cur.getMetaKind() == MetaKind::PARAMETERIZED {
                        children.push(cur.getOperator());
                    }
                    for cn in cur.begin() {
                        let it = visited.get(cn).cloned();
                        Assert!(it.as_ref().is_some_and(|c| !c.isNull()));
                        let cv = it.unwrap_or_default();
                        childChanged = childChanged || *cn != cv;
                        children.push(cv);
                    }
                    if childChanged {
                        ret = nm.mkNode(cur.getKind(), &children);
                    }
                    visited.insert(cur, ret);
                }
                Some(_) => {}
            }
        }
        let res = visited.get(&TNode::from(n)).cloned();
        Assert!(res.as_ref().is_some_and(|r| !r.isNull()));
        res.unwrap_or_default()
    }

    /// Get simple symmetry breakind predicate
    ///
    /// This function returns the "static" symmetry breaking lemma template
    /// for terms with type tn and constructor index tindex, for the given
    /// depth. This includes inferences about size with depth=0. Given grammar:
    ///   A -> ite( B, A, A ) | A+A | x | 1 | 0
    ///   B -> A = A
    /// Examples of static symmetry breaking lemma templates are:
    ///   for +, depth 0: size(z)=size(z.1)+size(z.2)+1
    ///   for +, depth 1: ~is-0( z.1 ) ^ ~is-0( z.2 ) ^ F
    ///     where F ensures the constructor of z.1 is less than that of z.2
    ///     based on some ordering.
    ///   for ite, depth 1: z.2 != z.3
    /// These templates can be thought of as "hard-coded" cases of dynamic
    /// symmetry breaking lemma templates. Notice that the above lemma
    /// templates are in terms of getFreeVar( tn ), hence only one is created
    /// per (constructor, depth). A static symmetry break lemma template F[z]
    /// for constructor C are included in lemmas of the form:
    ///   is-C( t ) => F[t]
    /// where t is a search term, see registerSearchTerm for definition of
    /// search term.
    ///
    /// usingSymCons: whether we are using symbolic constructors for subterms
    /// in the type tn,
    /// isVarAgnostic: whether the terms we are enumerating are agnostic to
    /// variables.
    ///
    /// The latter options are used to determine whether we need to apply
    /// symmetry breaking lemmas.
    #[allow(clippy::needless_range_loop)]
    fn getSimpleSymBreakPred(
        &self,
        e: &Node,
        tn: &TypeNode,
        tindex: i32,
        depth: u32,
        usingSymCons: bool,
        isVarAgnostic: bool,
    ) -> Node {
        // Compute the tuple of expressions we hash the predicate for.

        // The hash value in d_simple_sb_pred for the given options
        let mut optHashVal: u32 = if usingSymCons { 1 } else { 0 };
        let e = if isVarAgnostic && depth == 0 {
            // variable agnostic symmetry breaking only applies at depth 0
            optHashVal += 2;
            e.clone()
        } else {
            // enumerator is only specific to variable agnostic symmetry
            // breaking
            Node::null()
        };
        // eikon: cvc5's key is a bool (see the header)
        let optKey = optHashVal != 0;
        if let Some(p) = self
            .d_simple_sb_pred
            .borrow()
            .get(&e)
            .and_then(|m| m.get(tn))
            .and_then(|m| m.get(&tindex))
            .and_then(|m| m.get(&optKey))
            .and_then(|m| m.get(&depth))
        {
            return p.clone();
        }
        // this function is only called on sygus datatype types
        Assert!(tn.isDatatype());
        let nm = self.base.nodeManager();
        let n = Node::from(&self.getFreeVar(tn));
        let dt = tn.getDType();
        Assert!(dt.isSygus());
        Assert!(tindex >= 0 && tindex < dt.getNumConstructors() as i32);

        let tds = self.tds();
        let ti = tds.getTypeInfo(tn);
        let dc = dt.index(tindex as usize);
        // get the kind of the constructor operator
        let nk = ti.getConsNumKind(tindex as u32);
        // is this the any-constant constructor?
        let isAnyConstant = dc.isSygusAnyConstant();

        // conjunctive conclusion of lemma
        let mut sbp_conj: Vec<Node> = Vec::new();

        // the number of (sygus) arguments
        // Notice if this is an any-constant constructor, its child is not a
        // sygus child, hence we set to 0 here.
        let dt_index_nargs = if isAnyConstant { 0 } else { dc.getNumArgs() };

        // builtin type
        let tnb = dt.getSygusType();
        // get children
        let mut children: Vec<Node> = Vec::new();
        for j in 0..dt_index_nargs {
            let sel = nm.mkNode(
                Kind::APPLY_SELECTOR,
                (&self.getSelectorInternal(tn, &dc, j), &n),
            );
            Assert!(sel.getType(None).isDatatype());
            children.push(sel);
        }

        let (sygusFair, sygusSimpleSymBreak, dtSharedSelectors) = {
            let opts = self.base.options();
            let opts = opts.borrow();
            let dto = opts.datatypes();
            (
                dto.sygusFair,
                dto.sygusSimpleSymBreak,
                dto.dtSharedSelectors,
            )
        };
        if depth == 0 {
            // fairness
            if sygusFair == SygusFairMode::DT_SIZE && !isAnyConstant {
                let szl = nm.mkNode(Kind::DT_SIZE, n.clone());
                let szr = nm.mkNode(
                    Kind::DT_SIZE,
                    utils::getInstCons(&n, &dt, tindex as usize, dtSharedSelectors),
                );
                let szr = self.base.rewrite(&szr);
                sbp_conj.push(szl.eqNode(&szr));
            }
            if isVarAgnostic {
                // Enforce symmetry breaking lemma template for each x_i:
                // template z.
                //   is-x_i( z ) => pre_{x_{i-1}}( z )
                //   for args a = 1...n
                //      // pre-definition
                //      pre_{x_i}( z.a ) = a=0 ? pre_{x_i}( z ) : post_{x_i}( z.{a-1} )
                //   post_{x_i}( z ) = post_{x_i}( z.n ) OR is-x_i( z )

                // Notice that we are constructing a symmetry breaking template
                // under the condition that is-C( z ) holds in this method,
                // where C is the tindex^{th} constructor of dt. Thus,
                // is-x_i( z ) is either true or false below.

                let svl = dt.getSygusVarList();
                // for each variable
                Assert!(!e.isNull());
                let etn = e.getType(None);
                // for each variable in the sygus type
                for var in svl.begin() {
                    let var = Node::from(var);
                    let eti = tds.getTypeInfo(&etn);
                    let sc = eti.getSubclassForVar(&var);
                    if eti.getNumSubclassVars(sc) == 1 {
                        // unique variable in singleton subclass, skip
                        continue;
                    }
                    // Compute the "predecessor" variable in the subclass of
                    // var.
                    let mut predVar = Node::null();
                    let mut scindex: u32 = 0;
                    if eti.getIndexInSubclassForVar(&var, &mut scindex) && scindex > 0 {
                        predVar = eti.getVarSubclassIndex(sc, scindex - 1);
                    }
                    let preParentOp = self.getTraversalPredicate(tn, &var, true);
                    let preParent = nm.mkNode(Kind::APPLY_UF, (&preParentOp, &n));
                    let mut prev = preParent;
                    // for each child
                    for child in &children {
                        let ctn = child.getType(None);
                        // my pre is equal to the previous
                        let preCurrOp = self.getTraversalPredicate(&ctn, &var, true);
                        let preCurr = nm.mkNode(Kind::APPLY_UF, (&preCurrOp, child));
                        // definition of pre, for each argument
                        sbp_conj.push(preCurr.eqNode(&prev));
                        let postCurrOp = self.getTraversalPredicate(&ctn, &var, false);
                        prev = nm.mkNode(Kind::APPLY_UF, (&postCurrOp, child));
                    }
                    let postParent = self.getTraversalPredicate(tn, &var, false);
                    let finish = nm.mkNode(Kind::APPLY_UF, (&postParent, &n));
                    // check if we are constructing the symmetry breaking
                    // predicate for the variable in question. If so,
                    // is-{x_i}( z ) is true.
                    let varCn = ti.getOpConsNum(&var);
                    if varCn == tindex {
                        // the post value is true
                        prev = self.d_true.clone();
                        // requirement : If I am the variable, I must have seen
                        // the variable before this one in its type class.
                        if !predVar.isNull() {
                            let preParentPredVarOp = self.getTraversalPredicate(tn, &predVar, true);
                            let preParentPredVar =
                                nm.mkNode(Kind::APPLY_UF, (&preParentPredVarOp, &n));
                            sbp_conj.push(preParentPredVar);
                        }
                    }
                    // definition of post
                    sbp_conj.push(finish.eqNode(&prev));
                }
            }
        }

        // if we are the "any constant" constructor, we do no symmetry breaking
        // only do simple symmetry breaking up to depth 2
        let mut doSymBreak = sygusSimpleSymBreak != SygusSimpleSymBreakMode::NONE;
        if isAnyConstant || depth > 2 {
            doSymBreak = false;
        }
        // symmetry breaking
        if doSymBreak {
            // direct solving for children
            //   for instance, we may want to insist that the LHS of SUB is 0
            let mut children_solved: BTreeMap<u32, u32> = BTreeMap::new();
            for j in 0..dt_index_nargs as u32 {
                let i = self.d_ssb.solveForArgument(tn, tindex as u32, j);
                if i >= 0 {
                    children_solved.insert(j, i as u32);
                    let ctn = children[j as usize].getType(None);
                    let cdt = ctn.getDType();
                    Assert!(i < cdt.getNumConstructors() as i32);
                    sbp_conj.push(utils::mkTester(&children[j as usize], i, &cdt));
                }
            }

            // depth 1 symmetry breaking : talks about direct children
            if depth == 1 {
                if nk != Kind::UNDEFINED_KIND {
                    // commutative operators
                    if TermUtil::isComm(nk, None)
                        && children.len() == 2
                        && children[0].getType(None) == children[1].getType(None)
                    {
                        let order_pred = self.getTermOrderPredicate(&children[0], &children[1]);
                        sbp_conj.push(order_pred);
                    }
                    // operators whose arguments are non-additive (e.g. should
                    // be different)
                    let mut deq_child: [Vec<usize>; 2] = [Vec::new(), Vec::new()];
                    if children.len() == 2 && children[0].getType(None) == *tn {
                        let mut argDeq = false;
                        if TermUtil::isNonAdditive(nk) {
                            argDeq = true;
                        } else {
                            // other cases of rewriting x k x -> x'
                            let mut req_const = Node::null();
                            if nk == Kind::GT
                                || nk == Kind::LT
                                || nk == Kind::XOR
                                || nk == Kind::SUB
                                || nk == Kind::BITVECTOR_SUB
                                || nk == Kind::BITVECTOR_XOR
                                || nk == Kind::BITVECTOR_UREM
                            {
                                // must have the zero element
                                req_const = TermUtil::mkTypeValue(&tnb, 0);
                            } else if nk == Kind::EQUAL
                                || nk == Kind::LEQ
                                || nk == Kind::GEQ
                                || nk == Kind::BITVECTOR_XNOR
                            {
                                req_const = TermUtil::mkTypeMaxValue(&tnb);
                            }
                            // cannot do division since we have to consider
                            // when both are zero
                            if !req_const.isNull() && ti.hasConst(&req_const) {
                                argDeq = true;
                            }
                        }
                        if argDeq {
                            deq_child[0].push(0);
                            deq_child[1].push(1);
                        }
                    }
                    if nk == Kind::ITE
                        || nk == Kind::STRING_REPLACE
                        || nk == Kind::STRING_REPLACE_ALL
                    {
                        deq_child[0].push(1);
                        deq_child[1].push(2);
                    }
                    if nk == Kind::STRING_REPLACE || nk == Kind::STRING_REPLACE_ALL {
                        deq_child[0].push(0);
                        deq_child[1].push(1);
                    }
                    // this code adds simple symmetry breaking predicates of the
                    // form d.i != d.j, for example if we are considering an ITE
                    // constructor, we enforce that d.1 != d.2 since otherwise
                    // the ITE can be simplified.
                    for i in 0..deq_child[0].len() {
                        let c1 = deq_child[0][i];
                        let c2 = deq_child[1][i];
                        let tnc = children[c1].getType(None);
                        // we may only apply this symmetry breaking scheme
                        // (which introduces disequalities) if the types are
                        // infinite.
                        if tnc == children[c2].getType(None) && !self.base.env().isFiniteType(&tnc)
                        {
                            let sym_lem_deq = children[c1].eqNode(&children[c2]).negate();
                            // notice that this symmetry breaking still allows
                            // for
                            //   ite( C, any_constant(x), any_constant(y) )
                            // since any_constant takes a builtin argument.
                            sbp_conj.push(sym_lem_deq);
                        }
                    }

                    // singular arguments (e.g. 0 for mult)
                    // redundant arguments (e.g. 0 for plus, 1 for mult)
                    // right-associativity
                    // simple rewrites
                    // explanation of why not all children of this are constant
                    let mut exp_not_all_const: Vec<Node> = Vec::new();
                    // is the above explanation valid? This is set to false if
                    // one child does not have a constant, hence making the
                    // explanation false.
                    let mut exp_not_all_const_valid = dt_index_nargs > 0;
                    // does the parent have an any constant constructor?
                    let usingAnyConstCons = usingSymCons && (ti.getAnyConstantConsNum() != -1);
                    for j in 0..dt_index_nargs {
                        let nc = &children[j];
                        // if not already solved
                        if children_solved.contains_key(&(j as u32)) {
                            continue;
                        }
                        let tnc = nc.getType(None);
                        let cti = tds.getTypeInfo(&tnc);
                        let anyc_cons_num = cti.getAnyConstantConsNum();
                        let cdt = tnc.getDType();
                        let mut exp_const: Vec<Node> = Vec::new();
                        for k in 0..cdt.getNumConstructors() {
                            let nck = cti.getConsNumKind(k as u32);
                            let mut red = false;
                            let tester = utils::mkTester(nc, k as i32, &cdt);
                            // check if the argument is redundant
                            if k as i32 == anyc_cons_num {
                                exp_const.push(tester.clone());
                            } else if nck != Kind::UNDEFINED_KIND {
                                red = !self.d_ssb.considerArgKind(&tnc, tn, nck, nk, j as i32);
                            } else {
                                let cc = cti.getConsNumConst(k as u32);
                                if !cc.isNull() {
                                    red = !self.d_ssb.considerConst(&tnc, tn, &cc, nk, j as i32);
                                    if usingAnyConstCons {
                                        // we only consider concrete constant
                                        // constructors of children if we have
                                        // the "any constant" constructor
                                        // otherwise, we would disallow
                                        // solutions for grammars like the
                                        // following:
                                        //   A -> B+B
                                        //   B -> 4 | 8 | 100
                                        // where A allows all constants but is
                                        // not using the any constant
                                        // constructor.
                                        exp_const.push(tester.clone());
                                    }
                                } else {
                                    // defined function?
                                }
                            }
                            if red {
                                sbp_conj.push(tester.negate());
                            }
                        }
                        if exp_const.is_empty() {
                            exp_not_all_const_valid = false;
                        } else {
                            let ecn = if exp_const.len() == 1 {
                                exp_const[0].clone()
                            } else {
                                nm.mkNode(Kind::OR, &exp_const)
                            };
                            exp_not_all_const.push(ecn.negate());
                        }
                    }
                    // explicitly handle constants and "any constant"
                    // constructors if this type admits any constant, then at
                    // least one of my children must not be a constant or the
                    // "any constant" constructor
                    if dt.getSygusAllowConst() && exp_not_all_const_valid {
                        Assert!(!exp_not_all_const.is_empty());
                        let expaan = if exp_not_all_const.len() == 1 {
                            exp_not_all_const[0].clone()
                        } else {
                            nm.mkNode(Kind::OR, &exp_not_all_const)
                        };
                        sbp_conj.push(expaan);
                    }
                } else {
                    // defined function?
                }
            } else if depth == 2 {
                // commutative operators
                if TermUtil::isComm(nk, None)
                    && children.len() == 2
                    && children[0].getType(None) == *tn
                    && children[1].getType(None) == *tn
                {
                    // chainable
                    let child11 = nm.mkNode(
                        Kind::APPLY_SELECTOR,
                        (&self.getSelectorInternal(tn, &dc, 1), &children[0]),
                    );
                    AssertEqual!(child11.getType(None), children[1].getType(None));
                    let order_pred_trans = nm.mkNode(
                        Kind::OR,
                        (
                            &utils::mkTester(&children[0], tindex, &dt).negate(),
                            &self.getTermOrderPredicate(&child11, &children[1]),
                        ),
                    );
                    sbp_conj.push(order_pred_trans);
                }
            }
        }

        let mut sb_pred = Node::null();
        if !sbp_conj.is_empty() {
            sb_pred = if sbp_conj.len() == 1 {
                sbp_conj[0].clone()
            } else {
                nm.mkNode(Kind::AND, &sbp_conj)
            };
            sb_pred = nm.mkNode(
                Kind::OR,
                (&utils::mkTester(&n, tindex, &dt).negate(), &sb_pred),
            );
        }
        self.d_simple_sb_pred
            .borrow_mut()
            .entry(e)
            .or_default()
            .entry(tn.clone())
            .or_default()
            .entry(tindex)
            .or_default()
            .entry(optKey)
            .or_default()
            .insert(depth, sb_pred.clone());
        sb_pred
    }

    /// Get free variable
    ///
    /// This returns the free variable of type tn used in the symmetry
    /// breaking lemma templates for that type.
    fn getFreeVar(&self, tn: &TypeNode) -> TNode {
        self.tds().getFreeVar(tn, 0)
    }

    /// register search term
    ///
    /// This function is called when selector chain n of the form
    /// S_1( ... S_m( x ) ... ) is registered to the theory of datatypes,
    /// where tn is the type of n, d indicates the depth of n (the sum of
    /// weights of the selectors S_1...S_m), and topLevel is whether n is a
    /// top-level term (see d_is_top_level). We refer to n as a "search
    /// term".
    ///
    /// The purpose of this function is to notify this class that symmetry
    /// breaking lemmas should be instantiated for n. Any symmetry breaking
    /// lemmas that are active for n (see description of
    /// addSymBreakLemmasFor) are added to lemmas in this call.
    fn registerSearchTerm(&self, tn: &TypeNode, d: u32, n: &Node, _topLevel: bool) {
        // register this term
        let a = self.d_term_to_anchor.borrow().get(n).cloned();
        Assert!(a.as_ref().is_some_and(|a| !a.isNull()));
        let a = a.unwrap_or_default();
        let mut cache = self.d_cache.borrow_mut();
        let sca = cache.entry(a).or_default();
        let terms = sca
            .d_search_terms
            .entry(tn.clone())
            .or_default()
            .entry(d)
            .or_default();
        if !terms.contains(n) {
            terms.push(n.clone());
            // eikon: --sygus-sym-break-lazy is always on (see the header), so
            // cvc5 adds no lemma here
        }
    }

    /// Register search value
    ///
    /// This function is called when a selector chain n has been assigned a
    /// model value nv. This function calls itself recursively so that
    /// extensions of the selector chain n are registered with all the
    /// subterms of nv. For example, if we call this function with:
    ///   n = x, nv = +( 1(), x() )
    /// we make recursive calls with:
    ///   n = x.1, nv = 1() and n = x.2, nv = x()
    ///
    /// a : the anchor of n,
    /// d : the depth of n.
    ///
    /// This function determines if the value nv is equivalent via rewriting
    /// to any previously registered search values for anchor a. If so, we
    /// construct a symmetry breaking lemma template and register it in
    /// d_cache[a]. For example, for grammar:
    ///   A -> A+A | x | 1 | 0
    /// Registering search value d -> x followed by d -> +( x, 0 ) results in
    /// the construction of the symmetry breaking lemma template:
    ///   ~is_+( z ) V ~is_x( z.1 ) V ~is_0( z.2 )
    /// which is registered in d_cache[a].d_sbLemmas[A][2].
    /// The symmetry breaking lemmas are then added to lemmas for all active
    /// search terms of the form:
    ///   S_1( ... S_m( x ) ... )
    /// whose depth is d where d+2 is less than the current search size.
    ///
    /// isVarAgnostic : if this flag is true, the enumerator will only
    /// generate values whose variables are in canonical order (for example,
    /// only x1-x2 and not x2-x1 will be generated, assuming x1 and x2 are in
    /// the same "subclass", see getSubclassForVar).
    ///
    /// doSym : whether to do symmetry breaking for nv. This is false when we
    /// are only obtaining the skeleton of a value.
    ///
    /// This function returns null if it registered a symmetry breaking lemma
    /// template for a, otherwise it returns nv, or the reconstruction of nv
    /// from its children if any child was replaced.
    #[allow(clippy::only_used_in_recursion)]
    fn registerSearchValue(
        &self,
        a: &Node,
        n: &Node,
        nv: &Node,
        d: u32,
        isVarAgnostic: bool,
        doSym: bool,
    ) -> Node {
        AssertEqual!(n.getType(None), nv.getType(None));
        let tn = n.getType(None);
        if !tn.isDatatype() {
            // don't register non-datatype terms, instead we return the
            // selector chain n.
            return n.clone();
        }
        let dt = tn.getDType();
        if !dt.isSygus() {
            // don't register non-sygus-datatype terms
            return n.clone();
        }
        Assert!(nv.getKind() == Kind::APPLY_CONSTRUCTOR);
        let nm = self.base.nodeManager();
        let mut nv = nv.clone();
        // we call the body of this function in a bottom-up fashion
        // this ensures that the "abstraction" of the model value is available
        if nv.getNumChildren() > 0 {
            let cindex = utils::indexOf(&nv.getOperator());
            let dc = dt.index(cindex);
            let mut rcons_children: Vec<Node> = vec![nv.getOperator()];
            let mut childrenChanged = false;
            for i in 0..nv.getNumChildren() {
                let sel = nm.mkNode(
                    Kind::APPLY_SELECTOR,
                    (&self.getSelectorInternal(&tn, &dc, i), n),
                );
                let nvi = Node::from(&nv[i]);
                let nvc = self.registerSearchValue(
                    a,
                    &sel,
                    &nvi,
                    d + 1,
                    isVarAgnostic,
                    doSym && (!isVarAgnostic || i == 0),
                );
                if nvc.isNull() {
                    return Node::null();
                }
                childrenChanged = childrenChanged || nvc != nvi;
                rcons_children.push(nvc);
            }
            // reconstruct the value, which may be a skeleton
            if childrenChanged {
                nv = nm.mkNode(Kind::APPLY_CONSTRUCTOR, &rcons_children);
            }
        }
        if !doSym {
            return nv;
        }
        let tds = self.tds();
        let mut var_count: BTreeMap<TypeNode, usize> = BTreeMap::new();
        let cnv = tds.canonizeBuiltin(&nv, Some(&mut var_count));
        // must do this for all nodes, regardless of top-level
        let isNew = self
            .d_cache
            .borrow_mut()
            .entry(a.clone())
            .or_default()
            .d_search_val_proc
            .insert(cnv.clone());
        if isNew {
            // get the root (for PBE symmetry breaking)
            Assert!(self.d_anchor_to_conj.borrow().contains_key(a));
            let aconj: Option<Rc<SynthConjecture>> = self
                .d_anchor_to_conj
                .borrow()
                .get(a)
                .cloned()
                .flatten()
                .and_then(|c| c.upgrade());
            let bv = tds.sygusToBuiltin(&cnv, &tn);
            let bvr = tds.rewriteNode(&bv);
            let mut sz = getSygusTermSize(&nv);
            let mut bad_val_bvr = Node::null();
            {
                let mut cache = self.d_cache.borrow_mut();
                let sca = cache.entry(a.clone()).or_default();
                let scasv = sca.d_search_val.entry(tn.clone()).or_default();
                if !scasv.contains_key(&bvr) {
                    // Is it equivalent under examples?
                    let mut bvr_equiv = Node::null();
                    if let Some(aconj) = &aconj
                        && self.base.options().borrow().datatypes().sygusSymBreakPbe
                    {
                        // If the enumerator has examples, see if it is
                        // equivalent up to its examples with a previous
                        // term.
                        if let Some(eec) = aconj.getExampleEvalCache(a) {
                            bvr_equiv = eec.addSearchVal(&tn, &bvr);
                        }
                    }
                    if !bvr_equiv.isNull() && bvr_equiv != bvr {
                        Assert!(scasv.contains_key(&bvr_equiv));
                        bad_val_bvr = bvr_equiv;
                    }
                    // store rewritten values, regardless of whether it will
                    // be considered
                    scasv.insert(bvr.clone(), nv.clone());
                    sca.d_search_val_sz
                        .entry(tn.clone())
                        .or_default()
                        .insert(bvr.clone(), sz);
                } else {
                    bad_val_bvr = bvr.clone();
                }
            }

            if !bad_val_bvr.isNull() {
                let mut bad_val = nv.clone();
                let doFlip;
                let bad_val_o;
                {
                    let mut cache = self.d_cache.borrow_mut();
                    let sca = cache.entry(a.clone()).or_default();
                    let scasv = sca.d_search_val.entry(tn.clone()).or_default();
                    let mut bvo = scasv.entry(bad_val_bvr.clone()).or_default().clone();
                    let scasvs = sca.d_search_val_sz.entry(tn.clone()).or_default();
                    Assert!(scasvs.contains_key(&bad_val_bvr));
                    let prev_sz = *scasvs.entry(bad_val_bvr.clone()).or_insert(0);
                    doFlip = prev_sz > sz;
                    if doFlip {
                        // swap : the excluded value is the previous
                        scasvs.insert(bad_val_bvr.clone(), sz);
                        bad_val = sca
                            .d_search_val
                            .entry(tn.clone())
                            .or_default()
                            .entry(bad_val_bvr.clone())
                            .or_default()
                            .clone();
                        bvo = nv.clone();
                        sz = prev_sz;
                    }
                    bad_val_o = bvo;
                }
                Assert!(getSygusTermSize(&bad_val) == sz);

                // generalize the explanation for why the analog of bad_val
                // is equivalent to bvr
                let mut eset = EquivSygusInvarianceTest::new(self.base.env().getRewriter());
                eset.init(&tds, aconj.as_ref(), a, &bvr);

                self.registerSymBreakLemmaForValue(
                    a,
                    &bad_val,
                    &mut eset,
                    &bad_val_o,
                    &mut var_count,
                );

                // other generalization criteria go here

                // If the exclusion was flipped, we are excluding a previous
                // value instead of the current one. Hence, the current value
                // is a legal value that we will consider.
                if !doFlip {
                    return Node::null();
                }
            }
        }
        nv
    }

    /// Register symmetry breaking lemma for value
    ///
    /// This function adds a symmetry breaking lemma template for selector
    /// chains with anchor a, that effectively states that val should never
    /// be a subterm of any value for a.
    ///
    /// et : an "invariance test" (see sygus/sygus_invariance.h) which states
    /// a criterion that val meets, which is the reason for its exclusion.
    /// This is used for generalizing the symmetry breaking lemma template.
    /// valr : if non-null, this states a value that should *not* be excluded
    /// by the symmetry breaking lemma template, which is a restriction to
    /// the above generalization.
    ///
    /// This function may add instances of the symmetry breaking template for
    /// existing search terms, which are added to lemmas.
    fn registerSymBreakLemmaForValue(
        &self,
        a: &Node,
        val: &Node,
        et: &mut dyn SygusInvarianceTest,
        valr: &Node,
        var_count: &mut BTreeMap<TypeNode, usize>,
    ) {
        let tn = val.getType(None);
        let x = Node::from(&self.getFreeVar(&tn));
        let mut sz = getSygusTermSize(val);
        let mut exp: Vec<Node> = Vec::new();
        self.tds()
            .getExplain()
            .getExplanationFor_vnr(&x, val, &mut exp, et, valr, var_count, &mut sz);
        let lem = if exp.len() == 1 {
            exp[0].clone()
        } else {
            self.base.nodeManager().mkNode(Kind::AND, &exp)
        };
        let lem = lem.negate();
        self.registerSymBreakLemma(&tn, &lem, sz, a);
    }

    /// Register symmetry breaking lemma
    ///
    /// This function adds the symmetry breaking lemma template lem for terms
    /// of type tn with anchor a. This is added to d_cache[a].d_sbLemmas[tn][sz].
    ///
    /// The lemma is also instantiated for active search terms of the given
    /// type, for the depths at which it applies, and sent out.
    fn registerSymBreakLemma(&self, tn: &TypeNode, lem: &Node, sz: u32, a: &Node) {
        // lem holds for all terms of type tn, and is applicable to terms of
        // size sz
        Assert!(!a.isNull());
        self.d_cache
            .borrow_mut()
            .entry(a.clone())
            .or_default()
            .d_sbLemmas
            .entry(tn.clone())
            .or_default()
            .entry(u64::from(sz))
            .or_default()
            .push(lem.clone());
        let x = self.getFreeVar(tn);
        let csz = self.getSearchSizeForAnchor(a);
        let max_depth = csz as i32 - sz as i32;
        let nm = self.base.nodeManager();
        for d in 0..=max_depth {
            let terms: Option<Vec<Node>> = self
                .d_cache
                .borrow_mut()
                .entry(a.clone())
                .or_default()
                .d_search_terms
                .entry(tn.clone())
                .or_default()
                .get(&(d as u32))
                .cloned();
            if let Some(terms) = terms {
                for t in &terms {
                    // eikon: --sygus-sym-break-lazy is always on (see the
                    // header)
                    if self.d_active_terms.contains(t) {
                        let mut slem = lem.substitute(&x, t, None);
                        let rlv = self.getRelevancyCondition(t);
                        if !rlv.isNull() {
                            slem = nm.mkNode(Kind::OR, (&rlv, &slem));
                        }
                        self.im()
                            .lemma(&slem, InferenceId::DATATYPES_SYGUS_SYM_BREAK, None);
                    }
                }
            }
        }
    }

    /// Add symmetry breaking lemmas for term
    ///
    /// Same as `addSymBreakLemmasFor_anchor`, with the anchor of t.
    fn addSymBreakLemmasFor(&self, tn: &TypeNode, t: &Node, d: u32) {
        let a = self.d_term_to_anchor.borrow().get(t).cloned();
        Assert!(a.is_some());
        let a = a.unwrap_or_default();
        self.addSymBreakLemmasFor_anchor(tn, t, d, &a);
    }

    /// Add symmetry breaking lemmas for term
    ///
    /// Adds all active symmetry breaking lemmas for selector chain t to
    /// lemmas. A symmetry breaking lemma L is active for t based on three
    /// factors:
    /// (1) the current search size sz(a) for its anchor a,
    /// (2) the depth d of term t (see d_term_to_depth),
    /// (3) the size sz(L) of the symmetry breaking lemma L.
    /// In particular, L is active if sz(L) <= sz(a) - d. In other words, a
    /// symmetry breaking lemma is active if it is intended to block terms of
    /// size sz(L), and the maximum size that t can take in the current search,
    /// sz(a)-d, is greater than or equal to this value.
    ///
    /// tn : the type of term t,
    /// a : the anchor of term t,
    /// d : the depth of term t.
    fn addSymBreakLemmasFor_anchor(&self, tn: &TypeNode, t: &Node, d: u32, a: &Node) {
        Assert!(t.getType(None) == *tn);
        Assert!(!a.isNull());
        let its: Option<Vec<(u64, Vec<Node>)>> = self
            .d_cache
            .borrow_mut()
            .entry(a.clone())
            .or_default()
            .d_sbLemmas
            .get(tn)
            .map(|m| m.iter().map(|(k, v)| (*k, v.clone())).collect());
        let rlv = self.getRelevancyCondition(t);
        let nm = self.base.nodeManager();
        if let Some(its) = its {
            let x = self.getFreeVar(tn);
            // get symmetry breaking lemmas for this term
            let csz = self.getSearchSizeForAnchor(a);
            let max_sz: u64 = if d > csz { 0 } else { u64::from(csz - d) };
            let mut cache: HashMap<TNode, TNode> = HashMap::default();
            for (sz, lems) in &its {
                if *sz <= max_sz {
                    for lem in lems {
                        let mut slem = lem.substitute(&x, t, Some(&mut cache));
                        // add the relevancy condition for t
                        if !rlv.isNull() {
                            slem = nm.mkNode(Kind::OR, (&rlv, &slem));
                        }
                        self.im()
                            .lemma(&slem, InferenceId::DATATYPES_SYGUS_SYM_BREAK, None);
                    }
                }
            }
        }
    }

    /// Pre-register term n
    ///
    /// This is called when n is pre-registered with the theory of datatypes.
    /// If n is a sygus enumerator, then we may add lemmas to lemmas that are
    /// used to enforce fairness regarding the size of n.
    pub fn preRegisterTerm(&self, n: &TNode) {
        if n.isVar() {
            self.registerSizeTerm(&Node::from(n));
        }
    }

    /// register size term
    ///
    /// This is called when e is an enumerator, i.e. a term of sygus type
    /// registered with the sygus term database as an enumerator (see
    /// `TermDbSygus::registerEnumerator`). It registers e's measure term,
    /// its decision strategies, and the lemmas that bound its size.
    fn registerSizeTerm(&self, e: &Node) {
        if self.d_register_st.borrow().contains_key(e) {
            // already registered
            return;
        }
        let etn = e.getType(None);
        if !etn.isDatatype() {
            // not a datatype term
            self.d_register_st.borrow_mut().insert(e.clone(), false);
            return;
        }
        let dt = etn.getDType();
        if !dt.isSygus() {
            // not a sygus datatype term
            self.d_register_st.borrow_mut().insert(e.clone(), false);
            return;
        }
        let tds = self.tds();
        if !tds.isEnumerator(e) {
            // not sure if it is a size term or not (may be registered later?)
            return;
        }
        self.d_register_st.borrow_mut().insert(e.clone(), true);
        let ag = tds.getActiveGuardForEnumerator(e);
        if !ag.isNull() {
            // eikon: cvc5 records ag in d_anchor_to_active_guard, which
            // nothing reads (see the header)
            let ds = {
                let mut strats = self.d_anchor_to_ag_strategy.borrow_mut();
                strats
                    .entry(e.clone())
                    .or_insert_with(|| {
                        let state = self.d_state.get();
                        Rc::new(DecisionStrategySingleton::new(
                            &self.base.env(),
                            "sygus_enum_active",
                            &ag,
                            state.getValuation(),
                        )) as Rc<dyn DecisionStrategy>
                    })
                    .clone()
            };
            self.im()
                .getDecisionManager()
                .expect("a decision manager")
                .registerStrategy(StrategyId::STRAT_DT_SYGUS_ENUM_ACTIVE, &ds, None);
        }
        let m = if !ag.isNull() {
            // if it has an active guard (it is an enumerator), use itself as
            // measure term. This will enforce fairness on it independently.
            e.clone()
        } else {
            // otherwise we enforce fairness in a unified way for all
            if self.d_generic_measure_term.borrow().isNull() {
                // choose e as master for all future terms
                *self.d_generic_measure_term.borrow_mut() = e.clone();
            }
            self.d_generic_measure_term.borrow().clone()
        };
        self.registerMeasureTerm(&m);
        // eikon: cvc5 adds e to the strategy's d_anchors, which nothing reads
        // (see the header)
        self.d_anchor_to_measure_term
            .borrow_mut()
            .insert(e.clone(), m.clone());
        let nm = self.base.nodeManager();
        if self.base.options().borrow().datatypes().sygusFair == SygusFairMode::DT_SIZE {
            // update constraints on the measure term
            // eikon: --sygus-fair-max is always on (see the header)
            let ds = nm.mkNode(Kind::DT_SIZE, e.clone());
            let szinfo = self.d_szinfo.borrow().get(&m).cloned();
            Assert!(szinfo.is_some());
            if let Some(szinfo) = szinfo {
                let slem = nm.mkNode(Kind::LEQ, (&ds, &szinfo.getOrMkMeasureValue()));
                self.im()
                    .lemma(&slem, InferenceId::DATATYPES_SYGUS_MT_BOUND, None);
            }
        }
        if tds.isVariableAgnosticEnumerator(e) {
            // if it is variable agnostic, enforce top-level constraint that
            // says no variables occur pre-traversal at top-level
            let varList = dt.getSygusVarList();
            let mut constraints: Vec<Node> = Vec::new();
            let eti = tds.getTypeInfo(&etn);
            for v in varList.begin() {
                let v = Node::from(v);
                let sc = eti.getSubclassForVar(&v);
                // no symmetry breaking occurs for variables in singleton
                // subclasses
                if eti.getNumSubclassVars(sc) > 1 {
                    let preRootOp = self.getTraversalPredicate(&etn, &v, true);
                    let preRoot = nm.mkNode(Kind::APPLY_UF, (&preRootOp, e));
                    constraints.push(preRoot.negate());
                }
            }
            if !constraints.is_empty() {
                let preNoVar = if constraints.len() == 1 {
                    constraints[0].clone()
                } else {
                    nm.mkNode(Kind::AND, &constraints)
                };
                let preNoVarProc = self.eliminateTraversalPredicates(&preNoVar);
                self.im().lemma(
                    &preNoVarProc,
                    InferenceId::DATATYPES_SYGUS_VAR_AGNOSTIC,
                    None,
                );
            }
        }
    }

    /// register measure term m, which may be a skolem or the generic measure
    /// term; makes its size decision strategy.
    fn registerMeasureTerm(&self, m: &Node) {
        if self.d_szinfo.borrow().contains_key(m) {
            return;
        }
        let state = self.d_state.get();
        let s = Rc::new(SygusSizeDecisionStrategy::new(
            &self.base.env(),
            &self.d_im,
            m,
            &*state,
        ));
        self.d_szinfo.borrow_mut().insert(m.clone(), s.clone());
        // register this as a decision strategy
        let ds: Rc<dyn DecisionStrategy> = s;
        self.im()
            .getDecisionManager()
            .expect("a decision manager")
            .registerStrategy(StrategyId::STRAT_DT_SYGUS_ENUM_SIZE, &ds, None);
    }

    /// notify the search size for m is s, which increments the current
    /// search size of m up to s.
    fn notifySearchSize(&self, m: &Node, s: u64) {
        let its = self.d_szinfo.borrow().get(m).cloned();
        Assert!(its.is_some());
        let Some(its) = its else { return };
        // eikon: cvc5's map is keyed by unsigned
        let key = s as u32;
        if !its.d_search_size.borrow().contains_key(&key) {
            its.d_search_size.borrow_mut().insert(key, true);
            Assert!(s >= u64::from(its.d_curr_search_size.get()));
            while s > u64::from(its.d_curr_search_size.get()) {
                self.incrementCurrentSearchSize(m);
            }
        }
    }

    /// Get the current search size for anchor a.
    fn getSearchSizeForAnchor(&self, a: &Node) -> u32 {
        let m = self.d_anchor_to_measure_term.borrow().get(a).cloned();
        Assert!(m.is_some());
        self.getSearchSizeForMeasureTerm(&m.unwrap_or_default())
    }

    /// Get the current search size for measure term m.
    fn getSearchSizeForMeasureTerm(&self, m: &Node) -> u32 {
        let its = self.d_szinfo.borrow().get(m).cloned();
        Assert!(its.is_some());
        its.map_or(0, |s| s.d_curr_search_size.get())
    }

    /// increment the current search size for measure term m, and add the
    /// symmetry breaking lemmas that this makes active.
    fn incrementCurrentSearchSize(&self, m: &Node) {
        let itsz = self.d_szinfo.borrow().get(m).cloned();
        Assert!(itsz.is_some());
        let Some(itsz) = itsz else { return };
        itsz.d_curr_search_size
            .set(itsz.d_curr_search_size.get() + 1);
        let nm = self.base.nodeManager();
        let anchors: Vec<Node> = self.d_cache.borrow().keys().cloned().collect();
        for a in &anchors {
            // check whether a is bounded by m
            Assert!(self.d_anchor_to_measure_term.borrow().contains_key(a));
            let am = self
                .d_anchor_to_measure_term
                .borrow_mut()
                .entry(a.clone())
                .or_default()
                .clone();
            if am == *m {
                #[allow(clippy::type_complexity)]
                let sbls: Vec<(TypeNode, Vec<(u64, Vec<Node>)>)> = self
                    .d_cache
                    .borrow()
                    .get(a)
                    .map(|sca| {
                        sca.d_sbLemmas
                            .iter()
                            .map(|(tn, m)| {
                                (tn.clone(), m.iter().map(|(k, v)| (*k, v.clone())).collect())
                            })
                            .collect()
                    })
                    .unwrap_or_default();
                for (tn, ss) in &sbls {
                    let x = self.getFreeVar(tn);
                    for (sz, lems) in ss {
                        let new_depth = itsz.d_curr_search_size.get() as i64 - *sz as i64;
                        let terms: Option<Vec<Node>> = {
                            let mut cache = self.d_cache.borrow_mut();
                            let st = cache
                                .entry(a.clone())
                                .or_default()
                                .d_search_terms
                                .entry(tn.clone())
                                .or_default();
                            // eikon: cvc5 looks up the int in a map keyed by
                            // unsigned, where a negative depth is not found
                            u32::try_from(new_depth)
                                .ok()
                                .and_then(|d| st.get(&d).cloned())
                        };
                        if let Some(terms) = terms {
                            for t in &terms {
                                // eikon: --sygus-sym-break-lazy is always on
                                // (see the header)
                                if self.d_active_terms.contains(t) && !lems.is_empty() {
                                    let rlv = self.getRelevancyCondition(t);
                                    let mut cache: HashMap<TNode, TNode> = HashMap::default();
                                    for lem in lems {
                                        let mut slem = lem.substitute(&x, t, Some(&mut cache));
                                        if !rlv.isNull() {
                                            slem = nm.mkNode(Kind::OR, (&rlv, &slem));
                                        }
                                        self.im().lemma(
                                            &slem,
                                            InferenceId::DATATYPES_SYGUS_SYM_BREAK,
                                            None,
                                        );
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    /// Check produced models.
    ///
    /// This function is called during the LAST_CALL effort check, after the
    /// theory model has been built. It registers the model values of the
    /// enumerators, which may add symmetry breaking lemmas, and marks with
    /// `SygusSymBreakOkAttribute` the enumerators whose values were not
    /// excluded.
    pub fn check(&self) {
        let im = self.im();
        let tds = self.tds();
        // reset the count of lemmas sent
        im.reset();

        // check for externally registered symmetry breaking lemmas
        let mut anchors: Vec<Node> = Vec::new();
        if tds.hasSymBreakLemmas(&mut anchors) {
            for a in &anchors {
                // is this a registered enumerator?
                let reg = self.d_register_st.borrow().get(a).copied();
                if let Some(reg) = reg {
                    // symmetry breaking lemmas should only be for enumerators
                    Assert!(reg);
                    // If this is a non-basic enumerator, process its symmetry
                    // breaking clauses. Since this class is not responsible
                    // for basic enumerators, their symmetry breaking clauses
                    // are ignored.
                    if !tds.isBasicEnumerator(a) {
                        let mut sbl: Vec<Node> = Vec::new();
                        tds.getSymBreakLemmas(a, &mut sbl);
                        for lem in &sbl {
                            if tds.isSymBreakLemmaTemplate(lem) {
                                // register the lemma template
                                let tn = tds.getTypeForSymBreakLemma(lem);
                                let sz = tds.getSizeForSymBreakLemma(lem);
                                self.registerSymBreakLemma(&tn, lem, sz, a);
                            } else {
                                // it is a normal lemma
                                im.lemma(lem, InferenceId::DATATYPES_SYGUS_ENUM_SYM_BREAK, None);
                            }
                        }
                        tds.clearSymBreakLemmas(a);
                    }
                }
            }
            if im.hasSentLemma() {
                return;
            }
        }

        // register search values, add symmetry breaking lemmas if applicable
        let mut es: Vec<Node> = Vec::new();
        tds.getEnumerators(&mut es);
        let mut needsRecheck = false;
        let (sygusFair, sygusRewriter) = {
            let opts = self.base.options();
            let opts = opts.borrow();
            (opts.datatypes().sygusFair, opts.datatypes().sygusRewriter)
        };
        // for each enumerator registered to d_tds
        for prog in &es {
            if !self.d_register_st.borrow().contains_key(prog) {
                // not yet registered, do so now
                self.registerSizeTerm(prog);
                needsRecheck = true;
            } else {
                Assert!(prog.getType(None).isDatatype());
                let state = self.d_state.get();
                let model = state.getValuation().getModel().expect("a model");
                let progv = model.getValue(prog);
                // first check that the value progv for prog is what we
                // expected
                let mut isExc = true;
                if self.checkValue(prog, &progv, 0) {
                    isExc = false;
                    // debugging : ensure fairness was properly handled
                    if sygusFair == SygusFairMode::DT_SIZE {
                        let nm = self.base.nodeManager();
                        let prog_sz = nm.mkNode(Kind::DT_SIZE, prog.clone());
                        let prog_szv = model.getValue(&prog_sz);
                        let _progv_sz = nm.mkNode(Kind::DT_SIZE, progv.clone());
                        AlwaysAssert!(
                            prog_szv
                                .getConst::<Rational>()
                                .getNumerator()
                                .toUnsignedInt()
                                <= self.getSearchSizeForAnchor(prog)
                        );
                    }

                    // register the search value ( prog -> progv ), this may
                    // invoke symmetry breaking
                    if !isExc && sygusRewriter != SygusRewriterMode::NONE {
                        let isVarAgnostic = tds.isVariableAgnosticEnumerator(prog);
                        // check that it is unique up to theory-specific
                        // rewriting and conjecture-specific symmetry breaking.
                        let rsv =
                            self.registerSearchValue(prog, prog, &progv, 0, isVarAgnostic, true);
                        if rsv.isNull() {
                            isExc = true;
                        }
                    }
                }
                prog.setAttribute(SygusSymBreakOkAttribute, !isExc);
            }
        }
        if needsRecheck {
            self.check();
        }
    }

    /// Check value
    ///
    /// This is called when we have a model assignment vn for n, where n is
    /// a selector chain applied to an enumerator (a search term). This
    /// function ensures that testers have been asserted for each subterm of
    /// vn. This is critical for ensuring that the proper steps have been
    /// taken by this class regarding whether or not vn is a legal value for
    /// n (not greater than the current search size and not a value that can
    /// be blocked by symmetry breaking).
    ///
    /// For example, if vn = +( x(), x() ), then we ensure that the testers
    ///   is-+( n ), is-x( n.1 ), is-x( n.2 )
    /// have been asserted to this class. If a tester is not asserted for
    /// some relevant selector chain S( n ) of n, then we add a lemma L for
    /// that selector chain to lemmas, where L is the "splitting lemma" for
    /// S( n ), that states that the top symbol of S( n ) must be one of the
    /// constructors of its type.
    ///
    /// Notice that this function is a sanity check. Typically, it should be
    /// the case that testers are asserted for all subterms of vn, and hence
    /// this method should not ever add anything to lemmas. However, due to
    /// its importance, we check this regardless.
    fn checkValue(&self, n: &Node, vn: &Node, _ind: i32) -> bool {
        if vn.getKind() != Kind::APPLY_CONSTRUCTOR {
            // all datatype terms should be constant here
            Assert!(!vn.getType(None).isDatatype());
            return true;
        }
        let nm = self.base.nodeManager();
        let tn = n.getType(None);
        let dt = tn.getDType();

        // ensure that the expected size bound is met
        let cindex = utils::indexOf(&vn.getOperator());
        let tst = utils::mkTester(n, cindex as i32, &dt);
        let ee = self
            .d_state
            .get()
            .getEqualityEngine()
            .expect("an equality engine");
        let hastst = ee.hasTerm(&tst);
        // eikon: cvc5 tests `!hastst || tstrep != d_true` around this, for
        // a trace only
        if !hastst {
            // This should not happen generally, it is caused by a sygus term
            // not being assigned a tester.
            let split = utils::mkSplit(n, &dt);
            Assert!(!split.isNull());
            self.im()
                .lemma(&split, InferenceId::DATATYPES_SYGUS_VALUE_CORRECTION, None);
            return false;
        }
        let dc = dt.index(cindex);
        for i in 0..vn.getNumChildren() {
            let sel = nm.mkNode(
                Kind::APPLY_SELECTOR,
                (&self.getSelectorInternal(&tn, &dc, i), n),
            );
            if !self.checkValue(&sel, &Node::from(&vn[i]), _ind + 1) {
                return false;
            }
        }
        true
    }

    /// Get the selector for the index^th argument of constructor dc of
    /// datatype type dtt, shared or not depending on the options.
    fn getSelectorInternal(&self, dtt: &TypeNode, dc: &DTypeConstructor, index: usize) -> Node {
        let shareSel = self.base.options().borrow().datatypes().dtSharedSelectors;
        utils::getSelector(dtt, dc, index, shareSel)
    }
}

impl SygusSizeDecisionStrategy {
    pub fn new(env: &Rc<Env>, im: &Weak<InferenceManager>, t: &Node, s: &dyn TheoryState) -> Self {
        Self {
            base: DecisionStrategyFmf_data::new(env, s.getValuation()),
            d_this: t.clone(),
            d_search_size: RefCell::new(BTreeMap::new()),
            d_curr_search_size: Cell::new(0),
            d_im: im.clone(),
            d_measure_value: RefCell::new(Node::null()),
        }
    }

    /// get or make the measure value
    ///
    /// The measure value is an integer variable v that is a (symbolic)
    /// integer value that is constrained to be less than or equal to the
    /// current search size. For example, if we are using the fairness
    /// strategy SYGUS_FAIR_DT_SIZE (see options/datatype_options.h), then we
    /// constrain: (DT_SYGUS_MEASURE_TERM n) <= measure_value for all active
    /// enumerators n.
    pub fn getOrMkMeasureValue(&self) -> Node {
        if self.d_measure_value.borrow().isNull() {
            let nm = self.base.base.nodeManager();
            let mv = NodeManager::mkDummySkolem("mt", &nm.integerType(), None);
            *self.d_measure_value.borrow_mut() = mv.clone();
            let mtlem = nm.mkNode(Kind::GEQ, (&mv, &nm.mkConstInt(&Rational::from(0))));
            self.d_im
                .get()
                .lemma(&mtlem, InferenceId::DATATYPES_SYGUS_MT_POS, None);
        }
        self.d_measure_value.borrow().clone()
    }
}

impl DecisionStrategy for SygusSizeDecisionStrategy {
    fn initialize(&self) {
        DecisionStrategyFmf_initialize(self);
    }

    fn getNextDecisionRequest(&self) -> Node {
        DecisionStrategyFmf_getNextDecisionRequest(self)
    }

    /// identify
    fn identify(&self) -> String {
        String::from("sygus_enum_size")
    }
}

impl DecisionStrategyFmf for SygusSizeDecisionStrategy {
    fn DecisionStrategyFmf_data(&self) -> &DecisionStrategyFmf_data {
        &self.base
    }

    /// Returns the s^th literal in this sequence, which is a literal
    /// (DT_SYGUS_BOUND m s), where m is the measure term.
    fn mkLiteral(&self, s: u32) -> Node {
        let (sygusFair, sygusAbortSize) = {
            let opts = self.base.base.options();
            let opts = opts.borrow();
            (opts.datatypes().sygusFair, opts.datatypes().sygusAbortSize)
        };
        if sygusFair == SygusFairMode::NONE {
            return Node::null();
        }
        if sygusAbortSize != -1 && i64::from(s) > sygusAbortSize {
            throw!(LogicException::new(format!(
                "Maximum term size ({}) for enumerative SyGuS exceeded.",
                sygusAbortSize
            )));
        }
        Assert!(!self.d_this.isNull());
        let nm = self.base.base.nodeManager();
        nm.mkNode(
            Kind::DT_SYGUS_BOUND,
            (&self.d_this, &nm.mkConstInt(&Rational::from(s))),
        )
    }
}
