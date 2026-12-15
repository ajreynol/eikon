//! Port of src/theory/quantifiers/fmf/bounded_integers.{h,cpp}.
//!
//! This class manages integer bounds for quantifiers.
//!
//! eikon: BoundedIntegers is a QuantifiersModule, so it implements that
//! trait, holding `QuantifiersModule_data` as `base` (docs/porting.md,
//! "Inheritance and virtual methods"); its maps are in `RefCell`s. Its
//! decision heuristics are in `Rc`s, as the decision manager keeps `Weak`s
//! to them. Reading a map with `operator[]`, which inserts an empty entry,
//! is a lookup that inserts nothing where nothing iterates over the map or
//! looks the entry up.
//!
//! Set cardinality: eikon has no `set.card`. Where cvc5 makes `(set.card S)`
//! the range of a variable bounded by a membership in `S`, eikon keeps `S`
//! as the range, and the decision heuristic is told that its range is a set
//! (docs/cvc5-changes.md, "Bounded integers build `set.card` in safe mode").
//! Where the set depends on other quantified variables, cvc5 bounds its
//! cardinality by a new term `bir` and asserts, for each instance of the
//! set, that its cardinality is at most `bir`, which stops the safe build;
//! eikon makes no `bir`, no strategy and no lemma for such a set, and
//! enumerates its instances' values in the model as cvc5 does. The lemma
//! only keeps the sets of the model small.
//!
//! Left out, for an option that safe mode leaves at its default:
//! `--fmf-bound-lazy` (expert; cvc5 never sets it), so only a set range has
//! a proxy that is not itself. Left out, as nothing reaches them
//! (docs/cvc5-changes.md, "Code that nothing reaches"): `d_setm_choice`,
//! which nothing uses, and `d_bound_quants`, which nothing reads.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::context::cdhashmap::CDHashMap;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm as expr;
use crate::expr::node_manager::NodeManager;
use crate::smt::env::Env;
use crate::theory::arith::arith_msum::ArithMSum;
use crate::theory::datatypes::theory_datatypes_utils as datatypes_utils;
use crate::theory::decision_manager::StrategyId;
use crate::theory::decision_strategy::{
    DecisionStrategy, DecisionStrategyFmf, DecisionStrategyFmf_data,
    DecisionStrategyFmf_getNextDecisionRequest, DecisionStrategyFmf_initialize,
};
use crate::theory::inference_id::InferenceId;
use crate::theory::inference_manager_buffered::InferenceManagerBuffered;
use crate::theory::quantifiers::quant_bound_inference::BoundVarType::{self, *};
use crate::theory::quantifiers::quant_module::{
    QEFFORT_STANDARD, QEffort, QuantifiersModule, QuantifiersModule_data,
};
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_registry::QuantifiersRegistry;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::quantifiers::term_util::TermUtil;
use crate::theory::rep_set_iterator::RepSetIterator;
use crate::theory::sets::normal_form::NormalForm;
use crate::theory::theory::{EFFORT_LAST_CALL, Effort};
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::theory::theory_state::TheoryState;
use crate::theory::valuation::Valuation;
use crate::util::rational::Rational;
use crate::{Assert, attribute};

/// Attribute set to 1 for literals that comprise the bounds of a quantified
/// formula. For example, for:
///   forall x. ( 0 <= x ^ x <= n ) => P( x )
/// the literals 0 <= x and x <= n are marked 1.
pub struct BoundIntLitAttributeId;
attribute!(pub BoundIntLitAttribute = Attribute<BoundIntLitAttributeId, u64>);

/// eikon: `std::map<Node, std::map<Node, T>>`, the shape of most maps here.
type NodeMap2<T> = BTreeMap<Node, BTreeMap<Node, T>>;

/// eikon: `m[q][v]`, read without inserting (see the header).
fn get2<T: Clone + Default>(m: &RefCell<NodeMap2<T>>, q: &Node, v: &Node) -> T {
    m.borrow()
        .get(q)
        .and_then(|mq| mq.get(v))
        .cloned()
        .unwrap_or_default()
}

/// eikon: `m[q].find(v) != m[q].end()`.
fn has2<T>(m: &RefCell<NodeMap2<T>>, q: &Node, v: &Node) -> bool {
    m.borrow().get(q).is_some_and(|mq| mq.contains_key(v))
}

/// eikon: `m[q][v] = t`.
fn set2<T>(m: &RefCell<NodeMap2<T>>, q: &Node, v: &Node, t: T) {
    m.borrow_mut()
        .entry(q.clone())
        .or_default()
        .insert(v.clone(), t);
}

pub struct BoundedIntegers {
    base: QuantifiersModule_data,
    /// The bound type for each quantified formula, variable pair
    d_bound_type: RefCell<NodeMap2<BoundVarType>>,
    /// The ordered list of variables that are finitely bound, for each quantified
    /// formulas. Variables that occur later in this list may depend on having
    /// finite bounds for variables earlier in this list.
    d_set: RefCell<BTreeMap<Node, Vec<Node>>>,
    d_set_nums: RefCell<NodeMap2<i32>>,
    d_range: RefCell<NodeMap2<Node>>,
    d_nground_range: RefCell<NodeMap2<Node>>,
    // integer lower/upper bounds
    d_bounds: [RefCell<NodeMap2<Node>>; 2],
    // set membership range
    d_setm_range: RefCell<NodeMap2<Node>>,
    d_setm_range_lit: RefCell<NodeMap2<Node>>,
    // fixed finite set range
    d_fixed_set_gr_range: RefCell<NodeMap2<Vec<Node>>>,
    d_fixed_set_ngr_range: RefCell<NodeMap2<Vec<Node>>>,
    // information for minimizing ranges
    d_ranges: RefCell<Vec<Node>>,
    /// Decision heuristics for each integer range
    d_rms: RefCell<BTreeMap<Node, Rc<IntRangeDecisionHeuristic>>>,
    d_bnd_it: RefCell<NodeMap2<BoundInstTrie>>,
}

/// This decision strategy is used for minimizing the value of an integer
/// arithmetic term t. It decides positively on literals of the form
/// t < 0, t <= 0, t <= 1, t <=2, and so on.
pub struct IntRangeDecisionHeuristic {
    base: DecisionStrategyFmf_data,
    /// The range we are minimizing
    d_range: Node,
    /// a proxy of the range
    ///
    /// When option::fmfBoundLazy is enabled, this class uses a lazy strategy
    /// for enforcing the bounds on term t by using a fresh variable x of type
    /// integer. The point of this variable is to serve as a proxy for t, so
    /// that we can decide on literals of the form x <= c instead of t <= c. The
    /// advantage of this is that we avoid unfairness, say, if t is constrained
    /// to be strictly greater c. Then, at full effort check, we add "proxy
    /// lemmas" of the form: (t <= c) <=> (x <= c) for the current minimal
    /// upper bound c for x.
    d_proxy_range: Node,
    /// ranges that have been proxied
    ///
    /// This is a user-context-dependent cache that stores which value we have
    /// added proxy lemmas for.
    d_ranges_proxied: CDHashMap<i32, bool>,
    /// eikon: whether `d_range` is a set whose cardinality is minimized,
    /// where cvc5's range is `(set.card S)` (see the header).
    d_isSetRange: bool,
}

impl IntRangeDecisionHeuristic {
    pub fn new(
        env: &Rc<Env>,
        r: &Node,
        valuation: &Valuation,
        isProxy: bool,
        isSetRange: bool,
    ) -> Self {
        let base = DecisionStrategyFmf_data::new(env, valuation);
        let d_ranges_proxied = CDHashMap::new(&base.base.userContext());
        // we require a proxy if the term is set.card
        // eikon: --fmf-bound-lazy is off (see the header).
        let d_proxy_range = if isSetRange {
            if isProxy {
                r.clone()
            } else {
                // eikon: of the type of set.card.
                let nm = base.base.nodeManager();
                NodeManager::mkDummySkolem("pbir", &nm.integerType(), None)
            }
        } else {
            r.clone()
        };
        Self {
            base,
            d_range: r.clone(),
            d_proxy_range,
            d_ranges_proxied,
            d_isSetRange: isSetRange,
        }
    }

    /// Returns the current proxy lemma if one exists (see below).
    pub fn proxyCurrentRangeLemma(&self) -> Node {
        if self.d_range == self.d_proxy_range {
            return Node::null();
        }
        let mut curr: u32 = 0;
        if !self.getAssertedLiteralIndex(&mut curr) {
            return Node::null();
        }
        if self.d_ranges_proxied.find(&(curr as i32)).is_some() {
            return Node::null();
        }
        self.d_ranges_proxied.index(&(curr as i32)).set(&true);
        let nm = self.base.base.nodeManager();
        let currLit = self.getLiteral(curr);
        let lit;
        if self.d_isSetRange {
            // Instead of introducing (set.card s) < n, we introduce the literal
            // s = characteristicSet(s, n-1) for n>0 and false for n=0. We do this
            // to avoid introducing set.card.
            // eikon: the range is s itself, where cvc5's is (set.card s).
            if curr == 0 {
                lit = nm.mkConst(&false);
            } else {
                let cset =
                    NormalForm::getCharacteristicSet(&nm, &self.d_range, (curr - 1) as usize);
                lit = self.d_range.eqNode(&TNode::from(&cset));
            }
        } else {
            lit = nm.mkNode(
                if curr == 0 { Kind::LT } else { Kind::LEQ },
                (
                    &self.d_range,
                    &nm.mkConstInt(&Rational::from(if curr == 0 { 0 } else { curr - 1 })),
                ),
            );
        }
        nm.mkNode(Kind::EQUAL, (&currLit, &lit))
    }
}

impl DecisionStrategy for IntRangeDecisionHeuristic {
    fn initialize(&self) {
        DecisionStrategyFmf_initialize(self);
    }

    fn getNextDecisionRequest(&self) -> Node {
        DecisionStrategyFmf_getNextDecisionRequest(self)
    }

    /// identify
    fn identify(&self) -> String {
        String::from("bound_int_range")
    }
}

impl DecisionStrategyFmf for IntRangeDecisionHeuristic {
    fn DecisionStrategyFmf_data(&self) -> &DecisionStrategyFmf_data {
        &self.base
    }

    /// make the n^th literal of this strategy
    fn mkLiteral(&self, n: u32) -> Node {
        let nm = self.base.base.nodeManager();
        let cn = nm.mkConstInt(&Rational::from(if n == 0 { 0 } else { n - 1 }));
        nm.mkNode(
            if n == 0 { Kind::LT } else { Kind::LEQ },
            (&self.d_proxy_range, &cn),
        )
    }
}

// class to store whether bounding lemmas have been added
#[derive(Clone, Default)]
struct BoundInstTrie {
    d_children: BTreeMap<Node, BoundInstTrie>,
}

impl BoundInstTrie {
    fn hasInstantiated(
        &mut self,
        vals: &[Node],
        index: Option<usize>,
        madeNew: Option<bool>,
    ) -> bool {
        let index = index.unwrap_or(0);
        let mut madeNew = madeNew.unwrap_or(false);
        if index >= vals.len() {
            !madeNew
        } else {
            let n = &vals[index];
            if !self.d_children.contains_key(n) {
                madeNew = true;
            }
            self.d_children
                .entry(n.clone())
                .or_default()
                .hasInstantiated(vals, Some(index + 1), Some(madeNew))
        }
    }
}

impl BoundedIntegers {
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        qim: &Weak<QuantifiersInferenceManager>,
        qr: &Weak<QuantifiersRegistry>,
        tr: &Weak<TermRegistry>,
    ) -> Rc<Self> {
        Rc::new(Self {
            base: QuantifiersModule_data::new(env, qs, qim, qr, tr),
            d_bound_type: RefCell::new(BTreeMap::new()),
            d_set: RefCell::new(BTreeMap::new()),
            d_set_nums: RefCell::new(BTreeMap::new()),
            d_range: RefCell::new(BTreeMap::new()),
            d_nground_range: RefCell::new(BTreeMap::new()),
            d_bounds: [RefCell::new(BTreeMap::new()), RefCell::new(BTreeMap::new())],
            d_setm_range: RefCell::new(BTreeMap::new()),
            d_setm_range_lit: RefCell::new(BTreeMap::new()),
            d_fixed_set_gr_range: RefCell::new(BTreeMap::new()),
            d_fixed_set_ngr_range: RefCell::new(BTreeMap::new()),
            d_ranges: RefCell::new(Vec::new()),
            d_rms: RefCell::new(BTreeMap::new()),
            d_bnd_it: RefCell::new(BTreeMap::new()),
        })
    }
}

impl QuantifiersModule for BoundedIntegers {
    fn QuantifiersModule_data(&self) -> &QuantifiersModule_data {
        &self.base
    }

    fn presolve(&self) {
        self.d_bnd_it.borrow_mut().clear();
    }

    fn needsCheck(&self, e: Effort) -> bool {
        e == EFFORT_LAST_CALL
    }

    fn check(&self, _e: Effort, quant_e: QEffort) {
        if quant_e != QEFFORT_STANDARD {
            return;
        }
        // make sure proxies are up-to-date with range
        let ranges = self.d_ranges.borrow().clone();
        for r in &ranges {
            let rm = self.d_rms.borrow()[r].clone();
            let prangeLem = rm.proxyCurrentRangeLemma();
            if !prangeLem.isNull() {
                self.getInferenceManager().addPendingLemma(
                    &prangeLem,
                    InferenceId::QUANTIFIERS_BINT_PROXY,
                    None,
                    None,
                    None,
                );
            }
        }
    }

    fn checkOwnership(&self, f: &Node) {
        // this needs to be done at preregister since it affects e.g. QuantDSplit's
        // preregister

        // determine if we should look at the quantified formula at all
        if !self.base.base.options().borrow().quantifiers().fmfBound {
            // only applying it to internal quantifiers
            let qreg = self.getQuantifiersRegistry();
            let qattr = qreg.getQuantAttributes();
            if !qattr.isQuantBounded(f) {
                return;
            }
        }

        let nm = self.base.base.nodeManager();

        loop {
            let mut bound_lit_type_map: BTreeMap<Node, BoundVarType> = BTreeMap::new();
            let mut bound_lit_map: BTreeMap<i32, BTreeMap<Node, Node>> = BTreeMap::new();
            let mut bound_lit_pol_map: BTreeMap<i32, BTreeMap<Node, bool>> = BTreeMap::new();
            let mut bound_int_range_term: BTreeMap<i32, BTreeMap<Node, Node>> = BTreeMap::new();
            let mut bound_fixed_set: BTreeMap<Node, Vec<Node>> = BTreeMap::new();
            let mut success = false;
            self.process(
                f,
                &Node::from(&f[1]),
                true,
                &mut bound_lit_type_map,
                &mut bound_lit_map,
                &mut bound_lit_pol_map,
                &mut bound_int_range_term,
                &mut bound_fixed_set,
            );
            for (v, bt) in &bound_lit_type_map {
                if !self.isBound(f, v) {
                    let mut setBoundVar = false;
                    if *bt == BOUND_INT_RANGE {
                        // must have both
                        let has0 = bound_lit_map.get(&0).is_some_and(|m| m.contains_key(v));
                        let has1 = bound_lit_map.get(&1).is_some_and(|m| m.contains_key(v));
                        if has0 && has1 {
                            self.setBoundedVar(f, v, BOUND_INT_RANGE);
                            setBoundVar = true;
                            for b in 0..2 {
                                // set the bounds
                                Assert!(
                                    bound_int_range_term
                                        .get(&b)
                                        .is_some_and(|m| m.contains_key(v))
                                );
                                set2(
                                    &self.d_bounds[b as usize],
                                    f,
                                    v,
                                    bound_int_range_term[&b][v].clone(),
                                );
                            }
                            let r = nm.mkNode(
                                Kind::SUB,
                                (
                                    &get2(&self.d_bounds[1], f, v),
                                    &get2(&self.d_bounds[0], f, v),
                                ),
                            );
                            set2(
                                &self.d_range,
                                f,
                                v,
                                self.base.base.rewrite(&TNode::from(&r)),
                            );
                        }
                    } else if *bt == BOUND_SET_MEMBER {
                        self.setBoundedVar(f, v, BOUND_SET_MEMBER);
                        setBoundVar = true;
                        let lit = bound_lit_map[&2][v].clone();
                        set2(&self.d_setm_range, f, v, Node::from(&lit[1]));
                        set2(&self.d_setm_range_lit, f, v, lit.clone());
                        // eikon: the range is the set, where cvc5 makes it
                        // (set.card S) (see the header).
                        set2(&self.d_range, f, v, Node::from(&lit[1]));
                    } else if *bt == BOUND_FIXED_SET {
                        self.setBoundedVar(f, v, BOUND_FIXED_SET);
                        setBoundVar = true;
                        for t in &bound_fixed_set[v] {
                            let m = if expr::hasBoundVar(&TNode::from(t)) {
                                &self.d_fixed_set_ngr_range
                            } else {
                                &self.d_fixed_set_gr_range
                            };
                            m.borrow_mut()
                                .entry(f.clone())
                                .or_default()
                                .entry(v.clone())
                                .or_default()
                                .push(t.clone());
                        }
                    }
                    if setBoundVar {
                        success = true;
                        // set Attributes on literals
                        for b in 0..2 {
                            if let Some(lit) = bound_lit_map.get(&b).and_then(|m| m.get(v)) {
                                // WARNING_CANDIDATE:
                                // This assertion may fail. We intentionally do not enable this in
                                // production as it is considered safe for this to fail. We fail
                                // the assertion in debug mode to have this instance raised to
                                // our attention.
                                let pol = bound_lit_pol_map.get(&b).and_then(|m| m.get(v));
                                Assert!(pol.is_some());
                                // eikon: blmp[v], which is false if it is missing.
                                let pol = pol.copied().unwrap_or(false);
                                lit.setAttribute(BoundIntLitAttribute, if pol { 1 } else { 0 });
                            } else {
                                Assert!(*bt != BOUND_INT_RANGE);
                            }
                        }
                    }
                }
            }
            if !success {
                // resort to setting a finite bound on a variable
                for i in 0..f[0].getNumChildren() {
                    let fi = Node::from(&f[0][i]);
                    if !has2(&self.d_bound_type, f, &fi) {
                        let tn = fi.getType(None);
                        if (tn.isUninterpretedSort() && self.base.base.env().isFiniteType(&tn))
                            || self
                                .getQuantifiersRegistry()
                                .getQuantifiersBoundInference()
                                .mayComplete(&tn)
                        {
                            success = true;
                            self.setBoundedVar(f, &fi, BOUND_FINITE);
                            break;
                        }
                    }
                }
            }
            if !success {
                break;
            }
        }

        let mut bound_success = true;
        for i in 0..f[0].getNumChildren() {
            if !has2(&self.d_bound_type, f, &Node::from(&f[0][i])) {
                bound_success = false;
                break;
            }
        }

        if bound_success {
            // eikon: d_bound_quants, which nothing reads, is left out (see the
            // header).
            let dm = self
                .getInferenceManager()
                .getDecisionManager()
                .expect("a decision manager");
            let set: Vec<Node> = self.d_set.borrow().get(f).cloned().unwrap_or_default();
            for v in &set {
                if has2(&self.d_range, f, v) {
                    let mut r = get2(&self.d_range, f, v);
                    Assert!(!r.isNull());
                    // eikon: whether the range is a set (see the header).
                    let isSetRange = self.getBoundVarType(f, v) == BOUND_SET_MEMBER;
                    let mut isProxy = false;
                    if expr::hasBoundVar(&TNode::from(&r)) {
                        set2(&self.d_nground_range, f, v, r.clone());
                        // eikon: cvc5 bounds (set.card S) by a new bound,
                        // through a lemma that eikon cannot make; without
                        // it, a new bound would be tied to nothing, so a
                        // set range that is not ground gets none, and no
                        // strategy (see the header).
                        if isSetRange {
                            continue;
                        }
                        // introduce a new bound
                        let new_range = NodeManager::mkDummySkolem("bir", &r.getType(None), None);
                        set2(&self.d_range, f, v, new_range.clone());
                        r = new_range;
                        isProxy = true;
                    }
                    // eikon: cvc5's set.card range is never constant.
                    if isSetRange || !r.isConst() {
                        let exists = self.d_rms.borrow().contains_key(&r);
                        if !exists {
                            self.d_ranges.borrow_mut().push(r.clone());
                            let rm = Rc::new(IntRangeDecisionHeuristic::new(
                                &self.base.base.env(),
                                &r,
                                self.getState().getValuation(),
                                isProxy,
                                isSetRange,
                            ));
                            self.d_rms.borrow_mut().insert(r.clone(), rm.clone());
                            let ds: Rc<dyn DecisionStrategy> = rm;
                            dm.registerStrategy(StrategyId::STRAT_QUANT_BOUND_INT_SIZE, &ds, None);
                        }
                    }
                }
            }
        }
    }

    /// Identify this module
    fn identify(&self) -> String {
        "BoundedIntegers".to_string()
    }
}

impl BoundedIntegers {
    // for determining bounds
    fn hasNonBoundVar_visited(
        &self,
        f: &Node,
        b: &Node,
        visited: &mut BTreeMap<Node, bool>,
    ) -> bool {
        if !visited.contains_key(b) {
            visited.insert(b.clone(), true);
            if b.getKind() == Kind::BOUND_VARIABLE {
                if !self.isBound(f, b) {
                    return true;
                }
            } else {
                for i in 0..b.getNumChildren() {
                    if self.hasNonBoundVar_visited(f, &Node::from(&b[i]), visited) {
                        return true;
                    }
                }
            }
        }
        false
    }

    fn hasNonBoundVar(&self, f: &Node, b: &Node) -> bool {
        let mut visited: BTreeMap<Node, bool> = BTreeMap::new();
        self.hasNonBoundVar_visited(f, b, &mut visited)
    }

    fn processEqDisjunct(&self, q: &Node, n: &Node, v: &mut Node, v_cases: &mut Vec<Node>) -> bool {
        if n.getKind() == Kind::EQUAL {
            for i in 0..2 {
                let t = Node::from(&n[i]);
                let other = Node::from(&n[1 - i]);
                if !self.hasNonBoundVar(q, &other) {
                    if t == *v {
                        v_cases.push(other);
                        return true;
                    } else if v.isNull() && t.getKind() == Kind::BOUND_VARIABLE {
                        *v = t;
                        v_cases.push(other);
                        return true;
                    }
                }
            }
        }
        false
    }

    fn processMatchBoundVars(
        &self,
        q: &Node,
        n: &Node,
        bvs: &mut Vec<Node>,
        visited: &mut BTreeMap<Node, bool>,
    ) {
        if !visited.contains_key(n) {
            visited.insert(n.clone(), true);
            if n.getKind() == Kind::BOUND_VARIABLE && !self.isBound(q, n) {
                bvs.push(n.clone());
                // injective operators
            } else if n.getKind() == Kind::APPLY_CONSTRUCTOR {
                for i in 0..n.getNumChildren() {
                    self.processMatchBoundVars(q, &Node::from(&n[i]), bvs, visited);
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn process(
        &self,
        q: &Node,
        n: &Node,
        pol: bool,
        bound_lit_type_map: &mut BTreeMap<Node, BoundVarType>,
        bound_lit_map: &mut BTreeMap<i32, BTreeMap<Node, Node>>,
        bound_lit_pol_map: &mut BTreeMap<i32, BTreeMap<Node, bool>>,
        bound_int_range_term: &mut BTreeMap<i32, BTreeMap<Node, Node>>,
        bound_fixed_set: &mut BTreeMap<Node, Vec<Node>>,
    ) {
        let k = n.getKind();
        if k == Kind::OR || k == Kind::AND {
            if (k == Kind::OR) == pol {
                for i in 0..n.getNumChildren() {
                    self.process(
                        q,
                        &Node::from(&n[i]),
                        pol,
                        bound_lit_type_map,
                        bound_lit_map,
                        bound_lit_pol_map,
                        bound_int_range_term,
                        bound_fixed_set,
                    );
                }
            } else {
                // if we are ( x != t1 ^ ...^ x != tn ), then x can be bound to { t1...tn
                // }
                let mut conj = n.clone();
                if !pol {
                    conj = TermUtil::simpleNegate(&TNode::from(&conj));
                }
                Assert!(conj.getKind() == Kind::AND);
                let mut v = Node::null();
                let mut v_cases: Vec<Node> = Vec::new();
                let mut success = true;
                for i in 0..conj.getNumChildren() {
                    if conj[i].getKind() == Kind::NOT
                        && self.processEqDisjunct(q, &Node::from(&conj[i][0]), &mut v, &mut v_cases)
                    {
                        // continue
                    } else {
                        success = false;
                        break;
                    }
                }
                if success && !self.isBound(q, &v) {
                    bound_lit_type_map.insert(v.clone(), BOUND_FIXED_SET);
                    bound_lit_map
                        .entry(3)
                        .or_default()
                        .insert(v.clone(), n.clone());
                    bound_lit_pol_map
                        .entry(3)
                        .or_default()
                        .insert(v.clone(), pol);
                    bound_fixed_set.insert(v, v_cases);
                }
            }
        } else if k == Kind::EQUAL {
            if !pol {
                // non-applied DER on x != t, x can be bound to { t }
                let mut v = Node::null();
                let mut v_cases: Vec<Node> = Vec::new();
                if self.processEqDisjunct(q, n, &mut v, &mut v_cases) && !self.isBound(q, &v) {
                    bound_lit_type_map.insert(v.clone(), BOUND_FIXED_SET);
                    bound_lit_map
                        .entry(3)
                        .or_default()
                        .insert(v.clone(), n.clone());
                    bound_lit_pol_map
                        .entry(3)
                        .or_default()
                        .insert(v.clone(), pol);
                    Assert!(v_cases.len() == 1);
                    bound_fixed_set.insert(v, vec![v_cases[0].clone()]);
                }
            }
        } else if k == Kind::NOT {
            self.process(
                q,
                &Node::from(&n[0]),
                !pol,
                bound_lit_type_map,
                bound_lit_map,
                bound_lit_pol_map,
                bound_int_range_term,
                bound_fixed_set,
            );
        } else if k == Kind::GEQ {
            if n[0].getType(None).isInteger() {
                let mut msum: BTreeMap<Node, Node> = BTreeMap::new();
                if ArithMSum::getMonomialSumLit(n, &mut msum) {
                    let nm = self.base.base.nodeManager();
                    for first in msum.keys() {
                        if !first.isNull()
                            && first.getKind() == Kind::BOUND_VARIABLE
                            && !self.isBound(q, first)
                        {
                            // if not bound in another way
                            if bound_lit_type_map
                                .get(first)
                                .is_none_or(|t| *t == BOUND_INT_RANGE)
                            {
                                let mut veq = Node::null();
                                if ArithMSum::isolate_literal(
                                    first,
                                    &msum,
                                    &mut veq,
                                    Kind::GEQ,
                                    None,
                                ) != 0
                                {
                                    let mut n1 = Node::from(&veq[0]);
                                    let mut n2 = Node::from(&veq[1]);
                                    if pol {
                                        // flip
                                        n1 = Node::from(&veq[1]);
                                        n2 = Node::from(&veq[0]);
                                        if n1.getKind() == Kind::BOUND_VARIABLE {
                                            n2 = nm.mkNode(
                                                Kind::ADD,
                                                (&n2, &nm.mkConstInt(&Rational::from(1))),
                                            );
                                        } else {
                                            n1 = nm.mkNode(
                                                Kind::ADD,
                                                (&n1, &nm.mkConstInt(&Rational::from(-1))),
                                            );
                                        }
                                        // eikon: cvc5 rebuilds veq here, which
                                        // nothing reads after.
                                    }
                                    let t = if n1 == *first { n2.clone() } else { n1.clone() };
                                    if !self.hasNonBoundVar(q, &t) {
                                        let loru: i32 = if n1 == *first { 0 } else { 1 };
                                        bound_lit_type_map.insert(first.clone(), BOUND_INT_RANGE);
                                        bound_int_range_term
                                            .entry(loru)
                                            .or_default()
                                            .insert(first.clone(), t);
                                        bound_lit_map
                                            .entry(loru)
                                            .or_default()
                                            .insert(first.clone(), n.clone());
                                        bound_lit_pol_map
                                            .entry(loru)
                                            .or_default()
                                            .insert(first.clone(), pol);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        } else if k == Kind::SET_MEMBER {
            // Note this is incomplete when combined with cardinality constraints,
            // since we may introduce slack elements during model construction.
            // Here, fmfBound should be enabled, otherwise the incompleteness check
            // in the theory of sets is out of sync.
            Assert!(self.base.base.options().borrow().quantifiers().fmfBound);
            if !pol && !self.hasNonBoundVar(q, &Node::from(&n[1])) {
                let mut bound_vars: Vec<Node> = Vec::new();
                let mut visited: BTreeMap<Node, bool> = BTreeMap::new();
                self.processMatchBoundVars(q, &Node::from(&n[0]), &mut bound_vars, &mut visited);
                for v in bound_vars {
                    bound_lit_type_map.insert(v.clone(), BOUND_SET_MEMBER);
                    bound_lit_map
                        .entry(2)
                        .or_default()
                        .insert(v.clone(), n.clone());
                    bound_lit_pol_map.entry(2).or_default().insert(v, pol);
                }
            }
        } else {
            Assert!(k != Kind::LEQ && k != Kind::LT && k != Kind::GT);
        }
    }

    /// Set that variable v of quantified formula q has a finite bound, where
    /// bound_type indicates how that bound was inferred.
    fn setBoundedVar(&self, q: &Node, v: &Node, bound_type: BoundVarType) {
        set2(&self.d_bound_type, q, v, bound_type);
        let num = self.d_set.borrow().get(q).map_or(0, |s| s.len()) as i32;
        set2(&self.d_set_nums, q, v, num);
        self.d_set
            .borrow_mut()
            .entry(q.clone())
            .or_default()
            .push(v.clone());
    }

    /// Is v a variable of quantified formula q that this class has inferred to
    /// have a finite bound?
    pub fn isBound(&self, q: &Node, v: &Node) -> bool {
        self.d_set.borrow().get(q).is_some_and(|s| s.contains(v))
    }

    /// Get the type of bound that was inferred for variable v of quantified
    /// formula q, or BOUND_NONE if no bound was inferred.
    pub fn getBoundVarType(&self, q: &Node, v: &Node) -> BoundVarType {
        self.d_bound_type
            .borrow()
            .get(q)
            .and_then(|m| m.get(v))
            .copied()
            .unwrap_or(BOUND_NONE)
    }

    /// Get the indices of bound variables, in the order they should be processed
    /// in a RepSetIterator. For example, for q:
    ///   forall xyz. 0 <= x < 5 ^ 0 <= z <= x+7 => P(x,y,z)
    /// this would add {1,3} to the vector indices, indicating that x has a finite
    /// bound, z has a finite bound assuming x has a finite bound, and y does not
    /// have a finite bound.
    pub fn getBoundVarIndices(&self, q: &Node, indices: &mut Vec<usize>) {
        if let Some(set) = self.d_set.borrow().get(q) {
            for v in set {
                indices.push(TermUtil::getVariableNum(q, v));
            }
        }
    }

    fn getBounds(&self, f: &Node, v: &Node, rsi: &RepSetIterator<'_>, l: &mut Node, u: &mut Node) {
        *l = get2(&self.d_bounds[0], f, v);
        *u = get2(&self.d_bounds[1], f, v);
        if has2(&self.d_nground_range, f, v) {
            // get the substitution
            let mut vars: Vec<Node> = Vec::new();
            let mut subs: Vec<Node> = Vec::new();
            if self.getRsiSubsitution(f, v, &mut vars, &mut subs, rsi) {
                *u = u.substitute_iter(&vars, &subs, None);
                *l = l.substitute_iter(&vars, &subs, None);
            } else {
                *u = Node::null();
                *l = Node::null();
            }
        }
    }

    fn getBoundValues(
        &self,
        f: &Node,
        v: &Node,
        rsi: &RepSetIterator<'_>,
        l: &mut Node,
        u: &mut Node,
    ) {
        self.getBounds(f, v, rsi, l, u);
        let model = self.getTermRegistry().getModel();
        if !l.isNull() {
            *l = model.getValue(&TNode::from(&*l));
        }
        if !u.isNull() {
            *u = model.getValue(&TNode::from(&*u));
        }
    }

    fn isGroundRange(&self, q: &Node, v: &Node) -> bool {
        if self.isBound(q, v) {
            let bt = self.getBoundVarType(q, v);
            if bt == BOUND_INT_RANGE {
                return !expr::hasBoundVar(&TNode::from(&get2(&self.d_bounds[0], q, v)))
                    && !expr::hasBoundVar(&TNode::from(&get2(&self.d_bounds[1], q, v)));
            } else if bt == BOUND_SET_MEMBER {
                return !expr::hasBoundVar(&TNode::from(&get2(&self.d_setm_range, q, v)));
            } else if bt == BOUND_FIXED_SET {
                return !get2(&self.d_fixed_set_ngr_range, q, v).is_empty();
            }
        }
        false
    }

    /// Get the current value for set variable v of quantified formula q based
    /// on the current iterator rsi.
    fn getSetRange(&self, q: &Node, v: &Node, rsi: &RepSetIterator<'_>) -> Node {
        let mut sr = get2(&self.d_setm_range, q, v);
        if has2(&self.d_nground_range, q, v) {
            // get the substitution
            let mut vars: Vec<Node> = Vec::new();
            let mut subs: Vec<Node> = Vec::new();
            if self.getRsiSubsitution(q, v, &mut vars, &mut subs, rsi) {
                sr = sr.substitute_iter(&vars, &subs, None);
            } else {
                sr = Node::null();
            }
        }
        sr
    }

    /// Get the current value for set variable v of quantified formula q based
    /// on the current iterator rsi. Additionally transforms the model value for
    /// v based on the set_choose operator for the purposes of instantiating with
    /// symbolic elements of the model of v.
    fn getSetRangeValue(&self, q: &Node, v: &Node, rsi: &RepSetIterator<'_>) -> Node {
        let mut sr = self.getSetRange(q, v, rsi);
        if sr.isNull() {
            return sr;
        }
        Assert!(!expr::hasFreeVar(&TNode::from(&sr)));
        let sro = sr.clone();
        sr = self
            .getTermRegistry()
            .getModel()
            .getValue(&TNode::from(&sr));
        // if non-constant, then sr does not occur in the model, we fail
        if !sr.isConst() {
            return Node::null();
        }
        if sr.getKind() == Kind::SET_EMPTY {
            return sr;
        }
        // we can use choice functions for canonical symbolic instantiations
        let mut srCard: usize = 0;
        while sr.getKind() == Kind::SET_UNION {
            Assert!(sr[0].getKind() == Kind::SET_SINGLETON);
            srCard += 1;
            sr = Node::from(&sr[1]);
        }
        Assert!(sr.getKind() == Kind::SET_SINGLETON);
        srCard += 1;
        // get the characteristic set
        // turns the concrete set value of sro into a canonical representation
        //   e.g.
        // singleton(0) union singleton(1)
        //   becomes
        // C1 union (set.singleton (set.choose (set.minus S C1)))
        // where C1 = (set.singleton (set.choose S)).
        NormalForm::getCharacteristicSet(&self.base.base.nodeManager(), &sro, srCard)
    }

    fn getRsiSubsitution(
        &self,
        q: &Node,
        v: &Node,
        vars: &mut Vec<Node>,
        subs: &mut Vec<Node>,
        rsi: &RepSetIterator<'_>,
    ) -> bool {
        Assert!(has2(&self.d_set_nums, q, v));
        let vindex = get2(&self.d_set_nums, q, v);
        let set: Vec<Node> = self.d_set.borrow().get(q).cloned().unwrap_or_default();
        // must take substitution for all variables that are iterating at higher level
        for (i, si) in set.iter().enumerate().take(vindex.max(0) as usize) {
            Assert!(get2(&self.d_set_nums, q, si) == i as i32);
            let vo = rsi.getVariableOrder(i);
            Assert!(q[0][vo] == *si);
            let tn = si.getType(None);
            // If the type of tn is not closed enumerable, we must map the value back
            // to a term that appears in the same equivalence class as the constant.
            // Notice that this is to ensure that unhandled values (e.g. uninterpreted
            // constants, datatype values) do not enter instantiations/lemmas, which
            // can lead to refutation unsoundness. However, it is important that we
            // conversely do *not* map terms to values in other cases. In particular,
            // replacing a constant c with a term t can lead to solution unsoundness
            // if we are instantiating a quantified formula that corresponds to a
            // reduction for t, since then the reduction is using circular reasoning:
            // the current value of t is being used to reason about the range of
            // its axiomatization. This is limited to reductions in the theory of
            // strings, which use quantification on integers only. Note this
            // impacts only quantified formulas with 2+ dimensions and dependencies
            // between dimensions, e.g. str.indexof_re reduction.
            let t = rsi.getCurrentTerm(vo, Some(!tn.isClosedEnumerable()));
            vars.push(si.clone());
            subs.push(t);
        }

        // check if it has been instantiated
        let instantiated = vars.is_empty()
            || self
                .d_bnd_it
                .borrow_mut()
                .entry(q.clone())
                .or_default()
                .entry(v.clone())
                .or_default()
                .hasInstantiated(subs, None, None);
        if !instantiated {
            let bt = self.getBoundVarType(q, v);
            if bt == BOUND_INT_RANGE {
                // must add the lemma
                let mut nn = get2(&self.d_nground_range, q, v);
                nn = nn.substitute_iter(vars, subs, None);
                let lem = self
                    .base
                    .base
                    .nodeManager()
                    .mkNode(Kind::LEQ, (&nn, &get2(&self.d_range, q, v)));
                self.getInferenceManager().lemma(
                    &TNode::from(&lem),
                    InferenceId::QUANTIFIERS_BINT_MIN_NG,
                    None,
                );
            }
            // eikon: for BOUND_SET_MEMBER, cvc5 adds the lemma
            // (set.card S[subs]) <= d_range[q][v], which eikon cannot make;
            // like a fixed set, such a set adds none (see the header).
            false
        } else {
            true
        }
    }

    fn matchBoundVar(&self, v: &Node, t: &Node, e: &Node) -> Node {
        if t == v {
            return e.clone();
        } else if t.getKind() == Kind::APPLY_CONSTRUCTOR {
            if e.getKind() == Kind::APPLY_CONSTRUCTOR && t.getOperator() != e.getOperator() {
                return Node::null();
            }
            let dt = datatypes_utils::datatypeOf(&t.getOperator());
            let index = datatypes_utils::indexOf(&t.getOperator());
            let sharedSel = self
                .base
                .base
                .options()
                .borrow()
                .datatypes()
                .dtSharedSelectors;
            for i in 0..t.getNumChildren() {
                let u = if e.getKind() == Kind::APPLY_CONSTRUCTOR {
                    self.matchBoundVar(v, &Node::from(&t[i]), &Node::from(&e[i]))
                } else {
                    let se = datatypes_utils::applySelector(&dt.index(index), i, sharedSel, e);
                    self.matchBoundVar(v, &Node::from(&t[i]), &se)
                };
                if !u.isNull() {
                    return u;
                }
            }
        }
        Node::null()
    }

    /// Get bound elements
    ///
    /// This gets the (finite) enumeration of the range of variable v of quantified
    /// formula q and adds it into the vector elements in the context of the
    /// iteration being performed by rsi. It returns true if it could successfully
    /// determine this range.
    ///
    /// This method determines the range of a variable depending on the current
    /// state of the iterator rsi and flag initial (which is true when rsi is
    /// being initialized). For example, if q is:
    ///   forall xy. 0 <= x < 5 ^ 0 <= y <= x+7 => P(x,y)
    /// v is y, and rsi currently maps x to 4, then we add the elements 0...11 to
    /// the vector elements.
    pub fn getBoundElements(
        &self,
        rsi: &RepSetIterator<'_>,
        initial: bool,
        q: &Node,
        v: &Node,
        elements: &mut Vec<Node>,
    ) -> bool {
        if initial || !self.isGroundRange(q, v) {
            elements.clear();
            let bvt = self.getBoundVarType(q, v);
            if bvt == BOUND_INT_RANGE {
                let mut l = Node::null();
                let mut u = Node::null();
                self.getBoundValues(q, v, rsi, &mut l, &mut u);
                if l.isNull() || u.isNull() {
                    // failed, abort the iterator
                    false
                } else {
                    let nm = self.base.base.nodeManager();
                    let range = self
                        .base
                        .base
                        .rewrite(&TNode::from(&nm.mkNode(Kind::SUB, (&u, &l))));
                    if !range.isConst() {
                        return false;
                    }
                    let rat = range.getConst::<Rational>().clone();
                    // 9999 is an arbitrary range past which we do not do exhaustive
                    // bounded instantation, based on the check below.
                    let mut tl = l.clone();
                    let mut tu = u.clone();
                    self.getBounds(q, v, rsi, &mut tl, &mut tu);
                    Assert!(!tl.isNull() && !tu.isNull());
                    if rat < Rational::from(9999) {
                        // if negative, elements are empty
                        if rat.sgn() >= 0 {
                            let rr = rat.getNumerator().getLong() + 1;
                            for k in 0..rr {
                                let mut t =
                                    nm.mkNode(Kind::ADD, (&tl, &nm.mkConstInt(&Rational::from(k))));
                                t = self.base.base.rewrite(&TNode::from(&t));
                                elements.push(t);
                            }
                        }
                        true
                    } else {
                        false
                    }
                }
            } else if bvt == BOUND_SET_MEMBER {
                let mut srv = self.getSetRangeValue(q, v, rsi);
                if srv.isNull() {
                    false
                } else {
                    if srv.getKind() != Kind::SET_EMPTY {
                        // collect the elements
                        while srv.getKind() == Kind::SET_UNION {
                            Assert!(srv[1].getKind() == Kind::SET_SINGLETON);
                            elements.push(Node::from(&srv[1][0]));
                            srv = Node::from(&srv[0]);
                        }
                        Assert!(srv.getKind() == Kind::SET_SINGLETON);
                        elements.push(Node::from(&srv[0]));
                        // check if we need to do matching, for literals like ( tuple( v ) in
                        // S )
                        let t = Node::from(&get2(&self.d_setm_range_lit, q, v)[0]);
                        if t != *v {
                            let elements_tmp = std::mem::take(elements);
                            for e in &elements_tmp {
                                // do matching to determine v -> u
                                let u = self.matchBoundVar(v, &t, e);
                                if !u.isNull() {
                                    elements.push(u);
                                }
                            }
                        }
                    }
                    true
                }
            } else if bvt == BOUND_FIXED_SET {
                if has2(&self.d_fixed_set_gr_range, q, v) {
                    elements.extend(get2(&self.d_fixed_set_gr_range, q, v));
                }
                if has2(&self.d_fixed_set_ngr_range, q, v) {
                    let mut vars: Vec<Node> = Vec::new();
                    let mut subs: Vec<Node> = Vec::new();
                    if self.getRsiSubsitution(q, v, &mut vars, &mut subs, rsi) {
                        for t in get2(&self.d_fixed_set_ngr_range, q, v) {
                            elements.push(t.substitute_iter(&vars, &subs, None));
                        }
                        true
                    } else {
                        false
                    }
                } else {
                    true
                }
            } else {
                false
            }
        } else {
            // no change required
            true
        }
    }
}

/// Attribute true for quantifiers that have been internally generated and
/// should be processed with the bounded integers module, e.g. quantified
/// formulas from reductions of string operators.
///
/// Currently, this attribute is used for indicating that E-matching should
/// not be applied, as E-matching should not be applied to quantifiers
/// generated internally.
///
/// This attribute can potentially be generalized to an identifier indicating
/// the internal source of the quantified formula (of which strings reduction
/// is one possibility).
struct BoundedQuantAttributeId;
attribute!(BoundedQuantAttribute = Attribute<BoundedQuantAttributeId, bool>);

/// Mapping to a dummy node for marking an attribute on internal quantified
/// formulas. This ensures that reductions are deterministic.
struct QInternalVarAttributeId;
attribute!(QInternalVarAttribute = Attribute<QInternalVarAttributeId, Node>);

impl BoundedIntegers {
    /// Make internal quantified formula with bound variable list bvl and body.
    /// Internally, we get a node corresponding to marking a quantified formula as
    /// a "bounded quantified formula". This node is provided as the third argument
    /// of the FORALL returned by this method. This ensures that E-matching is not
    /// applied to the quantified formula, and that this module is the one that
    /// handles it.
    pub fn mkBoundedForall(nm: &NodeManager, bvl: &Node, body: &Node) -> Node {
        let qvar = if bvl.hasAttribute(QInternalVarAttribute) {
            bvl.getAttribute(QInternalVarAttribute)
        } else {
            let qvar = nm
                .getSkolemManager()
                .mkDummySkolem("qinternal", &nm.booleanType(), None);
            // this dummy variable marks that the quantified formula is internal
            qvar.setAttribute(BoundedQuantAttribute, true);
            // remember the dummy variable
            bvl.setAttribute(QInternalVarAttribute, qvar.clone());
            qvar
        };
        // make the internal attribute, and put it in a singleton list
        let ip = nm.mkNode(Kind::INST_ATTRIBUTE, &qvar);
        let ipl = nm.mkNode(Kind::INST_PATTERN_LIST, &ip);
        // make the overall formula
        nm.mkNode(Kind::FORALL, (bvl, body, &ipl))
    }

    /// Has this node been marked as an annotation for a bounded quantified
    /// formula? This is true for the annotation in the formula returned by the
    /// above method.
    pub fn isBoundedForallAttribute(var: &Node) -> bool {
        var.getAttribute(BoundedQuantAttribute)
    }
}
