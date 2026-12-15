//! Port of src/theory/uf/cardinality_extension.{h,cpp}.
//!
//! Theory of UF with cardinality.
//!
//! eikon: TheoryUF owns the extension, in an `Rc`; the extension owns its
//! sort models, and a sort model its regions, each in an `Rc` so that they
//! can point back with `Weak`s (`d_th`, `d_thss`, `d_cf`), as their methods
//! read what owns them (docs/porting.md, "Mutual references"). What their
//! methods change is in `Cell`s, `RefCell`s and context-dependent objects.
//! The classes nested in cvc5 (`SortModel`, `SortModel::Region`,
//! `Region::RegionNodeInfo`, `RegionNodeInfo::DiseqList` and the two
//! decision strategies) are beside them, with the names cvc5's file gives
//! them by its typedefs. Where cvc5 iterates over a `std::map` of regions,
//! nodes or sort models while the loop changes others, eikon iterates over
//! a copy of its entries, which the loop does not change. The methods that
//! only trace (`debugPrint`) are omitted.
//!
//! `RegionNodeInfo` holds the disequalities of type 0, which the rest of the
//! file calls external, in its member `d_internal`, and those of type 1,
//! internal, in `d_external`, through cvc5's array `d_disequalities`; eikon
//! keeps the names, and `get` reads them as the array does.
//!
//! Sorting: `Region::check` sorts the new members of the test clique by
//! internal degree with `std::sort`, which leaves ties in libc++'s order;
//! eikon sorts stably (docs/porting.md, "Sorting leaves ties in their
//! order").
//!
//! Left out, for what safe mode cannot reach: the search for regions of the
//! same sort that sort inference would give (`--sort-inference` is expert,
//! and cvc5 sets it only to false), with `Region::frontKey`, which only it
//! uses; and the branch of `assertNode` for cardinality constraints when
//! `--uf-ss` is not `full`, as only the decision strategies of that mode
//! make them (safe mode refuses them in input). Kept, although safe mode
//! reaches them only with a second regular option, which it refuses (the
//! extension exists only with `--finite-model-find` or `--fmf-fun`): the
//! branches for `--uf-ss=no-minimal`, `--uf-ss-fair` off and
//! `--uf-ss-abort-card`. Left out, as nothing
//! reaches them (docs/cvc5-changes.md, "Code that nothing reaches"): in
//! SortModel, `d_totality_lems`, `d_sym_break_terms`, `d_sym_break_index`
//! and `d_cliques`, which nothing uses, `d_disequalities` and
//! `d_disequalities_index`, which nothing reads, `d_split_score` with
//! `setSplitScore`, `getNumRegions`, `areDisequal`, `getCardinality`,
//! `getType` and `hasCardinalityAsserted`, which nothing calls but tracing;
//! in Region, `getNumExternalDisequalities`, `sortExternalDegree` and
//! `gmcCount`; in CardinalityExtension, `d_card_assertions_eqv_lemma`,
//! `d_min_pos_tn_master_card` and `d_min_pos_tn_master_card_set`, which
//! nothing uses, `ensureEqc`, `ensureEqcRec`, `hasEqc` and `d_rel_eqc`,
//! which only an uncalled `ensureEqcRec` reaches, and `areDisequal`, both
//! `getCardinality`, `getTheory`'s callers that only trace, and `identify`,
//! which nothing calls.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::context::cdhashmap::{CDHashMap, iterator};
use crate::context::cdo::CDO;
use crate::context::context::Context;
use crate::expr::cardinality_constraint::{CardinalityConstraint, CombinedCardinalityConstraint};
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::options::uf_options::UfssMode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::logic_exception::LogicException;
use crate::theory::decision_manager::StrategyId;
use crate::theory::decision_strategy::{
    DecisionStrategy, DecisionStrategyFmf, DecisionStrategyFmf_data,
    DecisionStrategyFmf_getNextDecisionRequest, DecisionStrategyFmf_initialize,
};
use crate::theory::inference_id::InferenceId;
use crate::theory::theory::{EFFORT_FULL, EFFORT_LAST_CALL, EFFORT_STANDARD, Effort, Theory};
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::theory::theory_state::TheoryState;
use crate::theory::uf::equality_engine_iterator::EqClassesIterator;
use crate::theory::uf::theory_uf::TheoryUF;
use crate::theory::valuation::Valuation;
use crate::util::integer::Integer;
use crate::util::statistics_registry::StatisticsRegistry;
use crate::util::statistics_stats::IntStat;
use crate::{AlwaysAssert, Assert, DebugUnhandled, throw};

type NodeBoolMap = CDHashMap<Node, bool>;
type NodeIntMap = CDHashMap<Node, i32>;

/// disequality list for node
pub struct DiseqList {
    d_size: CDO<i32>,
    d_disequalities: NodeBoolMap,
}

impl DiseqList {
    pub fn new(c: &Context) -> Self {
        Self {
            d_size: CDO::new(c, Some(&0)),
            d_disequalities: CDHashMap::new(c),
        }
    }

    pub fn setDisequal(&self, n: &Node, valid: bool) {
        Assert!((!self.isSet(n)) || self.getDisequalityValue(n) != valid);
        self.d_disequalities.index(n).set(&valid);
        let size = *self.d_size.get();
        self.d_size.set(&(size + if valid { 1 } else { -1 }));
    }

    pub fn isSet(&self, n: &Node) -> bool {
        self.d_disequalities.find(n).is_some()
    }

    pub fn getDisequalityValue(&self, n: &Node) -> bool {
        Assert!(self.isSet(n));
        *self
            .d_disequalities
            .find(n)
            .expect("a disequality that is set")
            .get()
    }

    pub fn size(&self) -> i32 {
        *self.d_size.get()
    }

    pub fn begin(&self) -> iterator<Node, bool> {
        self.d_disequalities.begin()
    }
}

/// information stored about each node in region
pub struct RegionNodeInfo {
    d_internal: DiseqList,
    d_external: DiseqList,
    d_valid: CDO<bool>,
}

impl RegionNodeInfo {
    /// constructor
    pub fn new(c: &Context) -> Self {
        Self {
            d_internal: DiseqList::new(c),
            d_external: DiseqList::new(c),
            d_valid: CDO::new(c, Some(&true)),
        }
    }

    pub fn getNumDisequalities(&self) -> i32 {
        self.get(0).size() + self.get(1).size()
    }

    pub fn getNumExternalDisequalities(&self) -> i32 {
        self.get(0).size()
    }

    pub fn getNumInternalDisequalities(&self) -> i32 {
        self.get(1).size()
    }

    pub fn valid(&self) -> bool {
        *self.d_valid.get()
    }

    pub fn setValid(&self, valid: bool) {
        self.d_valid.set(&valid);
    }

    /// eikon: `d_disequalities[i]`, whose entry 0 is `d_internal` and entry 1
    /// `d_external` (see the header).
    pub fn get(&self, i: usize) -> &DiseqList {
        if i == 0 {
            &self.d_internal
        } else {
            &self.d_external
        }
    }
}

/// A partition of the current equality graph for which cliques
/// can occur internally.
pub struct Region {
    /// conflict find pointer
    d_cf: Weak<SortModel>,
    d_testCliqueSize: CDO<usize>,
    d_splitsSize: CDO<u32>,
    // a postulated clique
    d_testClique: NodeBoolMap,
    // disequalities needed for this clique to happen
    d_splits: NodeBoolMap,
    // number of valid representatives in this region
    d_reps_size: CDO<usize>,
    // total disequality size (external)
    d_total_diseq_external: CDO<u32>,
    // total disequality size (internal)
    d_total_diseq_internal: CDO<u32>,
    // region node infomation
    d_nodes: RefCell<BTreeMap<Node, Rc<RegionNodeInfo>>>,
    // whether region is valid
    d_valid: CDO<bool>,
}

/// `d_testClique.find(n) != d_testClique.end() && d_testClique[n]`, and
/// the same for the splits.
fn isTrue(m: &NodeBoolMap, n: &Node) -> bool {
    m.find(n).is_some_and(|e| *e.get())
}

impl Region {
    // constructor
    pub fn new(cf: &Weak<SortModel>, c: &Context) -> Self {
        Self {
            d_cf: cf.clone(),
            d_testCliqueSize: CDO::new(c, Some(&0)),
            d_splitsSize: CDO::new(c, Some(&0)),
            d_testClique: CDHashMap::new(c),
            d_splits: CDHashMap::new(c),
            d_reps_size: CDO::new(c, Some(&0)),
            d_total_diseq_external: CDO::new(c, Some(&0)),
            d_total_diseq_internal: CDO::new(c, Some(&0)),
            d_nodes: RefCell::new(BTreeMap::new()),
            d_valid: CDO::new(c, Some(&true)),
        }
    }

    /// eikon: the entries of `d_nodes`, from `begin()` to `end()`, copied.
    fn nodes(&self) -> Vec<(Node, Rc<RegionNodeInfo>)> {
        self.d_nodes
            .borrow()
            .iter()
            .map(|(n, rni)| (n.clone(), rni.clone()))
            .collect()
    }

    /// Returns a RegionInfo.
    pub fn getRegionInfo(&self, n: &Node) -> Rc<RegionNodeInfo> {
        Assert!(self.d_nodes.borrow().contains_key(n));
        self.d_nodes.borrow()[n].clone()
    }

    /// Returns whether or not d_valid is set in current context.
    pub fn valid(&self) -> bool {
        *self.d_valid.get()
    }

    /// Sets d_valid to the value valid in the current context.
    pub fn setValid(&self, valid: bool) {
        self.d_valid.set(&valid);
    }

    // get num reps
    pub fn getNumReps(&self) -> usize {
        *self.d_reps_size.get()
    }

    // get test clique size
    pub fn getTestCliqueSize(&self) -> usize {
        *self.d_testCliqueSize.get()
    }

    // has representative
    pub fn hasRep(&self, n: &Node) -> bool {
        self.d_nodes.borrow().get(n).is_some_and(|rni| rni.valid())
    }

    /// has splits
    pub fn hasSplits(&self) -> bool {
        *self.d_splitsSize.get() > 0
    }

    /// add rep
    pub fn addRep(&self, n: &Node) {
        self.setRep(n, true);
    }

    // take node from region
    pub fn takeNode(&self, r: &Region, n: &Node) {
        Assert!(!self.hasRep(n));
        Assert!(r.hasRep(n));
        // add representative
        self.setRep(n, true);
        // take disequalities from r
        let rni = r.d_nodes.borrow()[n].clone();
        for t in 0..2 {
            let del = rni.get(t);
            for it in del.begin() {
                if *it.get() {
                    let x = it.getKey().clone();
                    r.setDisequal(n, &x, t as i32, false);
                    if t == 0 {
                        if self.hasRep(&x) {
                            self.setDisequal(&x, n, 0, false);
                            self.setDisequal(&x, n, 1, true);
                            self.setDisequal(n, &x, 1, true);
                        } else {
                            self.setDisequal(n, &x, 0, true);
                        }
                    } else {
                        r.setDisequal(&x, n, 1, false);
                        r.setDisequal(&x, n, 0, true);
                        self.setDisequal(n, &x, 0, true);
                    }
                }
            }
        }
        // remove representative
        r.setRep(n, false);
    }

    // merge with other region
    pub fn combine(&self, r: &Region) {
        // take all nodes from r
        let rnodes = r.nodes();
        for (n, rni) in &rnodes {
            if rni.valid() {
                self.setRep(n, true);
            }
        }
        for (n, rni) in &rnodes {
            if rni.valid() {
                // take disequalities from r
                for t in 0..2 {
                    let del = rni.get(t);
                    for it2 in del.begin() {
                        if *it2.get() {
                            let x = it2.getKey().clone();
                            if t == 0 && self.hasRep(&x) {
                                self.setDisequal(&x, n, 0, false);
                                self.setDisequal(&x, n, 1, true);
                                self.setDisequal(n, &x, 1, true);
                            } else {
                                self.setDisequal(n, &x, t as i32, true);
                            }
                        }
                    }
                }
            }
        }
        r.d_valid.set(&false);
    }

    /// merge
    pub fn setEqual(&self, a: &Node, b: &Node) {
        Assert!(self.hasRep(a) && self.hasRep(b));
        let cf = self.d_cf.get();
        // move disequalities of b over to a
        let bni = self.d_nodes.borrow()[b].clone();
        for t in 0..2 {
            let del = bni.get(t);
            for it in del.begin() {
                if *it.get() {
                    let n = it.getKey().clone();
                    // get the region that contains the endpoint of the disequality b != ...
                    let nr = cf.region(cf.regionsMap(&n));
                    if !self.isDisequal(a, &n, t as i32) {
                        self.setDisequal(a, &n, t as i32, true);
                        nr.setDisequal(&n, a, t as i32, true);
                    }
                    self.setDisequal(b, &n, t as i32, false);
                    nr.setDisequal(&n, b, t as i32, false);
                }
            }
        }
        // remove b from representatives
        self.setRep(b, false);
    }

    // set n1 != n2 to value 'valid', type is whether it is internal/external
    pub fn setDisequal(&self, n1: &Node, n2: &Node, r#type: i32, valid: bool) {
        if self.isDisequal(n1, n2, r#type) != valid {
            // DO_THIS: make assertion
            let n1i = self.d_nodes.borrow()[n1].clone();
            n1i.get(r#type as usize).setDisequal(n2, valid);
            if r#type == 0 {
                let e = *self.d_total_diseq_external.get();
                self.d_total_diseq_external.set(&if valid {
                    e.wrapping_add(1)
                } else {
                    e.wrapping_sub(1)
                });
            } else {
                let i = *self.d_total_diseq_internal.get();
                self.d_total_diseq_internal.set(&if valid {
                    i.wrapping_add(1)
                } else {
                    i.wrapping_sub(1)
                });
                if valid {
                    // if they are both a part of testClique, then remove split
                    if isTrue(&self.d_testClique, n1) && isTrue(&self.d_testClique, n2) {
                        let eq = n1.getNodeManager().mkNode(Kind::EQUAL, (n1, n2));
                        if isTrue(&self.d_splits, &eq) {
                            self.d_splits.index(&eq).set(&false);
                            let s = *self.d_splitsSize.get();
                            self.d_splitsSize.set(&(s.wrapping_sub(1)));
                        }
                    }
                }
            }
        }
    }

    /// set rep
    fn setRep(&self, n: &Node, valid: bool) {
        Assert!(self.hasRep(n) != valid);
        if valid && !self.d_nodes.borrow().contains_key(n) {
            let cf = self.d_cf.get();
            let thss = cf.d_thss.get();
            let rni = Rc::new(RegionNodeInfo::new(&thss.base.context()));
            self.d_nodes.borrow_mut().insert(n.clone(), rni);
        }
        let rni = self.d_nodes.borrow()[n].clone();
        rni.setValid(valid);
        let s = *self.d_reps_size.get();
        self.d_reps_size.set(&if valid {
            s.wrapping_add(1)
        } else {
            s.wrapping_sub(1)
        });
        // removing a member of the test clique from this region
        if isTrue(&self.d_testClique, n) {
            Assert!(!valid);
            self.d_testClique.index(n).set(&false);
            let s = *self.d_testCliqueSize.get();
            self.d_testCliqueSize.set(&(s.wrapping_sub(1)));
            // remove all splits involving n
            for it in self.d_splits.begin() {
                if *it.get() {
                    let k = it.getKey();
                    if k[0] == *n || k[1] == *n {
                        it.set(&false);
                        let s = *self.d_splitsSize.get();
                        self.d_splitsSize.set(&(s.wrapping_sub(1)));
                    }
                }
            }
        }
    }

    // is disequal
    pub fn isDisequal(&self, n1: &Node, n2: &Node, r#type: i32) -> bool {
        let n1i = self.d_nodes.borrow()[n1].clone();
        let del = n1i.get(r#type as usize);
        del.isSet(n2) && del.getDisequalityValue(n2)
    }

    /// get must merge
    pub fn getMustCombine(&self, cardinality: i32) -> bool {
        if *self.d_total_diseq_external.get() >= cardinality as u32 {
            // The number of external disequalities is greater than or equal to
            // cardinality.  Thus, a clique of size cardinality+1 may exist
            // between nodes in d_regions[i] and other regions Check if this is
            // actually the case: must have n nodes with outgoing degree
            //(cardinality+1-n) for some n>0
            let mut degrees: Vec<i32> = Vec::new();
            for (_, rni) in self.nodes() {
                if rni.valid() && rni.getNumDisequalities() >= cardinality {
                    let outDeg = rni.getNumExternalDisequalities();
                    if outDeg >= cardinality {
                        // we have 1 node of degree greater than (cardinality)
                        return true;
                    } else if outDeg >= 1 {
                        degrees.push(outDeg);
                        if degrees.len() as i32 >= cardinality {
                            // we have (cardinality) nodes of degree 1
                            return true;
                        }
                    }
                }
            }
            // this should happen relatively infrequently....
            degrees.sort();
            for (i, d) in degrees.iter().enumerate() {
                if *d >= cardinality + 1 - (degrees.len() as i32 - i as i32) {
                    return true;
                }
            }
        }
        false
    }

    /// check for cliques
    pub fn check(&self, level: Effort, cardinality: i32, clique: &mut Vec<Node>) -> bool {
        let reps_size = *self.d_reps_size.get();
        if reps_size > cardinality as u32 as usize {
            if *self.d_total_diseq_internal.get() as usize
                == reps_size.wrapping_mul(reps_size.wrapping_sub(1))
            {
                if reps_size > 1 {
                    // quick clique check, all reps form a clique
                    for (n, rni) in self.nodes() {
                        if rni.valid() {
                            clique.push(n);
                        }
                    }
                    return true;
                } else {
                    return false;
                }
            } else if level == EFFORT_FULL {
                // build test clique, up to size cardinality+1
                if *self.d_testCliqueSize.get() <= cardinality as u32 as usize {
                    let mut newClique: Vec<Node> = Vec::new();
                    if *self.d_testCliqueSize.get() < cardinality as u32 as usize {
                        for (n, rni) in self.nodes() {
                            // if not in the test clique, add it to the set of new members
                            if rni.valid() && !isTrue(&self.d_testClique, &n) {
                                newClique.push(n);
                            }
                        }
                        // choose remaining nodes with the highest degrees
                        // eikon: sorted stably (see the header).
                        newClique.sort_by(|i, j| {
                            self.getRegionInfo(j)
                                .getNumInternalDisequalities()
                                .cmp(&self.getRegionInfo(i).getNumInternalDisequalities())
                        });
                        let offset = (cardinality as usize - *self.d_testCliqueSize.get()) + 1;
                        newClique.truncate(offset);
                    } else {
                        // scan for the highest degree
                        let mut maxDeg: i32 = -1;
                        let mut maxNode = Node::null();
                        for (n, rni) in self.nodes() {
                            // if not in the test clique, add it to the set of new members
                            if rni.valid()
                                && !isTrue(&self.d_testClique, &n)
                                && rni.getNumInternalDisequalities() > maxDeg
                            {
                                maxDeg = rni.getNumInternalDisequalities();
                                maxNode = n;
                            }
                        }
                        Assert!(maxNode != Node::null());
                        newClique.push(maxNode);
                    }
                    // check splits internal to new members
                    for j in 0..newClique.len() {
                        for k in (j + 1)..newClique.len() {
                            if !self.isDisequal(&newClique[j], &newClique[k], 1) {
                                let at_j = &newClique[j];
                                let at_k = &newClique[k];
                                let j_eq_k =
                                    at_j.getNodeManager().mkNode(Kind::EQUAL, (at_j, at_k));
                                self.d_splits.index(&j_eq_k).set(&true);
                                let s = *self.d_splitsSize.get();
                                self.d_splitsSize.set(&(s.wrapping_add(1)));
                            }
                        }
                        // check disequalities with old members
                        for it in self.d_testClique.begin() {
                            if *it.get() && !self.isDisequal(it.getKey(), &newClique[j], 1) {
                                let at_it = it.getKey();
                                let at_j = &newClique[j];
                                let it_eq_j = at_it.eqNode(&TNode::from(at_j));
                                self.d_splits.index(&it_eq_j).set(&true);
                                let s = *self.d_splitsSize.get();
                                self.d_splitsSize.set(&(s.wrapping_add(1)));
                            }
                        }
                    }
                    // add new clique members to test clique
                    for n in &newClique {
                        self.d_testClique.index(n).set(&true);
                        let s = *self.d_testCliqueSize.get();
                        self.d_testCliqueSize.set(&(s + 1));
                    }
                }
                // Check if test clique has larger size than cardinality, and
                // forms a clique.
                if *self.d_testCliqueSize.get() >= (cardinality + 1) as u32 as usize
                    && *self.d_splitsSize.get() == 0
                {
                    // test clique is a clique
                    for it in self.d_testClique.begin() {
                        if *it.get() {
                            clique.push(it.getKey().clone());
                        }
                    }
                    return true;
                }
            }
        }
        false
    }
}

/// Decision strategy for cardinality constraints. This asserts
/// the minimal constraint positively in the SAT context. For details, see
/// Section 6.3 of Reynolds et al, "Constraint Solving for Finite Model
/// Finding in SMT Solvers", TPLP 2017.
pub struct CardinalityDecisionStrategy {
    base: DecisionStrategyFmf_data,
    /// The type we are considering cardinality constraints for
    d_type: TypeNode,
}

impl CardinalityDecisionStrategy {
    pub fn new(env: &Rc<Env>, r#type: &TypeNode, valuation: &Valuation) -> Self {
        Self {
            base: DecisionStrategyFmf_data::new(env, valuation),
            d_type: r#type.clone(),
        }
    }
}

impl DecisionStrategy for CardinalityDecisionStrategy {
    fn initialize(&self) {
        DecisionStrategyFmf_initialize(self);
    }

    fn getNextDecisionRequest(&self) -> Node {
        DecisionStrategyFmf_getNextDecisionRequest(self)
    }

    /// identify
    fn identify(&self) -> String {
        String::from("uf_card")
    }
}

impl DecisionStrategyFmf for CardinalityDecisionStrategy {
    fn DecisionStrategyFmf_data(&self) -> &DecisionStrategyFmf_data {
        &self.base
    }

    /// make literal (the i^th combined cardinality literal)
    fn mkLiteral(&self, i: u32) -> Node {
        let nm = self.base.base.nodeManager();
        let cco = nm.mkConst(&CardinalityConstraint::new(
            &self.d_type,
            &Integer::from(i + 1),
        ));
        nm.mkNode(Kind::CARDINALITY_CONSTRAINT, cco)
    }
}

/// Information for incremental conflict/clique finding for a
/// particular sort.
pub struct SortModel {
    base: EnvObj,
    /// eikon: this, for the regions' pointer to it.
    d_this: Weak<SortModel>,
    /// the type this model is for
    d_type: TypeNode,
    /// Reference to the state object
    d_state: Weak<dyn TheoryState>,
    /// Reference to the inference manager
    d_im: Weak<dyn TheoryInferenceManager>,
    /// Pointer to the cardinality extension that owns this.
    d_thss: Weak<CardinalityExtension>,
    /// regions used to d_region_index
    d_regions_index: CDO<usize>,
    /// vector of regions
    d_regions: RefCell<Vec<Rc<Region>>>,
    /// map from Nodes to index of d_regions they exist in, -1 means invalid
    d_regions_map: NodeIntMap,
    /// number of representatives in all regions
    d_reps: CDO<u32>,
    /// cardinality
    d_cardinality: CDO<u32>,
    /// cardinality literals
    d_cardinality_literal: RefCell<BTreeMap<u32, Node>>,
    /// whether a positive cardinality constraint has been asserted
    d_hasCard: CDO<bool>,
    /// maximum negatively asserted cardinality
    d_maxNegCard: CDO<u32>,
    /// list of fresh representatives allocated
    d_fresh_aloc_reps: RefCell<Vec<Node>>,
    /// whether we are initialized
    d_initialized: CDO<bool>,
    /// cardinality decision strategy
    d_c_dec_strat: Option<Rc<CardinalityDecisionStrategy>>,
}

impl SortModel {
    pub fn new(
        env: &Rc<Env>,
        tn: &TypeNode,
        state: &Weak<dyn TheoryState>,
        im: &Weak<dyn TheoryInferenceManager>,
        thss: &Rc<CardinalityExtension>,
    ) -> Rc<Self> {
        let base = EnvObj::new(env);
        let context = thss.base.context();
        let userContext = thss.base.userContext();
        let mut d_c_dec_strat = None;
        if base.options().borrow().uf().ufssMode == UfssMode::FULL {
            // Register the strategy with the decision manager of the theory.
            // We are guaranteed that the decision manager is ready since we
            // construct this module during TheoryUF::finishInit.
            d_c_dec_strat = Some(Rc::new(CardinalityDecisionStrategy::new(
                &thss.base.env(),
                tn,
                thss.getTheory().getValuation(),
            )));
        }
        Rc::new_cyclic(|this| Self {
            base,
            d_this: this.clone(),
            d_type: tn.clone(),
            d_state: state.clone(),
            d_im: im.clone(),
            d_thss: Rc::downgrade(thss),
            d_regions_index: CDO::new(&context, Some(&0)),
            d_regions: RefCell::new(Vec::new()),
            d_regions_map: CDHashMap::new(&context),
            d_reps: CDO::new(&context, Some(&0)),
            d_cardinality: CDO::new(&context, Some(&1)),
            d_cardinality_literal: RefCell::new(BTreeMap::new()),
            d_hasCard: CDO::new(&context, Some(&false)),
            d_maxNegCard: CDO::new(&context, Some(&0)),
            d_fresh_aloc_reps: RefCell::new(Vec::new()),
            d_initialized: CDO::new(&userContext, Some(&false)),
            d_c_dec_strat,
        })
    }

    /// eikon: `d_regions[ri]`.
    fn region(&self, ri: i32) -> Rc<Region> {
        self.d_regions.borrow()[ri as usize].clone()
    }

    /// eikon: `d_regions_map[n]`, which inserts 0 for a node not in the map,
    /// as cvc5's `operator[]` does.
    fn regionsMap(&self, n: &Node) -> i32 {
        *self.d_regions_map.index(n).get()
    }

    /// is valid
    fn isValid(&self, ri: i32) -> bool {
        ri >= 0 && (ri as usize) < *self.d_regions_index.get() && self.region(ri).valid()
    }

    /// get maximum negative cardinality
    pub fn getMaximumNegativeCardinality(&self) -> u32 {
        *self.d_maxNegCard.get()
    }

    /// initialize
    pub fn initialize(&self) {
        if let Some(strat) = &self.d_c_dec_strat
            && !*self.d_initialized.get()
        {
            self.d_initialized.set(&true);
            // Strategy is user-context-dependent, since it is in sync with
            // user-context-dependent flag d_initialized.
            let ds: Rc<dyn DecisionStrategy> = strat.clone();
            self.d_im
                .get()
                .getDecisionManager()
                .expect("a decision manager")
                .registerStrategy(StrategyId::STRAT_UF_CARD, &ds, None);
        }
    }

    /// new node
    pub fn newEqClass(&self, n: &Node) {
        if !self.d_state.get().isInConflict() && self.d_regions_map.find(n).is_none() {
            let index = *self.d_regions_index.get();
            self.d_regions_map.index(n).set(&(index as i32));
            if index < self.d_regions.borrow().len() {
                let r = self.region(index as i32);
                r.setValid(true);
                Assert!(r.getNumReps() == 0);
            } else {
                let context = self.d_thss.get().base.context();
                let r = Rc::new(Region::new(&self.d_this, &context));
                self.d_regions.borrow_mut().push(r);
            }
            self.region(index as i32).addRep(n);
            self.d_regions_index.set(&(index + 1));

            let reps = *self.d_reps.get();
            self.d_reps.set(&(reps + 1));
        }
    }

    /// merge
    pub fn merge(&self, a: &Node, b: &Node) {
        if self.d_state.get().isInConflict() {
            return;
        }
        if a != b {
            Assert!(self.d_regions_map.find(a).is_some());
            Assert!(self.d_regions_map.find(b).is_some());
            let ai = self.regionsMap(a);
            let bi = self.regionsMap(b);
            if ai != bi {
                if self.region(ai).getNumReps() == 1 {
                    let ri = self.combineRegions(bi, ai);
                    self.region(ri).setEqual(a, b);
                    self.checkRegion(ri, None);
                } else if self.region(bi).getNumReps() == 1 {
                    let ri = self.combineRegions(ai, bi);
                    self.region(ri).setEqual(a, b);
                    self.checkRegion(ri, None);
                } else {
                    // Either move a to d_regions[bi], or b to d_regions[ai].
                    let a_region_info = self.region(ai).getRegionInfo(a);
                    let b_region_info = self.region(bi).getRegionInfo(b);
                    let aex = a_region_info.getNumInternalDisequalities()
                        - self.getNumDisequalitiesToRegion(a, bi);
                    let bex = b_region_info.getNumInternalDisequalities()
                        - self.getNumDisequalitiesToRegion(b, ai);
                    // Based on which would produce the fewest number of
                    // external disequalities.
                    if aex < bex {
                        self.moveNode(a, bi);
                        self.region(bi).setEqual(a, b);
                    } else {
                        self.moveNode(b, ai);
                        self.region(ai).setEqual(a, b);
                    }
                    self.checkRegion(ai, None);
                    self.checkRegion(bi, None);
                }
            } else {
                self.region(ai).setEqual(a, b);
                self.checkRegion(ai, None);
            }
            self.d_regions_map.index(b).set(&-1);
        }
        let reps = *self.d_reps.get();
        self.d_reps.set(&reps.wrapping_sub(1));
    }

    /// assert terms are disequal
    pub fn assertDisequal(&self, a: &Node, b: &Node, _reason: &Node) {
        if self.d_state.get().isInConflict() {
            return;
        }
        // if they are not already disequal
        let ee = self
            .d_thss
            .get()
            .getTheory()
            .getEqualityEngine()
            .expect("an equality engine");
        let a = Node::from(&ee.getRepresentative(&TNode::from(a)));
        let b = Node::from(&ee.getRepresentative(&TNode::from(b)));
        let ai = self.regionsMap(&a);
        let bi = self.regionsMap(&b);
        if self.region(ai).isDisequal(&a, &b, i32::from(ai == bi)) {
            // already disequal
            return;
        }
        // eikon: the list of all disequalities, which nothing reads, is left
        // out (see the header).
        // now, add disequalities to regions
        Assert!(self.d_regions_map.find(&a).is_some());
        Assert!(self.d_regions_map.find(&b).is_some());
        if ai == bi {
            // internal disequality
            self.region(ai).setDisequal(&a, &b, 1, true);
            self.region(ai).setDisequal(&b, &a, 1, true);
            // do not need to check if it needs to combine (no new ext. disequalities)
            self.checkRegion(ai, Some(false));
        } else {
            // external disequality
            self.region(ai).setDisequal(&a, &b, 0, true);
            self.region(bi).setDisequal(&b, &a, 0, true);
            self.checkRegion(ai, None);
            self.checkRegion(bi, None);
        }
    }

    /// check
    pub fn check(&self, level: Effort) {
        Assert!(self.base.options().borrow().uf().ufssMode == UfssMode::FULL);
        if !*self.d_hasCard.get() && self.d_state.get().isInConflict() {
            // not necessary to check
            return;
        }
        if *self.d_reps.get() <= *self.d_cardinality.get() {
            return;
        }
        // first check if we can generate a clique conflict
        // do a check within each region
        for i in 0..*self.d_regions_index.get() {
            let r = self.region(i as i32);
            if r.valid() {
                let mut clique: Vec<Node> = Vec::new();
                if r.check(level, *self.d_cardinality.get() as i32, &mut clique) {
                    // add clique lemma
                    self.addCliqueLemma(&mut clique);
                    return;
                }
            }
        }
        // do splitting on demand
        let mut addedLemma = false;
        if level == EFFORT_FULL {
            // see if we have any recommended splits from large regions
            for i in 0..*self.d_regions_index.get() {
                let r = self.region(i as i32);
                if r.valid() && r.getNumReps() > *self.d_cardinality.get() as usize {
                    let sp = self.addSplit(&r);
                    if sp == 1 {
                        addedLemma = true;
                    } else if sp == -1 {
                        self.check(level);
                        return;
                    }
                }
            }
        }
        // If no added lemmas, force continuation via combination of regions.
        if level != EFFORT_FULL || addedLemma {
            return;
        }
        // check at full effort
        // eikon: the search for regions of the same inferred sort is left out
        // (see the header).
        let mut recheck = false;
        // naive strategy, force region combination involving the first
        // valid region
        for i in 0..*self.d_regions_index.get() {
            if self.region(i as i32).valid() {
                self.forceCombineRegion(i as i32, Some(false));
                recheck = true;
                break;
            }
        }
        if recheck {
            self.check(level);
        }
    }

    /// presolve
    pub fn presolve(&self) {
        self.d_initialized.set(&false);
    }

    /// get number of disequalities from node n to region ri
    fn getNumDisequalitiesToRegion(&self, n: &Node, ri: i32) -> i32 {
        let ni = self.regionsMap(n);
        let mut counter = 0;
        let rni = self.region(ni).getRegionInfo(n);
        let del = rni.get(0);
        for it in del.begin() {
            if *it.get() && self.regionsMap(it.getKey()) == ri {
                counter += 1;
            }
        }
        counter
    }

    /// get number of disequalities from Region r to other regions
    fn getDisequalitiesToRegions(&self, ri: i32, regions_diseq: &mut BTreeMap<i32, i32>) {
        let region = self.region(ri);
        for (_, rni) in region.nodes() {
            if rni.valid() {
                let del = rni.get(0);
                for it2 in del.begin() {
                    if *it2.get() {
                        let r = self.regionsMap(it2.getKey());
                        Assert!(self.isValid(r));
                        *regions_diseq.entry(r).or_insert(0) += 1;
                    }
                }
            }
        }
    }

    /// assert cardinality
    pub fn assertCardinality(&self, c: u32, val: bool) {
        let state = self.d_state.get();
        if !state.isInConflict() {
            Assert!(c > 0);
            let _cl = self.getCardinalityLiteral(c);
            if val {
                let doCheckRegions = !*self.d_hasCard.get();
                let prevHasCard = *self.d_hasCard.get();
                self.d_hasCard.set(&true);
                if !prevHasCard || c < *self.d_cardinality.get() {
                    self.d_cardinality.set(&c);
                    self.simpleCheckCardinality();
                    if state.isInConflict() {
                        return;
                    }
                }
                // should check all regions now
                if doCheckRegions {
                    for i in 0..*self.d_regions_index.get() {
                        if self.region(i as i32).valid() {
                            self.checkRegion(i as i32, None);
                            if state.isInConflict() {
                                return;
                            }
                        }
                    }
                }
                // we assert it positively, if its beyond the bound, abort
                let ufssAbortCardinality = self.base.options().borrow().uf().ufssAbortCardinality;
                if ufssAbortCardinality >= 0 && c >= ufssAbortCardinality as u32 {
                    throw!(LogicException::new(format!(
                        "Maximum cardinality ({ufssAbortCardinality})  for finite model finding \
                         exceeded.\n"
                    )));
                }
            } else if c > *self.d_maxNegCard.get() {
                self.d_maxNegCard.set(&c);
                self.simpleCheckCardinality();
            }
        }
    }

    /// check if we need to combine region ri
    fn checkRegion(&self, ri: i32, checkCombine: Option<bool>) {
        let checkCombine = checkCombine.unwrap_or(true);
        if self.isValid(ri) && *self.d_hasCard.get() {
            Assert!(*self.d_cardinality.get() > 0);
            if checkCombine
                && self
                    .region(ri)
                    .getMustCombine(*self.d_cardinality.get() as i32)
            {
                let riNew = self.forceCombineRegion(ri, Some(true));
                if riNew >= 0 {
                    self.checkRegion(riNew, Some(checkCombine));
                }
            }
            // now check if region is in conflict
            let mut clique: Vec<Node> = Vec::new();
            if self.region(ri).check(
                EFFORT_STANDARD,
                *self.d_cardinality.get() as i32,
                &mut clique,
            ) {
                // explain clique
                self.addCliqueLemma(&mut clique);
            }
        }
    }

    /// force combine region
    fn forceCombineRegion(&self, ri: i32, useDensity: Option<bool>) -> i32 {
        let useDensity = useDensity.unwrap_or(true);
        if !useDensity {
            for i in 0..*self.d_regions_index.get() as i32 {
                if ri != i && self.region(i).valid() {
                    return self.combineRegions(ri, i);
                }
            }
            -1
        } else {
            // this region must merge with another
            // take region with maximum disequality density
            let mut maxScore: f64 = 0.0;
            let mut maxRegion: i32 = -1;
            let mut regions_diseq: BTreeMap<i32, i32> = BTreeMap::new();
            self.getDisequalitiesToRegions(ri, &mut regions_diseq);
            for (&r, &n) in &regions_diseq {
                Assert!(r != ri);
                Assert!(self.isValid(r));
                Assert!(self.region(r).getNumReps() > 0);
                let tempScore = f64::from(n) / self.region(r).getNumReps() as f64;
                if tempScore > maxScore {
                    maxRegion = r;
                    maxScore = tempScore;
                }
            }
            if maxRegion != -1 {
                return self.combineRegions(ri, maxRegion);
            }
            -1
        }
    }

    /// merge regions
    fn combineRegions(&self, ai: i32, bi: i32) -> i32 {
        Assert!(self.isValid(ai) && self.isValid(bi));
        let region_bi = self.region(bi);
        for (n, rni) in region_bi.nodes() {
            if rni.valid() {
                self.d_regions_map.index(&n).set(&ai);
            }
        }
        // update regions disequal DO_THIS?
        self.region(ai).combine(&region_bi);
        region_bi.setValid(false);
        ai
    }

    /// move node n to region ri
    fn moveNode(&self, n: &Node, ri: i32) {
        Assert!(self.isValid(self.regionsMap(n)));
        Assert!(self.isValid(ri));
        // move node to region ri
        let from = self.region(self.regionsMap(n));
        self.region(ri).takeNode(&from, n);
        self.d_regions_map.index(n).set(&ri);
    }

    /// Add splits. Returns
    ///   0 = no split,
    ///  -1 = entailed disequality added, or
    ///   1 = split added.
    fn addSplit(&self, r: &Region) -> i32 {
        let mut s = Node::null();
        if r.hasSplits() {
            // take the first split you find
            for it in r.d_splits.begin() {
                if *it.get() {
                    s = it.getKey().clone();
                    break;
                }
            }
            Assert!(s != Node::null());
        }
        if !s.isNull() {
            // add lemma to output channel
            Assert!(s.getKind() == Kind::EQUAL);
            let ss = self.base.rewrite(&TNode::from(&s));
            if ss.getKind() != Kind::EQUAL {
                let nm = self.base.nodeManager();
                let b_t = nm.mkConst(&true);
                let b_f = nm.mkConst(&false);
                if ss == b_f {
                    self.assertDisequal(&Node::from(&s[0]), &Node::from(&s[1]), &b_t);
                    return -1;
                }
                if ss == b_t {
                    AlwaysAssert!(false, "Bad split {}", s.toString());
                }
            }
            // split on the equality s
            let lem = self
                .base
                .nodeManager()
                .mkNode(Kind::OR, (&ss, &ss.negate()));
            // send lemma, with caching
            let im = self.d_im.get();
            if im.lemma(&TNode::from(&lem), InferenceId::UF_CARD_SPLIT, None) {
                // tell the sat solver to explore the equals branch first
                im.preferPhase(&TNode::from(&ss), true);
                self.d_thss.get().d_statistics.d_split_lemmas.inc();
            }
            1
        } else {
            0
        }
    }

    /// add clique lemma
    fn addCliqueLemma(&self, clique: &mut Vec<Node>) {
        Assert!(*self.d_hasCard.get());
        Assert!(*self.d_cardinality.get() > 0);
        let cardinality = *self.d_cardinality.get();
        while clique.len() > cardinality as usize + 1 {
            clique.pop();
        }
        // add as lemma
        let mut eqs: Vec<Node> = Vec::new();
        for i in 0..clique.len() {
            for j in 0..i {
                eqs.push(clique[i].eqNode(&TNode::from(&clique[j])));
            }
        }
        eqs.push(self.d_cardinality_literal.borrow()[&cardinality].notNode());
        let lem = self.base.nodeManager().mkNode(Kind::OR, &eqs);
        // send lemma, with caching
        if self
            .d_im
            .get()
            .lemma(&TNode::from(&lem), InferenceId::UF_CARD_CLIQUE, None)
        {
            self.d_thss.get().d_statistics.d_clique_lemmas.inc();
        }
    }

    /// simple check cardinality
    fn simpleCheckCardinality(&self) {
        let maxNegCard = *self.d_maxNegCard.get();
        let cardinality = *self.d_cardinality.get();
        if maxNegCard != 0 && *self.d_hasCard.get() && cardinality < maxNegCard {
            let lem = self.base.nodeManager().mkNode(
                Kind::AND,
                &[
                    self.getCardinalityLiteral(cardinality),
                    self.getCardinalityLiteral(maxNegCard).negate(),
                ],
            );
            self.d_im
                .get()
                .conflict(&TNode::from(&lem), InferenceId::UF_CARD_SIMPLE_CONFLICT);
        }
    }

    /// Check at last call effort. This will verify that the model is minimal.
    /// This return lemmas if there are terms in the model that the cardinality
    /// extension was not notified of.
    ///
    /// @return false if current model is not minimal. In this case, lemmas are
    /// sent on the output channel of the UF theory.
    pub fn checkLastCall(&self) -> bool {
        let m = self.d_state.get().getModel().expect("a model");
        let nReps = m.getRepSetPtr().getNumRepresentatives(&self.d_type);
        let maxNegCard = *self.d_maxNegCard.get();
        if nReps != maxNegCard as usize + 1 && maxNegCard as usize >= nReps {
            while self.d_fresh_aloc_reps.borrow().len() <= maxNegCard as usize {
                let nn = NodeManager::mkDummySkolem(
                    &format!("r_{}", self.d_type.toString()),
                    &self.d_type,
                    None,
                );
                self.d_fresh_aloc_reps.borrow_mut().push(nn);
            }
            if maxNegCard == 0 {
                let rep = self.d_fresh_aloc_reps.borrow()[0].clone();
                m.getRepSetPtr()
                    .d_type_reps
                    .entry(self.d_type.clone())
                    .or_default()
                    .push(rep);
            } else {
                // must add lemma
                let mut force_cl: Vec<Node> = Vec::new();
                {
                    let reps = self.d_fresh_aloc_reps.borrow();
                    for i in 0..=maxNegCard as usize {
                        for j in (i + 1)..=maxNegCard as usize {
                            force_cl.push(reps[i].eqNode(&TNode::from(&reps[j])).negate());
                        }
                    }
                }
                let cl = self.getCardinalityLiteral(maxNegCard);
                let nm = self.base.nodeManager();
                let lem = nm.mkNode(Kind::OR, (&cl, &nm.mkAnd(&force_cl)));
                self.d_im.get().lemma(
                    &TNode::from(&lem),
                    InferenceId::UF_CARD_ENFORCE_NEGATIVE,
                    None,
                );
                return false;
            }
        }
        true
    }

    /// get cardinality literal
    pub fn getCardinalityLiteral(&self, c: u32) -> Node {
        Assert!(c > 0);
        if let Some(lit) = self.d_cardinality_literal.borrow().get(&c) {
            return lit.clone();
        }
        // get the literal from the decision strategy
        let lit = self
            .d_c_dec_strat
            .as_ref()
            .expect("the cardinality decision strategy")
            .getLiteral(c - 1);
        self.d_cardinality_literal
            .borrow_mut()
            .insert(c, lit.clone());

        // return the literal
        lit
    }
}

/// This module implements a theory solver for UF with cardinality constraints.
/// For high level details, see Reynolds et al "Finite Model Finding in SMT",
/// CAV 2013, or Reynolds dissertation "Finite Model Finding in Satisfiability
/// Modulo Theories".
pub struct CardinalityExtension {
    base: EnvObj,
    /// eikon: this, for the sort models' pointer to it.
    d_this: Weak<CardinalityExtension>,
    /// statistics class
    pub d_statistics: Statistics,
    /// Reference to the state object
    d_state: Weak<dyn TheoryState>,
    /// Reference to the inference manager
    d_im: Weak<dyn TheoryInferenceManager>,
    /// theory uf pointer
    d_th: Weak<TheoryUF>,
    /// rep model structure, one for each type
    d_rep_model: RefCell<BTreeMap<TypeNode, Rc<SortModel>>>,
    /// minimum positive combined cardinality
    d_min_pos_com_card: CDO<u32>,
    /// Whether the field above has been set
    d_min_pos_com_card_set: CDO<bool>,
    /// combined cardinality decision strategy
    d_cc_dec_strat: Option<Rc<CombinedCardinalityDecisionStrategy>>,
    /// Have we initialized combined cardinality?
    d_initializedCombinedCardinality: CDO<bool>,
}

pub struct Statistics {
    pub d_clique_conflicts: IntStat,
    pub d_clique_lemmas: IntStat,
    pub d_split_lemmas: IntStat,
    pub d_max_model_size: IntStat,
}

impl CardinalityExtension {
    pub fn new(
        env: &Rc<Env>,
        state: &Weak<dyn TheoryState>,
        im: &Weak<dyn TheoryInferenceManager>,
        th: &Weak<TheoryUF>,
    ) -> Rc<Self> {
        let base = EnvObj::new(env);
        let d_statistics = Statistics::new(&base.statisticsRegistry());
        let context = base.context();
        let userContext = base.userContext();
        let mut d_cc_dec_strat = None;
        {
            let opts = base.options();
            let opts = opts.borrow();
            if opts.uf().ufssMode == UfssMode::FULL && opts.uf().ufssFairness {
                // Register the strategy with the decision manager of the theory.
                // We are guaranteed that the decision manager is ready since we
                // construct this module during TheoryUF::finishInit.
                d_cc_dec_strat = Some(Rc::new(CombinedCardinalityDecisionStrategy::new(
                    env,
                    th.get().getValuation(),
                )));
            }
        }
        Rc::new_cyclic(|this| Self {
            base,
            d_this: this.clone(),
            d_statistics,
            d_state: state.clone(),
            d_im: im.clone(),
            d_th: th.clone(),
            d_rep_model: RefCell::new(BTreeMap::new()),
            d_min_pos_com_card: CDO::new(&context, Some(&0)),
            d_min_pos_com_card_set: CDO::new(&context, Some(&false)),
            d_cc_dec_strat,
            d_initializedCombinedCardinality: CDO::new(&userContext, Some(&false)),
        })
    }

    /// get theory
    pub fn getTheory(&self) -> Rc<TheoryUF> {
        self.d_th.get()
    }

    /// eikon: the sort models, from `d_rep_model.begin()` to `end()`, copied.
    fn sortModels(&self) -> Vec<Rc<SortModel>> {
        self.d_rep_model.borrow().values().cloned().collect()
    }

    /// new node
    pub fn newEqClass(&self, a: &Node) {
        if let Some(c) = self.getSortModel(a) {
            c.newEqClass(a);
        }
    }

    /// merge
    pub fn merge(&self, a: &Node, b: &Node) {
        // TODO: ensure they are relevant
        if let Some(c) = self.getSortModel(a) {
            c.merge(a, b);
        }
    }

    /// assert terms are disequal
    pub fn assertDisequal(&self, a: &Node, b: &Node, reason: &Node) {
        if let Some(c) = self.getSortModel(a) {
            c.assertDisequal(a, b, reason);
        }
    }

    /// assert node
    pub fn assertNode(&self, n: &Node, _isDecision: bool) {
        let polarity = n.getKind() != Kind::NOT;
        let lit = if polarity {
            n.clone()
        } else {
            Node::from(&n[0])
        };
        // eikon: the branch for a mode other than full is left out (see the
        // header).
        if self.base.options().borrow().uf().ufssMode == UfssMode::FULL {
            if lit.getKind() == Kind::CARDINALITY_CONSTRAINT {
                let cc = lit
                    .getOperator()
                    .getConst::<CardinalityConstraint>()
                    .clone();
                let tn = cc.getType().clone();
                Assert!(tn.isUninterpretedSort());
                let rm = self
                    .d_rep_model
                    .borrow()
                    .get(&tn)
                    .cloned()
                    .expect("a sort model for the type of the constraint");
                let nCard = cc.getUpperBound().getUnsignedInt();
                rm.assertCardinality(nCard, polarity);
                // check if combined cardinality is violated
                self.checkCombinedCardinality();
            } else if lit.getKind() == Kind::COMBINED_CARDINALITY_CONSTRAINT && polarity {
                // safe to assume int here
                let nCard = lit
                    .getOperator()
                    .getConst::<CombinedCardinalityConstraint>()
                    .getUpperBound()
                    .getUnsignedInt();
                if !*self.d_min_pos_com_card_set.get() || nCard < *self.d_min_pos_com_card.get() {
                    self.d_min_pos_com_card_set.set(&true);
                    self.d_min_pos_com_card.set(&nCard);
                    self.checkCombinedCardinality();
                }
            }
        }
    }

    /// check
    pub fn check(&self, level: Effort) {
        if level == EFFORT_LAST_CALL {
            // if last call, call last call check for each sort
            for r in self.sortModels() {
                if !r.checkLastCall() {
                    break;
                }
            }
            return;
        }
        let state = self.d_state.get();
        if !state.isInConflict() {
            let ufssMode = self.base.options().borrow().uf().ufssMode;
            if ufssMode == UfssMode::FULL {
                for rm in self.sortModels() {
                    rm.check(level);
                    if state.isInConflict() {
                        break;
                    }
                }
            } else if ufssMode == UfssMode::NO_MINIMAL {
                if level == EFFORT_FULL {
                    // split on an equality between two equivalence classes (at most one per
                    // type)
                    let mut eqc_list: BTreeMap<TypeNode, Vec<Node>> = BTreeMap::new();
                    let mut type_proc: BTreeMap<TypeNode, bool> = BTreeMap::new();
                    let ee = self
                        .d_th
                        .get()
                        .getEqualityEngine()
                        .expect("an equality engine");
                    let im = self.d_im.get();
                    for a in EqClassesIterator::new(&ee) {
                        let tn = a.getType(None);
                        if tn.isUninterpretedSort() {
                            if !type_proc.contains_key(&tn) {
                                if let Some(itel) = eqc_list.get(&tn) {
                                    for b in itel {
                                        if !ee.areDisequal(&TNode::from(&a), &TNode::from(b), false)
                                        {
                                            let eq = self
                                                .base
                                                .rewrite(&TNode::from(&a.eqNode(&TNode::from(b))));
                                            let lem = self
                                                .base
                                                .nodeManager()
                                                .mkNode(Kind::OR, (&eq, &eq.negate()));
                                            im.lemma(
                                                &TNode::from(&lem),
                                                InferenceId::UF_CARD_SPLIT,
                                                None,
                                            );
                                            im.preferPhase(&TNode::from(&eq), true);
                                            type_proc.insert(tn.clone(), true);
                                            break;
                                        }
                                    }
                                }
                                eqc_list.entry(tn).or_default().push(a);
                            }
                        }
                    }
                }
            } else {
                // unhandled uf ss mode
                DebugUnhandled!();
            }
        }
    }

    /// presolve
    pub fn presolve(&self) {
        self.d_initializedCombinedCardinality.set(&false);
        for rm in self.sortModels() {
            rm.presolve();
            rm.initialize();
        }
    }

    /// preregister a term
    pub fn preRegisterTerm(&self, n: &TNode) {
        if self.base.options().borrow().uf().ufssMode != UfssMode::FULL {
            return;
        }
        // initialize combined cardinality
        self.initializeCombinedCardinality();

        // shouldn't have to preregister this type (it may be that there are no
        // quantifiers over tn)
        let tn = if n.getKind() == Kind::CARDINALITY_CONSTRAINT {
            n.getOperator()
                .getConst::<CardinalityConstraint>()
                .getType()
                .clone()
        } else {
            n.getType(None)
        };
        if !tn.isUninterpretedSort() {
            return;
        }
        let existing = self.d_rep_model.borrow().get(&tn).cloned();
        match existing {
            None => {
                let rm = SortModel::new(
                    &self.base.env(),
                    &tn,
                    &self.d_state,
                    &self.d_im,
                    &self.d_this.get(),
                );
                rm.initialize();
                self.d_rep_model.borrow_mut().insert(tn, rm);
            }
            Some(rm) => {
                // ensure sort model is initialized
                rm.initialize();
            }
        }
    }

    /// get sort model
    fn getSortModel(&self, n: &Node) -> Option<Rc<SortModel>> {
        let tn = n.getType(None);
        // pre-register the type if not done already
        if !self.d_rep_model.borrow().contains_key(&tn) {
            self.preRegisterTerm(&TNode::from(n));
        }
        self.d_rep_model.borrow().get(&tn).cloned()
    }

    /// initialize
    fn initializeCombinedCardinality(&self) {
        if let Some(strat) = &self.d_cc_dec_strat
            && !*self.d_initializedCombinedCardinality.get()
        {
            self.d_initializedCombinedCardinality.set(&true);
            let ds: Rc<dyn DecisionStrategy> = strat.clone();
            self.d_im
                .get()
                .getDecisionManager()
                .expect("a decision manager")
                .registerStrategy(StrategyId::STRAT_UF_COMBINED_CARD, &ds, None);
        }
    }

    /// check
    fn checkCombinedCardinality(&self) {
        Assert!(self.base.options().borrow().uf().ufssMode == UfssMode::FULL);
        if self.base.options().borrow().uf().ufssFairness {
            let models = self.sortModels();
            let mut totalCombinedCard: u32 = 0;
            for rm in &models {
                let max_neg = rm.getMaximumNegativeCardinality();
                totalCombinedCard = totalCombinedCard.wrapping_add(max_neg);
            }
            let cc = *self.d_min_pos_com_card.get();
            if *self.d_min_pos_com_card_set.get() && totalCombinedCard > cc {
                // conflict
                let com_lit = self
                    .d_cc_dec_strat
                    .as_ref()
                    .expect("the combined cardinality decision strategy")
                    .getLiteral(cc);
                let mut conf: Vec<Node> = vec![com_lit];
                let mut totalAdded: u32 = 0;
                for rm in &models {
                    let c = rm.getMaximumNegativeCardinality();
                    if c > 0 {
                        conf.push(rm.getCardinalityLiteral(c).negate());
                        totalAdded = totalAdded.wrapping_add(c);
                    }
                    if totalAdded > cc {
                        break;
                    }
                }
                let cf = self.base.nodeManager().mkNode(Kind::AND, &conf);
                self.d_im
                    .get()
                    .conflict(&TNode::from(&cf), InferenceId::UF_CARD_COMBINED);
            }
        }
    }
}

/// Decision strategy for combined cardinality constraints. This asserts
/// the minimal combined cardinality constraint positively in the SAT
/// context. It is enabled by the ufssFairness option. For details, see
/// the extension to multiple sorts in Section 6.3 of Reynolds et al,
/// "Constraint Solving for Finite Model Finding in SMT Solvers", TPLP 2017.
pub struct CombinedCardinalityDecisionStrategy {
    base: DecisionStrategyFmf_data,
}

impl CombinedCardinalityDecisionStrategy {
    pub fn new(env: &Rc<Env>, valuation: &Valuation) -> Self {
        Self {
            base: DecisionStrategyFmf_data::new(env, valuation),
        }
    }
}

impl DecisionStrategy for CombinedCardinalityDecisionStrategy {
    fn initialize(&self) {
        DecisionStrategyFmf_initialize(self);
    }

    fn getNextDecisionRequest(&self) -> Node {
        DecisionStrategyFmf_getNextDecisionRequest(self)
    }

    /// identify
    fn identify(&self) -> String {
        String::from("uf_combined_card")
    }
}

impl DecisionStrategyFmf for CombinedCardinalityDecisionStrategy {
    fn DecisionStrategyFmf_data(&self) -> &DecisionStrategyFmf_data {
        &self.base
    }

    /// make literal (the i^th combined cardinality literal)
    fn mkLiteral(&self, i: u32) -> Node {
        let nm = self.base.base.nodeManager();
        let cco = nm.mkConst(&CombinedCardinalityConstraint::new(&Integer::from(i)));
        nm.mkNode(Kind::COMBINED_CARDINALITY_CONSTRAINT, cco)
    }
}

impl Statistics {
    pub fn new(sr: &StatisticsRegistry) -> Self {
        let s = Self {
            d_clique_conflicts: sr.registerInt("CardinalityExtension::Clique_Conflicts", None),
            d_clique_lemmas: sr.registerInt("CardinalityExtension::Clique_Lemmas", None),
            d_split_lemmas: sr.registerInt("CardinalityExtension::Split_Lemmas", None),
            d_max_model_size: sr.registerInt("CardinalityExtension::Max_Model_Size", None),
        };
        s.d_max_model_size.maxAssign(1);
        s
    }
}
