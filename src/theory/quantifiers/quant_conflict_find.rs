//! Port of src/theory/quantifiers/quant_conflict_find.{h,cpp}.
//!
//! Implements conflict-based instantiation (Reynolds et al FMCAD 2014).
//!
//! eikon: the module passes itself to the information of each quantified
//! formula, and is the owner it asks the quantifiers registry about, so `new`
//! makes it with `Rc::new_cyclic`, and it keeps a `Weak` to itself
//! (docs/porting.md, "Mutual references"). A `QuantInfo` is in an `Rc`, which
//! the module's map holds, and its match generators point back to it, so
//! `QuantInfo::new` makes it in an `Rc` and then its match generators, which
//! cvc5 makes in its constructor; what the generators change in it is in
//! `RefCell`s and `Cell`s, and so is what the module changes. A match
//! generator is owned by the generator above it, or by the information (in
//! a `RefCell`, or, for a variable's generator, which other generators run,
//! in an `Rc<RefCell<..>>`); the module and the information are `Weak`s. A
//! generator keeps its place in a term index as cvc5's keeps iterators
//! (docs/porting.md, "Iterators kept as members"): a node of the index the
//! term database lends is the lent index and the keys of the path to it, and
//! an iterator over the children of a node is the key it is at, from which
//! it moves to the next key in order, as a `std::map` iterator does; the
//! iterator over the bound variables (`d_binding_it`) is likewise the key it
//! is at, or none at the end. `QuantConflictFind::Effort` is `Effort`, and
//! the theory's effort `theory::Effort`. Trace output, and the methods that
//! only trace (`debugPrint*`), are omitted.
//!
//! Simplified, as safe mode fixes the options: `--cbqi-tconstraint` is
//! expert and off, so a quantified formula whose body has a subterm that
//! is neither a function application nor an `ite` is not handled
//! (`d_tsym_vars` and the match generator types `typ_tconstraint` and
//! `typ_tsym` are left out), a literal other than an equality is not
//! registered, `completeMatch` solves for no interpreted symbol (and
//! `getZero`, `d_zero` and `d_tempCache` are left out), and there are no
//! theory constraints to check (`d_tconstraints` and `entailmentTest` are
//! left out); `--cbqi-skip-rd` is expert and off, so the relevant domain is
//! that of the variables always relevant; `--cbqi-vo-exp` is expert and off,
//! so the variable order scores a child by its unbound variables.
//!
//! Left out, as nothing reaches them (docs/cvc5-changes.md, "Code that
//! nothing reaches"): `MatchGen::isHandled`, the overload of
//! `QuantInfo::addConstraint` that finds the variable of a term,
//! `QuantInfo::getInferenceManager`, `QuantConflictFind::setEffort`,
//! `isPropagatingInstance`, which only a debug build calls and only to trace,
//! the members `d_wasSet`, `d_tgt_orig` and `d_matched_basis` of `MatchGen`,
//! which nothing reads, and `d_qni_bound_except`, which nothing writes, and
//! `d_quants` and `d_quant_id` of the module, which only tracing reads.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Bound::{Excluded, Unbounded};
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm as expr;
use crate::expr::node_trie::TNodeTrie;
use crate::expr::type_node::TypeNode;
use crate::options::quantifiers_options::{IevalMode, QcfMode};
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::inference_id::InferenceId;
use crate::theory::quantifiers::ematching::trigger_term_info::TriggerTermInfo;
use crate::theory::quantifiers::ieval::term_evaluator::TermEvaluatorMode;
use crate::theory::quantifiers::inst_match::InstMatch;
use crate::theory::quantifiers::quant_module::{
    QEFFORT_CONFLICT, QEffort, QuantifiersModule, QuantifiersModule_data,
};
use crate::theory::quantifiers::quant_util::QuantPhaseReq;
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_registry::QuantifiersRegistry;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::term_database::TNodeTrieRef;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::quantifiers::term_util::TermUtil;
use crate::theory::theory;
use crate::theory::theory_state::TheoryState;
use crate::theory::uf::equality_engine_iterator::EqClassesIterator;
use crate::util::statistics_registry::StatisticsRegistry;
use crate::util::statistics_stats::{CodeTimer, IntStat};
use crate::{Assert, AssertEqual};

/// eikon: a node of a term index that the term database lends, cvc5's
/// `TNodeTrie*` (see the header): the lent index and the keys of the path
/// from it to the node.
#[derive(Clone)]
struct TrieNode {
    d_trie: TNodeTrieRef,
    d_path: Vec<TNode>,
}

impl TrieNode {
    fn new(t: TNodeTrieRef) -> Self {
        Self {
            d_trie: t,
            d_path: Vec::new(),
        }
    }

    /// The node.
    fn get(&self) -> &TNodeTrie {
        let mut t: &TNodeTrie = &self.d_trie;
        for k in &self.d_path {
            t = t.d_data.get(k).expect("a node of a lent term index");
        }
        t
    }

    /// The child at key `k`.
    fn child(&self, k: &TNode) -> TrieNode {
        let mut d_path = self.d_path.clone();
        d_path.push(k.clone());
        TrieNode {
            d_trie: self.d_trie.clone(),
            d_path,
        }
    }

    /// The first key of the node, or none if it has no child.
    fn first(&self) -> Option<TNode> {
        self.get().d_data.keys().next().cloned()
    }

    /// The key after `k`, or none if `k` is the last.
    fn next(&self, k: &TNode) -> Option<TNode> {
        self.get()
            .d_data
            .range::<TNode, _>((Excluded(k), Unbounded))
            .next()
            .map(|(k, _)| k.clone())
    }
}

// match generator
pub struct MatchGen {
    base: EnvObj,
    pub d_tgt: bool,
    pub d_n: Node,
    pub d_children: Vec<MatchGen>,
    pub d_type: i16,
    pub d_type_not: bool,
    /// The parent who owns this class
    d_parent: Weak<QuantConflictFind>,
    /// Quantifier info of the parent
    d_qi: Weak<QuantInfo>,
    // current children information
    d_child_counter: i32,
    d_use_children: bool,
    // children of this object
    d_children_order: Vec<usize>,
    // current matching information
    d_qn: Vec<Option<TrieNode>>,
    d_qni: Vec<TNode>,
    // for matching : each index is either a variable or a ground term
    d_qni_size: usize,
    d_qni_var_num: BTreeMap<usize, usize>,
    d_qni_gterm: BTreeMap<usize, TNode>,
    d_qni_bound: BTreeMap<usize, usize>,
    d_qni_bound_cons: BTreeMap<usize, TNode>,
    d_qni_bound_cons_var: BTreeMap<usize, i32>,
    d_binding_it: Option<usize>,
    d_binding: bool,
    // int getVarBindingVar();
    d_ground_eval: BTreeMap<usize, Node>,
}

impl MatchGen {
    // type of the match generator
    pub const typ_invalid: i16 = 0;
    pub const typ_ground: i16 = 1;
    pub const typ_pred: i16 = 2;
    pub const typ_eq: i16 = 3;
    pub const typ_formula: i16 = 4;
    pub const typ_var: i16 = 5;
    pub const typ_bool_var: i16 = 6;

    pub fn new(
        env: &Rc<Env>,
        p: &Rc<QuantConflictFind>,
        qi: &Rc<QuantInfo>,
        n: &Node,
        isVar: Option<bool>,
    ) -> Self {
        let isVar = isVar.unwrap_or(false);
        let mut mg = MatchGen {
            base: EnvObj::new(env),
            d_tgt: false,
            d_n: Node::null(),
            d_children: Vec::new(),
            d_type: Self::typ_invalid,
            d_type_not: false,
            d_parent: Rc::downgrade(p),
            d_qi: Rc::downgrade(qi),
            // initialize temporary
            d_child_counter: -1,
            d_use_children: true,
            d_children_order: Vec::new(),
            d_qn: Vec::new(),
            d_qni: Vec::new(),
            d_qni_size: 0,
            d_qni_var_num: BTreeMap::new(),
            d_qni_gterm: BTreeMap::new(),
            d_qni_bound: BTreeMap::new(),
            d_qni_bound_cons: BTreeMap::new(),
            d_qni_bound_cons_var: BTreeMap::new(),
            d_binding_it: None,
            d_binding: false,
            d_ground_eval: BTreeMap::new(),
        };
        if isVar {
            Assert!(qi.d_var_num.contains_key(&TNode::from(n)));
            // rare case where we have a free variable in an operator, we are invalid
            if n.getKind() == Kind::ITE
                || (n.getKind() == Kind::APPLY_UF
                    && expr::hasFreeVar(&TNode::from(&n.getOperator())))
            {
                mg.d_type = Self::typ_invalid;
            } else {
                // eikon: a variable's generator is made only for a function
                // application (see the header).
                Assert!(Self::isHandledUfTerm(&TNode::from(n)));
                mg.d_type = Self::typ_var;
                let vn = qi.getVarNum(&TNode::from(n));
                Assert!(vn >= 0);
                mg.d_qni_var_num.insert(0, vn as usize);
                mg.d_qni_size += 1;
                mg.d_type_not = false;
                mg.d_n = n.clone();
                // Node f = getMatchOperator( n );
                for j in 0..mg.d_n.getNumChildren() {
                    let nn = mg.d_n[j].clone();
                    if qi.isVar(&nn) {
                        let v = qi.d_var_num[&nn];
                        mg.d_qni_var_num.insert(mg.d_qni_size, v);
                        // qi->addFuncParent( v, f, j );
                    } else {
                        mg.d_qni_gterm.insert(mg.d_qni_size, nn);
                    }
                    mg.d_qni_size += 1;
                }
            }
        } else if expr::hasBoundVar(&TNode::from(n)) {
            mg.d_type_not = false;
            mg.d_n = n.clone();
            if mg.d_n.getKind() == Kind::NOT {
                mg.d_n = Node::from(&mg.d_n[0]);
                mg.d_type_not = !mg.d_type_not;
            }

            if Self::isHandledBoolConnective(&TNode::from(&mg.d_n)) {
                // non-literals
                mg.d_type = Self::typ_formula;
                for i in 0..mg.d_n.getNumChildren() {
                    if mg.d_n.getKind() != Kind::FORALL || i == 1 {
                        let c = MatchGen::new(env, p, qi, &Node::from(&mg.d_n[i]), Some(false));
                        if !c.isValid() {
                            mg.setInvalid();
                            break;
                        }
                        mg.d_children.push(c);
                    }
                }
            } else {
                mg.d_type = Self::typ_invalid;
                // literals
                if Self::isHandledUfTerm(&TNode::from(&mg.d_n)) {
                    Assert!(qi.isVar(&TNode::from(&mg.d_n)));
                    mg.d_type = Self::typ_pred;
                } else if mg.d_n.getKind() == Kind::BOUND_VARIABLE {
                    Assert!(mg.d_n.getType(None).isBoolean());
                    mg.d_type = Self::typ_bool_var;
                } else if mg.d_n.getKind() == Kind::EQUAL {
                    // eikon: --cbqi-tconstraint is off (see the header).
                    for i in 0..mg.d_n.getNumChildren() {
                        if expr::hasBoundVar(&mg.d_n[i]) {
                            Assert!(qi.isVar(&mg.d_n[i]));
                        } else {
                            mg.d_qni_gterm.insert(i, mg.d_n[i].clone());
                        }
                    }
                    mg.d_type = Self::typ_eq;
                }
            }
        } else {
            // we will just evaluate
            mg.d_n = n.clone();
            mg.d_type = Self::typ_ground;
        }
        mg
    }

    fn qi(&self) -> Rc<QuantInfo> {
        self.d_qi.get()
    }

    fn parent(&self) -> Rc<QuantConflictFind> {
        self.d_parent.get()
    }

    pub fn isValid(&self) -> bool {
        self.d_type != Self::typ_invalid
    }

    pub fn getNode(&self) -> &Node {
        &self.d_n
    }

    fn collectBoundVar(
        &self,
        n: &Node,
        cbvars: &mut Vec<i32>,
        visited: &mut BTreeMap<Node, bool>,
        hasNested: &mut bool,
    ) {
        if !visited.contains_key(n) {
            visited.insert(n.clone(), true);
            if n.getKind() == Kind::FORALL {
                *hasNested = true;
            }
            let v = self.qi().getVarNum(&TNode::from(n));
            if v != -1 && !cbvars.contains(&v) {
                cbvars.push(v);
            }
            for nc in n.begin() {
                self.collectBoundVar(&Node::from(nc), cbvars, visited, hasNested);
            }
        }
    }

    // determine variable order
    fn determineVariableOrder(&mut self, bvars: &mut Vec<usize>) {
        let isComm = self.d_type == Self::typ_formula
            && (self.d_n.getKind() == Kind::OR
                || self.d_n.getKind() == Kind::AND
                || self.d_n.getKind() == Kind::EQUAL);
        if isComm {
            let nchild = self.d_children.len();
            let mut c_to_vars: Vec<Vec<i32>> = vec![Vec::new(); nchild];
            let mut vars_to_c: BTreeMap<i32, Vec<usize>> = BTreeMap::new();
            let mut vb_count: Vec<i32> = vec![0; nchild];
            let mut vu_count: Vec<i32> = vec![0; nchild];
            let mut has_nested: Vec<bool> = vec![false; nchild];
            let mut assigned: Vec<bool> = vec![false; nchild];
            for i in 0..nchild {
                let mut visited: BTreeMap<Node, bool> = BTreeMap::new();
                let cn = self.d_children[i].getNode().clone();
                self.collectBoundVar(&cn, &mut c_to_vars[i], &mut visited, &mut has_nested[i]);
                for &v in &c_to_vars[i] {
                    vars_to_c.entry(v).or_default().push(i);
                    if !bvars.contains(&(v as usize)) {
                        vu_count[i] += 1;
                    } else {
                        vb_count[i] += 1;
                    }
                }
            }
            // children that bind no unbound variable, then the most number of bound,
            // unbound variables go first
            loop {
                let mut min_score0: i32 = -1;
                let mut min_score: i32 = -1;
                let mut min_score_index: i32 = -1;
                for i in 0..nchild {
                    if !assigned[i] {
                        let score0: i32 = 0; // has_nested[i] ? 0 : 1;
                        // eikon: --cbqi-vo-exp is off (see the header).
                        let score: i32 = vu_count[i];
                        if min_score == -1
                            || score0 < min_score0
                            || (score0 == min_score0 && score < min_score)
                        {
                            min_score0 = score0;
                            min_score = score;
                            min_score_index = i as i32;
                        }
                    }
                }
                Assert!(min_score_index != -1);
                let msi = min_score_index as usize;
                // add to children order
                self.d_children_order.push(msi);
                assigned[msi] = true;
                // determine order internal to children
                self.d_children[msi].determineVariableOrder(bvars);
                // now, make it a bound variable
                if vu_count[msi] > 0 {
                    for &v in &c_to_vars[msi] {
                        if !bvars.contains(&(v as usize)) {
                            for &vc in &vars_to_c[&v] {
                                vu_count[vc] -= 1;
                                vb_count[vc] += 1;
                            }
                            bvars.push(v as usize);
                        }
                    }
                }
                if self.d_children_order.len() == self.d_children.len() {
                    break;
                }
            }
        } else {
            for i in 0..self.d_children.len() {
                self.d_children_order.push(i);
                self.d_children[i].determineVariableOrder(bvars);
                // now add to bvars
                let mut visited: BTreeMap<Node, bool> = BTreeMap::new();
                let mut cvars: Vec<i32> = Vec::new();
                let mut has_nested = false;
                let cn = self.d_children[i].getNode().clone();
                self.collectBoundVar(&cn, &mut cvars, &mut visited, &mut has_nested);
                for &cv in &cvars {
                    if !bvars.contains(&(cv as usize)) {
                        bvars.push(cv as usize);
                    }
                }
            }
        }
    }

    fn getNumChildren(&self) -> usize {
        self.d_children.len()
    }

    fn getChild(&mut self, i: usize) -> &mut MatchGen {
        let c = self.d_children_order[i];
        &mut self.d_children[c]
    }

    /// reset round
    ///
    /// Called once at the beginning of each full/last-call effort, prior to
    /// processing this match generator. This method returns false if the reset
    /// failed, e.g. if a conflict was encountered during term indexing.
    pub fn reset_round(&mut self) -> bool {
        for mg in &mut self.d_children {
            if !mg.reset_round() {
                return false;
            }
        }
        if self.d_type == Self::typ_ground {
            let parent = self.parent();
            let echeck = parent.getTermRegistry().getEntailmentCheck();
            let qs = parent.getState();
            for i in 0..2 {
                if echeck.isEntailed(&TNode::from(&self.d_n), i == 0) {
                    self.d_ground_eval
                        .insert(0, self.base.nodeManager().mkConst(&(i == 0)));
                }
                if qs.isInConflict() {
                    return false;
                }
            }
        } else if self.d_type == Self::typ_eq {
            let parent = self.parent();
            let echeck = parent.getTermRegistry().getEntailmentCheck();
            let qs = parent.getState();
            for i in 0..self.d_n.getNumChildren() {
                if !expr::hasBoundVar(&self.d_n[i]) {
                    let t = echeck.getEntailedTerm(&self.d_n[i]);
                    if qs.isInConflict() {
                        return false;
                    }
                    if t.isNull() {
                        self.d_ground_eval.insert(i, Node::from(&self.d_n[i]));
                    } else {
                        self.d_ground_eval.insert(i, Node::from(&t));
                    }
                }
            }
        }
        self.d_qni_bound_cons.clear();
        self.d_qni_bound_cons_var.clear();
        self.d_qni_bound.clear();
        true
    }

    pub fn reset(&mut self, tgt: bool) {
        let qi = self.qi();
        let parent = self.parent();
        self.d_tgt = if self.d_type_not { !tgt } else { tgt };
        self.d_qn.clear();
        self.d_qni.clear();
        self.d_qni_bound.clear();
        self.d_child_counter = -1;
        self.d_use_children = true;

        // set up processing matches
        if self.d_type == Self::typ_invalid {
            self.d_use_children = false;
        } else if self.d_type == Self::typ_ground {
            self.d_use_children = false;
            let ge = self.d_ground_eval.entry(0).or_insert_with(Node::null);
            if ge.isConst() && *ge.getConst::<bool>() == self.d_tgt {
                self.d_child_counter = 0;
            }
        } else if qi.isBaseMatchComplete() {
            self.d_use_children = false;
            self.d_child_counter = 0;
        } else if self.d_type == Self::typ_bool_var {
            // get current value of the variable
            let n = qi.getCurrentValue(&TNode::from(&self.d_n));
            let vnn = qi.getVarNum(&n);
            if vnn == -1 {
                // evaluate the value, see if it is compatible
                let echeck = parent.getTermRegistry().getEntailmentCheck();
                if echeck.isEntailed(&n, self.d_tgt) {
                    self.d_child_counter = 0;
                }
            } else {
                let vn = qi.getCurrentRepVar(vnn as usize);
                // unassigned, set match to true/false
                self.d_qni_bound.insert(0, vn);
                qi.setMatch(
                    vn,
                    &TNode::from(&self.base.nodeManager().mkConst(&self.d_tgt)),
                    false,
                    true,
                );
                self.d_child_counter = 0;
            }
            if self.d_child_counter == 0 {
                self.d_qn.push(None);
            }
        } else if self.d_type == Self::typ_var {
            Assert!(Self::isHandledUfTerm(&TNode::from(&self.d_n)));
            let tdb = parent.getTermDatabase();
            let f = tdb.getMatchOperator(&TNode::from(&self.d_n));
            let qni = tdb.getTermArgTrie_eqc(&Node::null(), &f);
            match qni {
                Some(qni) if !qni.empty() => {
                    self.d_qn.push(Some(TrieNode::new(qni)));
                }
                _ => {
                    // inform irrelevant quantifiers
                    parent.setIrrelevantFunction(&TNode::from(&f));
                }
            }
        } else if self.d_type == Self::typ_pred || self.d_type == Self::typ_eq {
            // add initial constraint
            let mut nn: [Node; 2] = [Node::null(), Node::null()];
            let mut vn: [i32; 2] = [-1, -1];
            if self.d_type == Self::typ_pred {
                nn[0] = Node::from(&qi.getCurrentValue(&TNode::from(&self.d_n)));
                let vnn = qi.getVarNum(&TNode::from(&nn[0]));
                vn[0] = if vnn == -1 {
                    vnn
                } else {
                    qi.getCurrentRepVar(vnn as usize) as i32
                };
                nn[1] = self.base.nodeManager().mkConst(&self.d_tgt);
                vn[1] = -1;
                self.d_tgt = true;
            } else {
                for i in 0..2 {
                    let nc: TNode = match self.d_qni_gterm.get(&i) {
                        Some(g) => g.clone(),
                        None => self.d_n[i].clone(),
                    };
                    nn[i] = Node::from(&qi.getCurrentValue(&nc));
                    let vnn = qi.getVarNum(&TNode::from(&nn[i]));
                    vn[i] = if vnn == -1 {
                        vnn
                    } else {
                        qi.getCurrentRepVar(vnn as usize) as i32
                    };
                }
            }
            let success: bool;
            if vn[0] == -1 && vn[1] == -1 {
                // just compare values
                if self.d_tgt {
                    success = nn[0] == nn[1];
                } else if parent.atConflictEffort() {
                    success = parent.areDisequal(&TNode::from(&nn[0]), &TNode::from(&nn[1]));
                } else {
                    success = nn[0] != nn[1];
                }
            } else {
                // otherwise, add a constraint to a variable  TODO: this may be over-eager
                // at effort > conflict, since equality may be a propagation
                if vn[1] != -1 && vn[0] == -1 {
                    // swap
                    nn.swap(0, 1);
                    vn[0] = vn[1];
                    vn[1] = -1;
                }
                // add some constraint
                let addc = qi.addConstraint(
                    vn[0] as usize,
                    &TNode::from(&nn[1]),
                    vn[1],
                    self.d_tgt,
                    false,
                );
                success = addc != -1;
                // if successful and non-redundant, store that we need to cleanup this
                if addc == 1 {
                    // eikon: d_qni_bound_except, which nothing fills, is left
                    // out (see the header).
                    for v in vn {
                        if v != -1 {
                            self.d_qni_bound.insert(v as usize, v as usize);
                        }
                    }
                    self.d_qni_bound_cons
                        .insert(vn[0] as usize, TNode::from(&nn[1]));
                    self.d_qni_bound_cons_var.insert(vn[0] as usize, vn[1]);
                }
            }
            // if successful, we will bind values to variables
            if success {
                self.d_qn.push(None);
            }
        } else if self.d_children.is_empty() {
            // add dummy
            self.d_qn.push(None);
        } else if self.d_tgt && self.d_n.getKind() == Kind::FORALL {
            // fail
        } else if self.d_n.getKind() == Kind::FORALL && parent.atConflictEffort() {
            // fail
        } else {
            // reset the first child to d_tgt
            self.d_child_counter = 0;
            let tgt = self.d_tgt;
            self.getChild(0).reset(tgt);
        }
        self.d_binding = false;
    }

    /// eikon: the first key of d_qni_bound, cvc5's `d_qni_bound.begin()`.
    fn bindingBegin(&self) -> Option<usize> {
        self.d_qni_bound.keys().next().copied()
    }

    /// eikon: moves d_binding_it to the next key (`++d_binding_it`).
    fn bindingIncrement(&mut self) {
        let k = self.d_binding_it.expect("an iterator before the end");
        self.d_binding_it = self
            .d_qni_bound
            .range((Excluded(k), Unbounded))
            .next()
            .map(|(k, _)| *k);
    }

    /// eikon: moves d_binding_it to the previous key (`--d_binding_it`).
    fn bindingDecrement(&mut self) {
        self.d_binding_it = match self.d_binding_it {
            None => self.d_qni_bound.keys().next_back().copied(),
            Some(k) => self.d_qni_bound.range(..k).next_back().map(|(k, _)| *k),
        };
        Assert!(self.d_binding_it.is_some());
    }

    pub fn getNextMatch(&mut self) -> bool {
        let qi = self.qi();
        if !self.d_use_children {
            if self.d_child_counter == 0 {
                self.d_child_counter = -1;
                return true;
            } else {
                return false;
            }
        } else if self.d_type == Self::typ_var
            || self.d_type == Self::typ_eq
            || self.d_type == Self::typ_pred
            || self.d_type == Self::typ_bool_var
        {
            let mut success = false;
            let mut terminate = false;
            loop {
                let mut doReset = false;
                let mut doFail = false;
                if !self.d_binding {
                    if self.doMatching() {
                        self.d_binding = true;
                        self.d_binding_it = self.bindingBegin();
                        doReset = true;
                        // eikon: no theory constraints (see the header).
                    } else {
                        success = false;
                        terminate = true;
                    }
                } else {
                    doFail = true;
                }
                if self.d_binding {
                    // also need to create match for each variable we bound
                    success = true;
                    while (success && self.d_binding_it.is_some()) || doFail {
                        let mut itm: Option<Rc<RefCell<MatchGen>>> = None;
                        let mut found = false;
                        if !doFail {
                            let bk = self.d_binding_it.expect("a bound variable");
                            if let Some(m) = qi.var_mg_find(self.d_qni_bound[&bk]) {
                                found = true;
                                itm = m;
                            }
                        }
                        if doFail || (self.d_binding_it != Some(0) && found) {
                            if doReset {
                                itm.as_ref()
                                    .expect("a variable's match generator")
                                    .borrow_mut()
                                    .reset(true);
                            }
                            if doFail
                                || !itm
                                    .as_ref()
                                    .expect("a variable's match generator")
                                    .borrow_mut()
                                    .getNextMatch()
                            {
                                loop {
                                    if self.d_binding_it == self.bindingBegin() {
                                        success = false;
                                    } else {
                                        self.bindingDecrement();
                                    }
                                    let again = success && {
                                        let bk = self.d_binding_it.expect("a bound variable");
                                        bk == 0 || !qi.containsVarMg(self.d_qni_bound[&bk])
                                    };
                                    if !again {
                                        break;
                                    }
                                }
                                doReset = false;
                                doFail = false;
                            } else {
                                self.bindingIncrement();
                                doReset = true;
                            }
                        } else {
                            self.bindingIncrement();
                            doReset = true;
                        }
                    }
                    if !success {
                        self.d_binding = false;
                    } else {
                        terminate = true;
                        if self.d_binding_it == self.bindingBegin() {
                            self.d_binding = false;
                        }
                    }
                }
                if terminate {
                    break;
                }
            }
            // if not successful, clean up the variables you bound
            if !success {
                if self.d_type == Self::typ_eq || self.d_type == Self::typ_pred {
                    // clean up the constraints you added
                    for (first, second) in &self.d_qni_bound_cons {
                        if !second.isNull() {
                            let vn = self.d_qni_bound_cons_var.get(first).copied().unwrap_or(-1);
                            qi.addConstraint(*first, second, vn, self.d_tgt, true);
                        }
                    }
                    self.d_qni_bound_cons.clear();
                    self.d_qni_bound_cons_var.clear();
                    self.d_qni_bound.clear();
                } else {
                    // clean up the matches you set
                    for second in self.d_qni_bound.values() {
                        Assert!(*second < qi.getNumVars());
                        qi.unsetMatch(*second);
                        qi.d_match_term.borrow_mut()[*second] = TNode::null();
                    }
                    self.d_qni_bound.clear();
                }
            }
            return success;
        } else if self.d_type == Self::typ_formula {
            let mut success = false;
            if self.d_child_counter < 0 {
                if self.d_child_counter < -1 {
                    self.d_child_counter = -1;
                }
            } else {
                let tgt = self.d_tgt;
                let nk = self.d_n.getKind();
                while !success && self.d_child_counter >= 0 {
                    let cc = self.d_child_counter;
                    // transition system based on d_child_counter
                    if nk == Kind::OR || nk == Kind::AND {
                        if (nk == Kind::AND) == tgt {
                            // all children must match simultaneously
                            if self.getChild(cc as usize).getNextMatch() {
                                if cc < (self.getNumChildren() as i32 - 1) {
                                    self.d_child_counter += 1;
                                    let c = self.d_child_counter as usize;
                                    self.getChild(c).reset(tgt);
                                } else {
                                    success = true;
                                }
                            } else {
                                self.d_child_counter -= 1;
                            }
                        } else {
                            // one child must match
                            if !self.getChild(cc as usize).getNextMatch() {
                                if cc < (self.getNumChildren() as i32 - 1) {
                                    self.d_child_counter += 1;
                                    let c = self.d_child_counter as usize;
                                    self.getChild(c).reset(tgt);
                                } else {
                                    self.d_child_counter = -1;
                                }
                            } else {
                                success = true;
                            }
                        }
                    } else if nk == Kind::EQUAL {
                        // construct match based on both children
                        if self.d_child_counter % 2 == 0 {
                            if self.getChild(0).getNextMatch() {
                                self.d_child_counter += 1;
                                let r = self.d_child_counter == 1;
                                self.getChild(1).reset(r);
                            } else if self.d_child_counter == 0 {
                                self.d_child_counter = 2;
                                self.getChild(0).reset(!tgt);
                            } else {
                                self.d_child_counter = -1;
                            }
                        }
                        if self.d_child_counter >= 0 && self.d_child_counter % 2 == 1 {
                            if self.getChild(1).getNextMatch() {
                                success = true;
                            } else {
                                self.d_child_counter -= 1;
                            }
                        }
                    } else if nk == Kind::ITE {
                        if self.d_child_counter % 2 == 0 {
                            let index1 = if self.d_child_counter == 4 { 1 } else { 0 };
                            if self.getChild(index1).getNextMatch() {
                                self.d_child_counter += 1;
                                let c = if self.d_child_counter == 5 {
                                    2
                                } else if tgt == (self.d_child_counter == 1) {
                                    1
                                } else {
                                    2
                                };
                                self.getChild(c).reset(tgt);
                            } else if self.d_child_counter == 4 {
                                self.d_child_counter = -1;
                            } else {
                                self.d_child_counter += 2;
                                let c = if self.d_child_counter == 2 { 0 } else { 1 };
                                let r = if self.d_child_counter == 2 { !tgt } else { tgt };
                                self.getChild(c).reset(r);
                            }
                        }
                        if self.d_child_counter >= 0 && self.d_child_counter % 2 == 1 {
                            let index2 = if self.d_child_counter == 5 {
                                2
                            } else if tgt == (self.d_child_counter == 1) {
                                1
                            } else {
                                2
                            };
                            if self.getChild(index2).getNextMatch() {
                                success = true;
                            } else {
                                self.d_child_counter -= 1;
                            }
                        }
                    } else if nk == Kind::FORALL {
                        if self.getChild(cc as usize).getNextMatch() {
                            success = true;
                        } else {
                            self.d_child_counter = -1;
                        }
                    }
                }
                return success;
            }
        }
        false
    }

    fn doMatching(&mut self) -> bool {
        if self.d_qn.is_empty() {
            return false;
        }
        if self.d_qn[0].is_none() {
            self.d_qn.clear();
            return true;
        }
        Assert!(self.d_type == Self::typ_var);
        Assert!(self.d_qni_size > 0);
        let qi = self.qi();
        let parent = self.parent();
        let mut invalidMatch: bool;
        loop {
            invalidMatch = false;
            if self.d_qn.len() == self.d_qni.len() + 1 {
                let index = self.d_qni.len();
                let qn = self.d_qn[index].clone().expect("a node of the term index");
                // initialize
                let mut val = TNode::null();
                if let Some(&itv) = self.d_qni_var_num.get(&index) {
                    // get the representative variable this variable is equal to
                    let repVar = qi.getCurrentRepVar(itv);
                    // get the value the rep variable
                    let m = qi.d_match.borrow()[repVar].clone();
                    if !m.isNull() {
                        val = m;
                    } else {
                        // binding a variable
                        self.d_qni_bound.insert(index, repVar);
                        match qn.first() {
                            Some(it) => {
                                self.d_qni.push(it.clone());
                                // set the match
                                if it.getType(None) == qi.d_var_types[repVar]
                                    && qi.setMatch(self.d_qni_bound[&index], &it, true, true)
                                {
                                    if self.d_qn.len() < self.d_qni_size {
                                        self.d_qn.push(Some(qn.child(&it)));
                                    }
                                } else {
                                    invalidMatch = true;
                                }
                            }
                            None => {
                                self.d_qn.pop();
                            }
                        }
                    }
                } else {
                    Assert!(self.d_qni_gterm.contains_key(&index));
                    val = self.d_qni_gterm[&index].clone();
                    Assert!(!val.isNull());
                }
                if !val.isNull() {
                    let valr = parent.getRepresentative(&val);
                    // constrained by val
                    if qn.get().d_data.contains_key(&valr) {
                        self.d_qni.push(valr.clone());
                        if self.d_qn.len() < self.d_qni_size {
                            self.d_qn.push(Some(qn.child(&valr)));
                        }
                    } else {
                        self.d_qn.pop();
                    }
                }
            } else {
                AssertEqual!(self.d_qn.len(), self.d_qni.len());
                let index = self.d_qni.len() - 1;
                // increment if binding this variable
                let mut success = false;
                if let Some(&itb) = self.d_qni_bound.get(&index) {
                    let qn = self.d_qn[index].clone().expect("a node of the term index");
                    match qn.next(&self.d_qni[index]) {
                        Some(next) => {
                            self.d_qni[index] = next.clone();
                            success = true;
                            if qi.setMatch(itb, &next, true, true) {
                                if self.d_qn.len() < self.d_qni_size {
                                    self.d_qn.push(Some(qn.child(&next)));
                                }
                            } else {
                                invalidMatch = true;
                            }
                        }
                        None => {
                            qi.unsetMatch(itb);
                            qi.d_match_term.borrow_mut()[itb] = TNode::null();
                        }
                    }
                } else {
                    // TODO : if it equal to something else, also try that
                }
                // if not incrementing, move to next
                if !success {
                    self.d_qn.pop();
                    self.d_qni.pop();
                }
            }
            if !((!self.d_qn.is_empty() && self.d_qni.len() != self.d_qni_size) || invalidMatch) {
                break;
            }
        }
        if self.d_qni.len() == self.d_qni_size {
            let last = self.d_qni.len() - 1;
            let qn = self.d_qn[last].clone().expect("a node of the term index");
            let leaf = qn.child(&self.d_qni[last]);
            Assert!(!leaf.get().d_data.is_empty());
            let t = leaf.first().expect("a term at a leaf of the term index");
            qi.d_match_term.borrow_mut()[self.d_qni_var_num[&0]] = t.clone();
            // set the match terms
            let _q = qi.getQuantifiedFormula();
            for (&first, &second) in &self.d_qni_bound {
                if first > 0 {
                    Assert!(!qi.d_match.borrow()[second].isNull());
                    Assert!(parent.areEqual(&t[first - 1], &qi.d_match.borrow()[second]));
                    qi.d_match_term.borrow_mut()[second] = t[first - 1].clone();
                }
            }
        }
        !self.d_qn.is_empty()
    }

    pub fn setInvalid(&mut self) {
        self.d_type = Self::typ_invalid;
        self.d_children.clear();
    }

    // is this term treated as UF application?
    pub fn isHandledBoolConnective(n: &TNode) -> bool {
        // eikon: SEP_STAR is excluded by safe mode.
        TermUtil::isBoolConnectiveTerm(n)
    }

    pub fn isHandledUfTerm(n: &TNode) -> bool {
        TriggerTermInfo::isAtomicTriggerKind(n.getKind())
    }
}

// info for quantifiers
pub struct QuantInfo {
    base: EnvObj,
    pub d_vars: Vec<TNode>,
    pub d_var_types: Vec<TypeNode>,
    pub d_var_num: BTreeMap<TNode, usize>,
    // current constraints
    pub d_match: RefCell<Vec<TNode>>,
    pub d_match_term: RefCell<Vec<TNode>>,
    pub d_curr_var_deq: RefCell<BTreeMap<usize, BTreeMap<TNode, usize>>>,
    /// The nodes that have been registered by registerNode
    d_registered: BTreeSet<Node>,
    /// Reference to the quantifiers state
    d_qs: Weak<QuantifiersState>,
    /// The parent who owns this class
    d_parent: Weak<QuantConflictFind>,
    /// An instantiation match
    d_instMatch: RefCell<InstMatch>,
    d_mg: RefCell<Option<MatchGen>>,
    d_q: Node,
    d_var_mg: RefCell<BTreeMap<usize, Option<Rc<RefCell<MatchGen>>>>>,
    // for completing match
    d_unassigned: RefCell<Vec<usize>>,
    d_unassigned_tn: RefCell<Vec<TypeNode>>,
    d_unassigned_nvar: Cell<usize>,
    d_una_index: Cell<usize>,
    d_una_eqc_count: RefCell<Vec<i32>>,
    // optimization: track which arguments variables appear under UF terms in
    d_var_rel_dom: RefCell<BTreeMap<usize, BTreeMap<TNode, Vec<usize>>>>,
    // optimization: number of variables set, to track when we can stop
    d_vars_set: RefCell<BTreeSet<usize>>,
    d_extra_var: Vec<Node>,
}

impl QuantInfo {
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        tr: &Weak<TermRegistry>,
        p: &Rc<QuantConflictFind>,
        q: &Node,
    ) -> Rc<QuantInfo> {
        let mut qi = QuantInfo {
            base: EnvObj::new(env),
            d_vars: Vec::new(),
            d_var_types: Vec::new(),
            d_var_num: BTreeMap::new(),
            d_match: RefCell::new(Vec::new()),
            d_match_term: RefCell::new(Vec::new()),
            d_curr_var_deq: RefCell::new(BTreeMap::new()),
            d_registered: BTreeSet::new(),
            d_qs: qs.clone(),
            d_parent: Rc::downgrade(p),
            d_instMatch: RefCell::new(InstMatch::new(env, qs, tr, &TNode::from(q))),
            d_mg: RefCell::new(None),
            d_q: q.clone(),
            d_var_mg: RefCell::new(BTreeMap::new()),
            d_unassigned: RefCell::new(Vec::new()),
            d_unassigned_tn: RefCell::new(Vec::new()),
            d_unassigned_nvar: Cell::new(0),
            d_una_index: Cell::new(0),
            d_una_eqc_count: RefCell::new(Vec::new()),
            d_var_rel_dom: RefCell::new(BTreeMap::new()),
            d_vars_set: RefCell::new(BTreeSet::new()),
            d_extra_var: Vec::new(),
        };
        let qn = Node::from(&q[1]);

        // register the variables
        for i in 0..q[0].getNumChildren() {
            let v = q[0][i].clone();
            qi.d_match.get_mut().push(TNode::null());
            qi.d_match_term.get_mut().push(TNode::null());
            qi.d_var_num.insert(v.clone(), i);
            qi.d_var_types.push(v.getType(None));
            qi.d_vars.push(v);
        }

        qi.registerNode(&qn, true, true, None);

        let qi = Rc::new(qi);
        let mg = MatchGen::new(env, p, &qi, &qn, None);
        let mut valid = mg.isValid();
        *qi.d_mg.borrow_mut() = Some(mg);

        if valid {
            for j in q[0].getNumChildren()..qi.d_vars.len() {
                if qi.d_vars[j].getKind() != Kind::BOUND_VARIABLE {
                    qi.d_var_mg.borrow_mut().insert(j, None);
                    let mut is_tsym = false;
                    if !MatchGen::isHandledUfTerm(&qi.d_vars[j])
                        && qi.d_vars[j].getKind() != Kind::ITE
                    {
                        is_tsym = true;
                    }
                    // eikon: --cbqi-tconstraint is off (see the header).
                    if !is_tsym {
                        let vmg =
                            MatchGen::new(env, p, &qi, &Node::from(&qi.d_vars[j]), Some(true));
                        qi.d_var_mg
                            .borrow_mut()
                            .insert(j, Some(Rc::new(RefCell::new(vmg))));
                    }
                    let vmg = qi.d_var_mg.borrow()[&j].clone();
                    match vmg {
                        Some(vmg) if vmg.borrow().isValid() => {
                            let mut bvars: Vec<usize> = Vec::new();
                            vmg.borrow_mut().determineVariableOrder(&mut bvars);
                        }
                        _ => {
                            qi.d_mg
                                .borrow_mut()
                                .as_mut()
                                .expect("a match generator")
                                .setInvalid();
                            valid = false;
                            break;
                        }
                    }
                }
            }
            if valid {
                let mut bvars: Vec<usize> = Vec::new();
                qi.d_mg
                    .borrow_mut()
                    .as_mut()
                    .expect("a match generator")
                    .determineVariableOrder(&mut bvars);
            }
        }

        if valid {
            // optimization : record variable argument positions for terms that must be
            // matched
            let mut vars: Vec<TNode> = Vec::new();
            // TODO: revisit this, makes QCF faster, but misses conflicts due to caring
            // about paths that may not be relevant (starExec jobs 14136/14137)
            //
            // eikon: --cbqi-skip-rd is off (see the header).
            {
                // get all variables that are always relevant
                let mut visited: BTreeMap<TNode, bool> = BTreeMap::new();
                qi.getPropagateVars(&mut vars, &q[1], false, &mut visited);
            }
            let tdb = p.getTermDatabase();
            for v in &vars {
                let f = tdb.getMatchOperator(v);
                if !f.isNull() {
                    for k in 0..v.getNumChildren() {
                        let n = v[k].clone();
                        if let Some(&itv) = qi.d_var_num.get(&n) {
                            let mut vrd = qi.d_var_rel_dom.borrow_mut();
                            let vrd = vrd
                                .entry(itv)
                                .or_default()
                                .entry(TNode::from(&f))
                                .or_default();
                            if !vrd.contains(&k) {
                                vrd.push(k);
                            }
                        }
                    }
                }
            }
        }
        qi
    }

    /// get quantified formula
    pub fn getQuantifiedFormula(&self) -> Node {
        self.d_q.clone()
    }

    fn parent(&self) -> Rc<QuantConflictFind> {
        self.d_parent.get()
    }

    fn getPropagateVars(
        &self,
        vars: &mut Vec<TNode>,
        n: &TNode,
        pol: bool,
        visited: &mut BTreeMap<TNode, bool>,
    ) {
        if !visited.contains_key(n) {
            visited.insert(n.clone(), true);
            let mut rec = true;
            let mut newPol = pol;
            if self.d_var_num.contains_key(n) {
                Assert!(!vars.contains(n));
                vars.push(n.clone());
                let parent = self.parent();
                let f = parent.getTermDatabase().getMatchOperator(n);
                if !f.isNull() {
                    let mut frd = parent.d_func_rel_dom.borrow_mut();
                    let rd = frd.entry(TNode::from(&f)).or_default();
                    if !rd.contains(&self.d_q) {
                        rd.push(self.d_q.clone());
                    }
                }
            } else if MatchGen::isHandledBoolConnective(n) {
                Assert!(n.getKind() != Kind::IMPLIES);
                QuantPhaseReq::getEntailPolarity(
                    &Node::from(n),
                    0,
                    true,
                    pol,
                    &mut rec,
                    &mut newPol,
                );
            }
            if rec {
                for nc in n.begin() {
                    self.getPropagateVars(vars, nc, pol, visited);
                }
            }
        }
    }

    pub fn isBaseMatchComplete(&self) -> bool {
        self.d_vars_set.borrow().len() == (self.d_q[0].getNumChildren() + self.d_extra_var.len())
    }

    fn registerNode(&mut self, n: &Node, hasPol: bool, pol: bool, beneathQuant: Option<bool>) {
        let beneathQuant = beneathQuant.unwrap_or(false);
        // What is registered for n does not depend on hasPol, pol or beneathQuant,
        // so we register each node once, even if it occurs more than once in the
        // body.
        if !self.d_registered.insert(n.clone()) {
            return;
        }
        if n.getKind() == Kind::FORALL {
            self.registerNode(&Node::from(&n[1]), hasPol, pol, Some(true));
        } else if !MatchGen::isHandledBoolConnective(&TNode::from(n)) {
            if expr::hasBoundVar(&TNode::from(n)) {
                // literals
                if n.getKind() == Kind::EQUAL {
                    for i in 0..n.getNumChildren() {
                        self.flatten(&Node::from(&n[i]), beneathQuant);
                    }
                } else if MatchGen::isHandledUfTerm(&TNode::from(n)) {
                    self.flatten(n, beneathQuant);
                } else if n.getKind() == Kind::ITE {
                    for i in 1..=2 {
                        self.flatten(&Node::from(&n[i]), beneathQuant);
                    }
                    self.registerNode(&Node::from(&n[0]), false, pol, Some(beneathQuant));
                }
                // eikon: --cbqi-tconstraint is off (see the header).
            }
        } else {
            for i in 0..n.getNumChildren() {
                let mut newHasPol = false;
                let mut newPol = false;
                QuantPhaseReq::getPolarity(n, i, hasPol, pol, &mut newHasPol, &mut newPol);
                self.registerNode(&Node::from(&n[i]), newHasPol, newPol, Some(beneathQuant));
            }
        }
    }

    fn flatten(&mut self, n: &Node, beneathQuant: bool) {
        if expr::hasBoundVar(&TNode::from(n)) && !self.d_var_num.contains_key(&TNode::from(n)) {
            self.d_var_num.insert(TNode::from(n), self.d_vars.len());
            self.d_vars.push(TNode::from(n));
            self.d_var_types.push(n.getType(None));
            self.d_match.get_mut().push(TNode::null());
            self.d_match_term.get_mut().push(TNode::null());
            if n.getKind() == Kind::ITE {
                self.registerNode(n, false, false, None);
            } else if n.getKind() == Kind::BOUND_VARIABLE {
                self.d_extra_var.push(n.clone());
            } else {
                for i in 0..n.getNumChildren() {
                    self.flatten(&Node::from(&n[i]), beneathQuant);
                }
            }
        }
    }

    pub fn getVarNum(&self, v: &TNode) -> i32 {
        match self.d_var_num.get(v) {
            Some(&i) => i as i32,
            None => -1,
        }
    }

    pub fn isVar(&self, v: &TNode) -> bool {
        self.d_var_num.contains_key(v)
    }

    pub fn getNumVars(&self) -> usize {
        self.d_vars.len()
    }

    pub fn getVar(&self, i: usize) -> TNode {
        self.d_vars[i].clone()
    }

    /// eikon: cvc5's `var_mg_find`, which returns an iterator: the entry of
    /// variable `i`, if there is one.
    pub fn var_mg_find(&self, i: usize) -> Option<Option<Rc<RefCell<MatchGen>>>> {
        self.d_var_mg.borrow().get(&i).cloned()
    }

    pub fn containsVarMg(&self, i: usize) -> bool {
        self.d_var_mg.borrow().contains_key(&i)
    }

    pub fn matchGeneratorIsValid(&self) -> bool {
        self.d_mg
            .borrow()
            .as_ref()
            .expect("a match generator")
            .isValid()
    }

    pub fn getNextMatch(&self) -> bool {
        self.d_mg
            .borrow_mut()
            .as_mut()
            .expect("a match generator")
            .getNextMatch()
    }

    pub fn reset_round(&self) -> bool {
        for m in self.d_match.borrow_mut().iter_mut() {
            *m = TNode::null();
        }
        for m in self.d_match_term.borrow_mut().iter_mut() {
            *m = TNode::null();
        }
        let tev = if self.parent().atConflictEffort() {
            TermEvaluatorMode::CONFLICT
        } else {
            TermEvaluatorMode::PROP
        };
        {
            let mut im = self.d_instMatch.borrow_mut();
            im.resetAll();
            im.setEvaluatorMode(tev);
        }
        self.d_vars_set.borrow_mut().clear();
        self.d_curr_var_deq.borrow_mut().clear();

        self.d_mg
            .borrow_mut()
            .as_mut()
            .expect("a match generator")
            .reset_round();
        let vmgs: Vec<Option<Rc<RefCell<MatchGen>>>> =
            self.d_var_mg.borrow().values().cloned().collect();
        for vg in vmgs {
            if !vg
                .expect("a variable's match generator")
                .borrow_mut()
                .reset_round()
            {
                return false;
            }
        }
        // now, reset for matching
        self.d_mg
            .borrow_mut()
            .as_mut()
            .expect("a match generator")
            .reset(false);
        true
    }

    pub fn getCurrentRepVar(&self, v: usize) -> usize {
        Assert!(v < self.d_match.borrow().len());
        let m = self.d_match.borrow()[v].clone();
        if !m.isNull() {
            if let Some(&it) = self.d_var_num.get(&m) {
                return self.getCurrentRepVar(it);
            }
        }
        v
    }

    pub fn getCurrentValue(&self, n: &TNode) -> TNode {
        let Some(&it) = self.d_var_num.get(n) else {
            return n.clone();
        };
        let m = self.d_match.borrow()[it].clone();
        if m.isNull() {
            return n.clone();
        }
        self.getCurrentValue(&m)
    }

    pub fn getCurrentExpValue(&self, n: &TNode) -> TNode {
        let Some(&it) = self.d_var_num.get(n) else {
            return n.clone();
        };
        let m = self.d_match.borrow()[it].clone();
        if m.isNull() {
            return n.clone();
        }
        Assert!(m != *n);
        let mt = self.d_match_term.borrow()[it].clone();
        if mt.isNull() {
            return self.getCurrentValue(&m);
        }
        mt
    }

    pub fn getCurrentCanBeEqual(&self, v: usize, n: &TNode, chDiseq: Option<bool>) -> bool {
        let chDiseq = chDiseq.unwrap_or(false);
        // check disequalities
        let dds: Vec<TNode> = match self.d_curr_var_deq.borrow().get(&v) {
            None => return true,
            Some(itd) => itd.keys().cloned().collect(),
        };
        let qs = self.d_qs.get();
        for dd in &dds {
            let cv = self.getCurrentValue(dd);
            if cv == *n {
                return false;
            } else if chDiseq && !self.isVar(n) && !self.isVar(&cv) {
                // they must actually be disequal if we are looking for conflicts
                if !qs.areDisequal(n, &cv) {
                    // TODO : check for entailed disequal
                    return false;
                }
            }
        }

        true
    }

    pub fn addConstraint(
        &self,
        v: usize,
        n: &TNode,
        vn: i32,
        polarity: bool,
        doRemove: bool,
    ) -> i32 {
        Assert!(v < self.d_match.borrow().len());
        // for handling equalities between variables, and disequalities involving
        // variables
        Assert!(doRemove || *n == self.getCurrentValue(n));
        Assert!(doRemove || v == self.getCurrentRepVar(v));
        Assert!(
            doRemove
                || (vn == -1 && self.getVarNum(n) == -1)
                || (vn >= 0 && vn as usize == self.getCurrentRepVar(self.getVarNum(n) as usize))
        );
        let mut n = n.clone();
        if polarity {
            if vn != v as i32 {
                if doRemove {
                    if vn != -1 {
                        let vnu = vn as usize;
                        // if set to this in the opposite direction, clean up opposite instead
                        //           std::map< int, TNode >::iterator itmn = d_match.find( vn
                        //           );
                        if self.d_match.borrow()[vnu] == self.d_vars[v] {
                            return self.addConstraint(
                                vnu,
                                &self.d_vars[v].clone(),
                                v as i32,
                                true,
                                true,
                            );
                        } else {
                            // unsetting variables equal
                            let mut cvd = self.d_curr_var_deq.borrow_mut();
                            if let Some(itd) = cvd.get_mut(&vnu) {
                                // remove disequalities owned by this
                                itd.retain(|_, owner| *owner != v);
                            }
                        }
                    }
                    self.unsetMatch(v);
                    return 1;
                } else {
                    let isGroundRep = false;
                    let mut isGround = false;
                    if vn != -1 {
                        let vnu = vn as usize;
                        if self.d_match.borrow()[v].isNull() {
                            // setting variables equal
                            let mut alreadySet = false;
                            let mvn = self.d_match.borrow()[vnu].clone();
                            if !mvn.isNull() {
                                alreadySet = true;
                                Assert!(!self.isVar(&mvn));
                            }

                            // copy or check disequalities
                            let itd: Option<Vec<TNode>> = self
                                .d_curr_var_deq
                                .borrow()
                                .get(&v)
                                .map(|m| m.keys().cloned().collect());
                            if let Some(itd) = itd {
                                self.d_curr_var_deq.borrow_mut().entry(vnu).or_default();
                                for dd in &itd {
                                    let dv = self.getCurrentValue(dd);
                                    if !alreadySet {
                                        self.d_curr_var_deq
                                            .borrow_mut()
                                            .entry(vnu)
                                            .or_default()
                                            .entry(dv)
                                            .or_insert(v);
                                    } else if mvn == dv {
                                        return -1;
                                    }
                                }
                            }
                            if alreadySet {
                                n = self.getCurrentValue(&n);
                            }
                        } else if self.d_match.borrow()[vnu].isNull() {
                            // set the opposite direction
                            return self.addConstraint(
                                vnu,
                                &self.d_vars[v].clone(),
                                v as i32,
                                true,
                                false,
                            );
                        } else {
                            // are they currently equal
                            let m = self.d_match.borrow();
                            return if m[v] == m[vnu] { 0 } else { -1 };
                        }
                    } else {
                        let mv = self.d_match.borrow()[v].clone();
                        if mv.isNull() {
                            // isGroundRep = true;   ??
                            isGround = true;
                        } else {
                            // compare ground values
                            return if mv == n { 0 } else { -1 };
                        }
                    }
                    if self.setMatch(v, &n, isGroundRep, isGround) {
                        return 1;
                    } else {
                        return -1;
                    }
                }
            } else {
                return 0;
            }
        } else if vn == v as i32 {
            return -1;
        } else if doRemove {
            let mut cvd = self.d_curr_var_deq.borrow_mut();
            let e = cvd.entry(v).or_default();
            Assert!(e.contains_key(&n));
            e.remove(&n);
            return 1;
        } else {
            let exists = self
                .d_curr_var_deq
                .borrow_mut()
                .entry(v)
                .or_default()
                .contains_key(&n);
            if !exists {
                // check if it respects equality
                let mv = self.d_match.borrow()[v].clone();
                if !mv.isNull() {
                    let nv = self.getCurrentValue(&n);
                    if nv == mv {
                        return -1;
                    }
                }
                self.d_curr_var_deq
                    .borrow_mut()
                    .entry(v)
                    .or_default()
                    .insert(n, v);
                return 1;
            } else {
                return 0;
            }
        }
    }

    pub fn setMatch(&self, v: usize, n: &TNode, isGroundRep: bool, isGround: bool) -> bool {
        if !self.getCurrentCanBeEqual(v, n, None) {
            return false;
        }
        if isGroundRep {
            // fail if n does not exist in the relevant domain of each of the argument
            // positions
            let rds: Option<Vec<(TNode, Vec<usize>)>> = self
                .d_var_rel_dom
                .borrow()
                .get(&v)
                .map(|m| m.iter().map(|(k, v)| (k.clone(), v.clone())).collect());
            if let Some(rds) = rds {
                let tdb = self.parent().getTermDatabase();
                for (f, indices) in &rds {
                    for &index in indices {
                        if !tdb.inRelevantDomain(f, index, n) {
                            return false;
                        }
                    }
                }
            }
        }
        if isGround && self.d_vars[v].getKind() == Kind::BOUND_VARIABLE {
            // Set the inst match object if this corresponds to an original variable
            if v < self.d_q[0].getNumChildren() {
                let mut im = self.d_instMatch.borrow_mut();
                // we overwrite, so we must reset/set here
                if !im.get(v).isNull() {
                    im.reset(v);
                }
                if !im.set(v, n) {
                    return false;
                }
            }
            self.d_vars_set.borrow_mut().insert(v);
        }
        // Note that assigning to a variable that an original variable is equal to
        // should trigger the match object. For example, if we have auxiliary
        // variable k and original variable x where x <-> k currently, and we set
        // k -> t, then we should notify the match object that x -> t. However,
        // this is not done, as it would require more complex bookkeeping. Overall,
        // this means that we may fail in some rare cases to eagerly recognize when a
        // substitution is entailed.
        self.d_match.borrow_mut()[v] = n.clone();
        true
    }

    pub fn unsetMatch(&self, v: usize) {
        if self.d_vars[v].getKind() == Kind::BOUND_VARIABLE && self.d_vars_set.borrow().contains(&v)
        {
            self.d_vars_set.borrow_mut().remove(&v);
            // Reset the inst match object if this corresponds to an original variable
            if v < self.d_q[0].getNumChildren() {
                let mut im = self.d_instMatch.borrow_mut();
                if !im.get(v).isNull() {
                    im.reset(v);
                }
            }
        }
        self.d_match.borrow_mut()[v] = TNode::null();
    }

    pub fn isMatchSpurious(&self) -> bool {
        let atConflict = self.parent().atConflictEffort();
        for i in 0..self.getNumVars() {
            let m = self.d_match.borrow()[i].clone();
            if !m.isNull() && !self.getCurrentCanBeEqual(i, &m, Some(atConflict)) {
                return true;
            }
        }
        false
    }

    pub fn isTConstraintSpurious(&self, terms: &[Node]) -> bool {
        if self.base.options().borrow().quantifiers().ievalMode != IevalMode::OFF {
            // We rely on the instantiation evaluator. When the instantiation evaluator
            // is enabled, this method (almost) always returns false. The code may
            // return true based on minor differences in the entailment tests, which
            // would allow us in very rare cases to recognize when an instantiation
            // is spurious.
            return false;
        }
        let parent = self.parent();
        let echeck = parent.getTermRegistry().getEntailmentCheck();
        // check whether the instantiation evaluates as expected
        let mut subs: BTreeMap<TNode, TNode> = BTreeMap::new();
        for (i, t) in terms.iter().enumerate() {
            subs.insert(self.d_q[0][i].clone(), TNode::from(t));
        }
        for ev in &self.d_extra_var {
            let n = self.getCurrentExpValue(&TNode::from(ev));
            subs.insert(TNode::from(ev), n);
        }
        if parent.atConflictEffort() {
            if !echeck.isEntailed_subs(&self.d_q[1], &subs, false, false) {
                return true;
            }
        } else {
            // see if the body of the quantified formula evaluates to a Boolean
            // combination of known terms under the current substitution. We use
            // the helper method evaluateTerm from the entailment check utility.
            //
            // eikon: --cbqi-tconstraint is off (see the header).
            let inst_eval =
                echeck.evaluateTerm_subs(&self.d_q[1], &subs, false, Some(false), Some(true));
            // If it is the case that instantiation can be rewritten to a Boolean
            // combination of terms that exist in the current context, then inst_eval
            // is non-null. Moreover, we insist that inst_eval is not true, or else
            // the instantiation is trivially entailed and hence is spurious.
            if inst_eval.isNull() || (inst_eval.isConst() && *inst_eval.getConst::<bool>()) {
                return true;
            }
        }
        // eikon: no theory constraints (see the header).
        // spurious if quantifiers engine is in conflict
        parent.getState().isInConflict()
    }

    pub fn completeMatch(&self, assigned: &mut Vec<usize>, doContinue: Option<bool>) -> bool {
        let doContinue = doContinue.unwrap_or(false);
        // assign values for variables that were unassigned (usually not necessary,
        // but handles corner cases)
        let mut doFail = false;
        let mut success = true;
        if doContinue {
            doFail = true;
            success = false;
        } else {
            if self.isBaseMatchComplete() {
                return true;
            }
            // solve for interpreted symbol matches
            //    this breaks the invariant that all introduced constraints are over
            //    existing terms
            //
            // eikon: there are none (see the header).
            if success {
                // check what is left to assign
                let mut unassigned: [Vec<usize>; 2] = [Vec::new(), Vec::new()];
                let mut unassigned_tn: [Vec<TypeNode>; 2] = [Vec::new(), Vec::new()];
                for i in 0..self.getNumVars() {
                    if self.d_match.borrow()[i].isNull() {
                        let rindex = if self.d_var_mg.borrow().contains_key(&i) {
                            0
                        } else {
                            1
                        };
                        unassigned[rindex].push(i);
                        unassigned_tn[rindex].push(self.getVar(i).getType(None));
                        assigned.push(i);
                    }
                }
                self.d_unassigned_nvar.set(unassigned[0].len());
                let mut du = self.d_unassigned.borrow_mut();
                let mut dutn = self.d_unassigned_tn.borrow_mut();
                du.clear();
                dutn.clear();
                for i in 0..2 {
                    du.extend(unassigned[i].iter().copied());
                    dutn.extend(unassigned_tn[i].iter().cloned());
                }
                self.d_una_eqc_count.borrow_mut().clear();
                self.d_una_index.set(0);
            }
        }

        let parent = self.parent();
        if !self.d_unassigned.borrow().is_empty() && (success || doContinue) {
            let nunassigned = self.d_unassigned.borrow().len();
            loop {
                let mut invalidMatch = false;
                while (success && self.d_una_index.get() < nunassigned) || invalidMatch || doFail {
                    invalidMatch = false;
                    let una = self.d_una_index.get();
                    if !doFail && una == self.d_una_eqc_count.borrow().len() {
                        // check if it has now been assigned
                        if una < self.d_unassigned_nvar.get() {
                            let u = self.d_unassigned.borrow()[una];
                            if !self.isConstrainedVar(u) {
                                self.d_una_eqc_count.borrow_mut().push(-1);
                            } else {
                                self.varMg(u).borrow_mut().reset(true);
                                self.d_una_eqc_count.borrow_mut().push(0);
                            }
                        } else {
                            self.d_una_eqc_count.borrow_mut().push(0);
                        }
                    } else {
                        let mut failed = false;
                        if !doFail {
                            if una < self.d_unassigned_nvar.get() {
                                let u = self.d_unassigned.borrow()[una];
                                if !self.isConstrainedVar(u)
                                    || self.varMg(u).borrow_mut().getNextMatch()
                                {
                                    self.d_una_index.set(una + 1);
                                } else {
                                    failed = true;
                                }
                            } else {
                                Assert!(doFail || una + 1 == self.d_una_eqc_count.borrow().len());
                                let tn = self.d_unassigned_tn.borrow()[una].clone();
                                let eqcs: Vec<TNode> =
                                    parent.d_eqcs.borrow_mut().entry(tn).or_default().clone();
                                let count = self.d_una_eqc_count.borrow()[una];
                                if count < eqcs.len() as i32 {
                                    let currIndex = count as usize;
                                    self.d_una_eqc_count.borrow_mut()[una] += 1;
                                    let u = self.d_unassigned.borrow()[una];
                                    if self.setMatch(u, &eqcs[currIndex], true, true) {
                                        self.d_match_term.borrow_mut()[u] = TNode::null();
                                        self.d_una_index.set(una + 1);
                                    } else {
                                        invalidMatch = true;
                                    }
                                } else {
                                    failed = true;
                                }
                            }
                        }
                        if doFail || failed {
                            loop {
                                if !doFail {
                                    self.d_una_eqc_count.borrow_mut().pop();
                                } else {
                                    doFail = false;
                                }
                                if self.d_una_index.get() == 0 {
                                    success = false;
                                    break;
                                }
                                self.d_una_index.set(self.d_una_index.get() - 1);
                                if self.d_una_eqc_count.borrow()[self.d_una_index.get()] != -1 {
                                    break;
                                }
                            }
                        }
                    }
                }
                if success {
                    doFail = true;
                }
                if !(success && self.isMatchSpurious()) {
                    break;
                }
            }
        }
        if success {
            return true;
        }
        self.revertMatch(assigned);
        assigned.clear();
        false
    }

    /// eikon: the generator of variable `i`, which completeMatch runs.
    fn varMg(&self, i: usize) -> Rc<RefCell<MatchGen>> {
        self.d_var_mg.borrow()[&i]
            .clone()
            .expect("a variable's match generator")
    }

    pub fn revertMatch(&self, assigned: &[usize]) {
        for &a in assigned {
            self.unsetMatch(a);
        }
    }

    pub fn isConstrainedVar(&self, v: usize) -> bool {
        if let Some(it) = self.d_curr_var_deq.borrow().get(&v) {
            if !it.is_empty() {
                return true;
            }
        }
        let vv = self.getVar(v);
        if self.d_match.borrow().contains(&vv) {
            return true;
        }
        for d in self.d_curr_var_deq.borrow().values() {
            for dd in d.keys() {
                if *dd == vv {
                    return true;
                }
            }
        }
        false
    }

    pub fn getMatch(&self, terms: &mut Vec<Node>) {
        for i in 0..self.d_q[0].getNumChildren() {
            let repVar = self.getCurrentRepVar(i);
            let mt = self.d_match_term.borrow()[repVar].clone();
            let cv: Node = if !mt.isNull() {
                Node::from(&mt)
            } else {
                Node::from(&self.d_match.borrow()[repVar])
            };
            terms.push(cv);
        }
    }
}

/// statistics class
pub struct Statistics {
    pub d_inst_rounds: IntStat,
    pub d_entailment_checks: IntStat,
}

impl Statistics {
    pub fn new(sr: &StatisticsRegistry) -> Self {
        Self {
            d_inst_rounds: sr.registerInt("QuantConflictFind::Inst_Rounds", None),
            d_entailment_checks: sr.registerInt("QuantConflictFind::Entailment_Checks", None),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Effort {
    EFFORT_CONFLICT,
    EFFORT_PROP_EQ,
    EFFORT_INVALID,
}

// Returns the beginning of a range of efforts. The range can be iterated
// through as unsigned using operator++.
fn QcfEffortStart() -> Effort {
    Effort::EFFORT_CONFLICT
}

// Returns the beginning of a range of efforts. The value returned is included
// in the range.
fn QcfEffortEnd(m: QcfMode) -> Effort {
    if m == QcfMode::PROP_EQ {
        Effort::EFFORT_PROP_EQ
    } else {
        Effort::EFFORT_CONFLICT
    }
}

pub struct QuantConflictFind {
    base: QuantifiersModule_data,
    /// eikon: this module, as cvc5's `this`
    d_this: Weak<QuantConflictFind>,
    pub d_statistics: Statistics,
    /// Map from quantified formulas to their info class to compute instances
    d_qinfo: RefCell<BTreeMap<Node, Rc<QuantInfo>>>,
    /// Map from type -> list(eqc) of that type
    d_eqcs: RefCell<BTreeMap<TypeNode, Vec<TNode>>>,
    // optimization: list of quantifiers that depend on ground function
    // applications
    d_func_rel_dom: RefCell<BTreeMap<TNode, Vec<Node>>>,
    d_irr_func: RefCell<BTreeMap<TNode, bool>>,
    d_irr_quant: RefCell<BTreeMap<Node, bool>>,
    /// The current effort
    d_effort: Cell<Effort>,
}

impl QuantConflictFind {
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        qim: &Weak<QuantifiersInferenceManager>,
        qr: &Weak<QuantifiersRegistry>,
        tr: &Weak<TermRegistry>,
    ) -> Rc<Self> {
        let base = QuantifiersModule_data::new(env, qs, qim, qr, tr);
        let d_statistics = Statistics::new(&base.base.statisticsRegistry());
        Rc::new_cyclic(|this| Self {
            base,
            d_this: this.clone(),
            d_statistics,
            d_qinfo: RefCell::new(BTreeMap::new()),
            d_eqcs: RefCell::new(BTreeMap::new()),
            d_func_rel_dom: RefCell::new(BTreeMap::new()),
            d_irr_func: RefCell::new(BTreeMap::new()),
            d_irr_quant: RefCell::new(BTreeMap::new()),
            d_effort: Cell::new(Effort::EFFORT_INVALID),
        })
    }

    pub fn atConflictEffort(&self) -> bool {
        self.d_effort.get() == Effort::EFFORT_CONFLICT
    }

    fn setIrrelevantFunction(&self, f: &TNode) {
        if !self.d_irr_func.borrow().contains_key(f) {
            self.d_irr_func.borrow_mut().insert(f.clone(), true);
            if let Some(qs) = self.d_func_rel_dom.borrow().get(f) {
                let mut irr = self.d_irr_quant.borrow_mut();
                for q in qs {
                    irr.insert(q.clone(), true);
                }
            }
        }
    }

    /// check quantified formula
    ///
    /// This method is called by the above check method for each quantified
    /// formula q. It attempts to find a conflicting or propagating instance for
    /// q, depending on the effort level (d_effort).
    ///
    /// isConflict: this is set to true if we discovered a conflicting instance.
    /// This flag may be set instead of d_conflict if --qcf-all-conflict is true,
    /// in which we continuing adding all conflicts.
    /// addedLemmas: tracks the total number of lemmas added, and is incremented by
    /// this method when applicable.
    fn checkQuantifiedFormula(&self, q: &Node, isConflict: &mut bool, addedLemmas: &mut u32) {
        Assert!(self.d_qinfo.borrow().contains_key(q));
        let qi = self.d_qinfo.borrow()[q].clone();
        if !qi.matchGeneratorIsValid() {
            // quantified formula is not properly set up for matching
            return;
        }

        if !qi.reset_round() {
            // it is typically the case that another conflict (e.g. in the term
            // database) was discovered if we fail here.
            return;
        }
        // try to make a matches making the body false or propagating
        let qstate = self.getState();
        let qinst = self.getInferenceManager().getInstantiate();
        while qi.getNextMatch() {
            if qstate.isInConflict() {
                return;
            }
            // check whether internal match constraints are satisfied
            if qi.isMatchSpurious() {
                continue;
            }
            // check whether match can be completed
            let mut assigned: Vec<usize> = Vec::new();
            if !qi.completeMatch(&mut assigned, None) {
                continue;
            }
            // check whether the match is spurious according to (T-)entailment checks
            let mut terms: Vec<Node> = Vec::new();
            qi.getMatch(&mut terms);
            let tcs = qi.isTConstraintSpurious(&terms);
            if !tcs {
                // otherwise, we have a conflict/propagating instance
                // Process the lemma: either add an instantiation or specific lemmas
                // constructed during the isTConstraintSpurious call, or both.
                let effort = self.d_effort.get();
                let id = if effort == Effort::EFFORT_CONFLICT {
                    InferenceId::QUANTIFIERS_INST_CBQI_CONFLICT
                } else {
                    InferenceId::QUANTIFIERS_INST_CBQI_PROP
                };
                if !qinst.addInstantiation(q, &mut terms, id, None, None) {
                    // This should only happen if the algorithm generates the same
                    // propagating instance twice this round. In this case, return
                    // to avoid exponential behavior.
                    return;
                }
                *addedLemmas += 1;
                if effort == Effort::EFFORT_CONFLICT {
                    // mark relevant: this ensures that quantified formula q is
                    // checked first on the next round. This is an optimization to
                    // ensure that quantified formulas that are more likely to have
                    // conflicting instances are checked earlier.
                    self.getTermRegistry().getModel().markRelevant(q);
                    if self
                        .base
                        .base
                        .options()
                        .borrow()
                        .quantifiers()
                        .cbqiAllConflict
                    {
                        *isConflict = true;
                    } else {
                        qstate.notifyConflictingInst();
                    }
                    return;
                } else if effort == Effort::EFFORT_PROP_EQ {
                    self.getTermRegistry().getModel().markRelevant(q);
                }
            }
            // clean up assigned
            qi.revertMatch(&assigned);
        }
    }
}

impl QuantifiersModule for QuantConflictFind {
    fn QuantifiersModule_data(&self) -> &QuantifiersModule_data {
        &self.base
    }

    /// register quantifier
    fn registerQuantifier(&self, q: &Node) {
        if !self.getQuantifiersRegistry().hasOwnership(q, self) {
            return;
        }
        // make QcfNode structure
        let this = self.d_this.get();
        let qi = QuantInfo::new(
            &self.base.base.env(),
            &self.base.d_qstate,
            &self.base.d_treg,
            &this,
            q,
        );
        self.d_qinfo.borrow_mut().insert(q.clone(), qi);
    }

    /// needs check
    fn needsCheck(&self, level: theory::Effort) -> bool {
        !self.getState().isConflictingInst() && level == theory::EFFORT_FULL
    }

    /// reset round
    fn reset_round(&self, _level: theory::Effort) {
        let mut eqcs = self.d_eqcs.borrow_mut();
        eqcs.clear();

        let ee = self.getEqualityEngine();
        let tdb = self.getTermDatabase();
        for r in EqClassesIterator::new(&ee) {
            if tdb.hasTermCurrent(&r, None) {
                let rtn = r.getType(None);
                // check regardless of options
                if !TermUtil::hasInstConstAttr(&r) {
                    eqcs.entry(rtn).or_default().push(TNode::from(&r));
                }
            }
        }
    }

    /// check
    ///
    /// This method attempts to construct a conflicting or propagating instance.
    /// If such an instance exists, then it makes a call to
    /// Instantiation::addInstantiation.
    fn check(&self, _level: theory::Effort, quant_e: QEffort) {
        let qstate = self.getState();
        let _codeTimer = CodeTimer::new(&qstate.getStats().d_cbqi_time, None);
        if quant_e != QEFFORT_CONFLICT {
            return;
        }
        if qstate.isConflictingInst() {
            return;
        }
        let mut addedLemmas: u32 = 0;
        self.d_statistics.d_inst_rounds.inc();
        self.beginCallDebug();

        // reset the round-specific information
        self.d_irr_func.borrow_mut().clear();
        self.d_irr_quant.borrow_mut().clear();

        let mut isConflict = false;
        let fm = self.getTermRegistry().getModel();
        let nquant = fm.getNumAssertedQuantifiers();
        // for each effort level (find conflict, find propagating)
        let end = QcfEffortEnd(self.base.base.options().borrow().quantifiers().cbqiMode);
        let qreg = self.getQuantifiersRegistry();
        for e in [Effort::EFFORT_CONFLICT, Effort::EFFORT_PROP_EQ] {
            if e < QcfEffortStart() || e > end {
                continue;
            }
            // set the effort (data member for convienence of access)
            self.d_effort.set(e);
            // for each quantified formula
            for i in 0..nquant {
                let q = fm.getAssertedQuantifier(i, Some(true));
                if qreg.hasOwnership(&q, self)
                    && !self.d_irr_quant.borrow().contains_key(&q)
                    && fm.isQuantifierActive(&TNode::from(&q))
                {
                    // check this quantified formula
                    self.checkQuantifiedFormula(&q, &mut isConflict, &mut addedLemmas);
                    if qstate.isConflictingInst() || qstate.isInConflict() {
                        break;
                    }
                }
            }
            // We are done if we added a lemma, or discovered a conflict in another
            // way. An example of the latter case is when two disequal congruent terms
            // are discovered during term indexing.
            if addedLemmas > 0 || qstate.isInConflict() {
                break;
            }
        }
        if isConflict {
            qstate.notifyConflictingInst();
        }
        self.endCallDebug();
    }

    /// Identify this module
    fn identify(&self) -> String {
        "cbqi".to_string()
    }
}
