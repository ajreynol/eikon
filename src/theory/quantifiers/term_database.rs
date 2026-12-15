//! Port of src/theory/quantifiers/term_database.{h,cpp}.
//!
//! Term database class.
//!
//! The virtual methods of TermDb (`finishResetInternal`, `addTermInternal`,
//! `getOperatorsFor`, `getOperatorRepresentative` and
//! `checkCongruentDisequal`) are overridden only by the higher-order term
//! database, which safe mode excludes with higher-order logic, so TermDb is a
//! struct and they are its methods. Left out with it: `d_ho_type_match_pred`,
//! which only the higher-order term database reads, and `d_termsContext` and
//! `d_termsContextUse`, which nothing reads (docs/cvc5-changes.md, "Code that
//! nothing reaches"). `--inst-max-level`, which `isTermEligibleForInstantiation`
//! and `getOrMakeTypeFreshVariable` read, is an expert option, so it keeps
//! its default, -1, and the branches for other values are left out
//! (docs/porting.md, "Safe mode decides the scope").
//!
//! The quantifiers state and registry, owned by the quantifiers theory, are
//! `Weak`s, and so is the inference manager, which `finishInit` sets. The
//! maps that cvc5 changes in non-`const` methods are behind `RefCell`s; its
//! `std::map`s are `BTreeMap`s and its `unordered_map` a `HashMap`, over
//! which nothing iterates.
//!
//! eikon: cvc5's `getTermArgTrie` returns a pointer into a map of tries that
//! TermDb owns, valid until the next `reset` clears the map. Here each trie
//! of the map is in an `Rc`, and `getTermArgTrie` returns a `TNodeTrieRef`,
//! which holds that `Rc` and, for the trie of an equivalence class, the key of
//! its child, and dereferences to the trie (decided by Claude, 2026-12-15, to
//! confirm). A trie is complete when it is lent: `computeUfTerms` and
//! `computeUfEqcTerms` build it before they put it in the map, once a round.

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};
use std::ops::Deref;
use std::rc::{Rc, Weak};

use crate::ProofRule;
use crate::SkolemId;
use crate::base::pointer::Pointer;
use crate::context::cdhashmap::CDHashMap;
use crate::context::cdhashset::CDHashSet;
use crate::context::cdlist::CDList;
use crate::context::context::Context;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_trie::TNodeTrie;
use crate::expr::sort_to_term::SortToTerm;
use crate::expr::type_node::TypeNode;
use crate::options::TermDbMode;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::CDPOverwrite;
use crate::proof::proof_generator::ProofGenerator;
use crate::proof::proof_node::Pf;
use crate::proof::proof_node_algorithm::getCongRule;
use crate::proof::trust_id::TrustId;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::inference_id::InferenceId;
use crate::theory::inference_manager_buffered::InferenceManagerBuffered;
use crate::theory::lemma_property::LemmaProperty;
use crate::theory::quantifiers::ematching::trigger_term_info::TriggerTermInfo;
use crate::theory::quantifiers::quant_util::QuantifiersUtil;
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_registry::QuantifiersRegistry;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::term_util::TermUtil;
use crate::theory::theory::{EFFORT_STANDARD, Effort};
use crate::theory::theory_id::{THEORY_FIRST, THEORY_LAST, TheoryId};
use crate::theory::theory_state::TheoryState;
use crate::theory::uf::equality_engine_iterator::EqClassIterator;
use crate::{Assert, DebugUnhandled};

/// Context-dependent list of nodes
pub struct DbList {
    /// The list
    pub d_list: CDList<Node>,
}

impl DbList {
    pub fn new(c: &Context) -> Self {
        Self {
            d_list: CDList::new(c, None, None),
        }
    }
}

/// A trie that TermDb lends: cvc5's pointer into the map of tries (see the
/// header).
#[derive(Clone)]
pub struct TNodeTrieRef {
    /// The trie of the map
    d_trie: Rc<TNodeTrie>,
    /// The key of the child that is lent, if not the whole trie
    d_child: Option<TNode>,
}

impl Deref for TNodeTrieRef {
    type Target = TNodeTrie;

    fn deref(&self) -> &TNodeTrie {
        match &self.d_child {
            None => &self.d_trie,
            Some(c) => self.d_trie.d_data.get(c).expect("the child of a lent trie"),
        }
    }
}

/// A proof generator for proving simple congruence lemmas discovered by
/// TermDb.
pub struct DeqCongProofGenerator {
    base: EnvObj,
}

impl DeqCongProofGenerator {
    pub fn new(env: &Rc<Env>) -> Self {
        Self {
            base: EnvObj::new(env),
        }
    }
}

impl ProofGenerator for DeqCongProofGenerator {
    /// The lemma is of the form:
    /// (=> (and (= ti si) .. (= tj sj)) (= (f t1 ... tn) (f s1 ... sn)))
    /// which can be proven by a congruence step.
    fn getProofFor(&self, fact: &Node) -> Option<Pf> {
        Assert!(fact.getKind() == Kind::IMPLIES);
        Assert!(fact[1].getKind() == Kind::EQUAL);
        let a = Node::from(&fact[1][0]);
        let b = Node::from(&fact[1][1]);
        let mut assumps: Vec<Node> = Vec::new();
        if fact[0].getKind() == Kind::AND {
            assumps.extend((&fact[0]).into_iter().map(Node::from));
        } else {
            assumps.push(Node::from(&fact[0]));
        }
        let pnm = self
            .base
            .env()
            .getProofNodeManager()
            .expect("a proof without a proof node manager");
        let cdp = CDProof::new(&pnm, None, "CDProof", true);
        if a.getOperator() != b.getOperator() {
            // TODO: wishue #158, likely corresponds to a higher-order term
            // indexing conflict.
            cdp.addTrustedStep(
                fact,
                TrustId::QUANTIFIERS_PREPROCESS,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            return Some(cdp.getProofFor(fact));
        }
        Assert!(a.getNumChildren() == b.getNumChildren());
        let mut cargs: Vec<Node> = Vec::new();
        let cr = getCongRule(&a, &mut cargs);
        let nchild = a.getNumChildren();
        let mut premises: Vec<Node> = Vec::new();
        for i in 0..nchild {
            let eq = a[i].eqNode(&b[i]);
            premises.push(eq.clone());
            if a[i] == b[i] {
                cdp.addStep(
                    &eq,
                    ProofRule::REFL,
                    &[],
                    &[Node::from(&a[i])],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            } else {
                Assert!(assumps.contains(&eq));
            }
        }
        let fact1 = Node::from(&fact[1]);
        cdp.addStep(
            &fact1,
            cr,
            &premises,
            &cargs,
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        let pfn = cdp.getProofFor(&fact1);
        pnm.mkScope(&pfn, &mut assumps, true, false, &Node::null())
    }

    /// identify
    fn identify(&self) -> String {
        "DeqCongProofGenerator".to_string()
    }
}

/// Term Database
/// This class is a key utility used by
/// a number of approaches for quantifier instantiation,
/// including E-matching, conflict-based instantiation,
/// and model-based instantiation.
/// The primary responsibilities for this class are to :
/// (1) Maintain a list of all ground terms that exist in the quantifier-free
///     solvers, as notified through the master equality engine.
/// (2) Build TNodeTrie objects that index all ground terms, per operator.
/// Like other utilities, its reset(...) function is called
/// at the beginning of full or last call effort checks.
/// This initializes the database for the round. However,
/// notice that TNodeTrie objects are computed
/// lazily for performance reasons.
pub struct TermDb {
    base: EnvObj,
    /// The quantifiers state object
    d_qstate: Weak<QuantifiersState>,
    /// Pointer to the quantifiers inference manager
    d_qim: RefCell<Option<Weak<QuantifiersInferenceManager>>>,
    /// The quantifiers registry
    d_qreg: Weak<QuantifiersRegistry>,
    /// Whether we are tracking relevant terms
    d_trackRlv: bool,
    /// terms processed
    d_processed: CDHashSet<Node>,
    /// map from types to ground terms for that type
    d_typeMap: CDHashMap<TypeNode, Option<Rc<DbList>>>,
    /// list of all operators
    d_ops: CDList<Node>,
    /// map from operators to ground terms for that operator
    d_opMap: CDHashMap<Node, Option<Rc<DbList>>>,
    /// select op map
    d_par_op_map: RefCell<BTreeMap<Node, BTreeMap<TypeNode, Node>>>,
    /// boolean terms
    #[allow(dead_code)]
    d_true: Node,
    #[allow(dead_code)]
    d_false: Node,
    /// map from type nodes to a fresh variable we introduced
    d_type_fv: RefCell<HashMap<TypeNode, Node>>,
    /// inactive map
    d_inactive_map: CDHashMap<Node, bool>,
    /// count of the number of non-redundant ground terms per operator
    d_op_nonred_count: RefCell<BTreeMap<Node, i32>>,
    /// mapping from terms to representatives of their arguments
    d_arg_reps: RefCell<BTreeMap<TNode, Vec<TNode>>>,
    /// map from operators to trie
    d_func_map_trie: RefCell<BTreeMap<Node, Rc<TNodeTrie>>>,
    d_func_map_eqc_trie: RefCell<BTreeMap<Node, Rc<TNodeTrie>>>,
    /// Mapping from operators to their representative relevant domains. The
    /// size of the range is equal to the arity of the domain symbol. The
    /// terms in each vector are the representatives that occur in a term for
    /// that argument position (see inRelevantDomain).
    d_fmapRelDom: RefCell<BTreeMap<Node, Vec<Vec<TNode>>>>,
    /// has map
    d_has_map: CDHashSet<Node>,
    /// map from reps to a term in eqc in d_has_map
    d_term_elig_eqc: RefCell<BTreeMap<Node, Node>>,
    /// A proof generator for disequal congruent terms
    d_dcproof: Option<Rc<dyn ProofGenerator>>,
}

impl TermDb {
    pub fn new(env: &Rc<Env>, qs: &Weak<QuantifiersState>, qr: &Weak<QuantifiersRegistry>) -> Self {
        let base = EnvObj::new(env);
        let context = base.context();
        let nm = base.nodeManager();
        let tdbmode = base.options().borrow().quantifiers().termDbMode;
        let d_dcproof = if base.options().borrow().smt().produceProofs {
            Some(Rc::new(DeqCongProofGenerator::new(env)) as Rc<dyn ProofGenerator>)
        } else {
            None
        };
        Self {
            d_qstate: qs.clone(),
            d_qim: RefCell::new(None),
            d_qreg: qr.clone(),
            d_trackRlv: tdbmode == TermDbMode::RELEVANT
                || tdbmode == TermDbMode::RELEVANT_ALL_DELAY,
            d_processed: CDHashSet::new(&context),
            d_typeMap: CDHashMap::new(&context),
            d_ops: CDList::new(&context, None, None),
            d_opMap: CDHashMap::new(&context),
            d_par_op_map: RefCell::new(BTreeMap::new()),
            d_true: nm.mkConst(&true),
            d_false: nm.mkConst(&false),
            d_type_fv: RefCell::new(HashMap::new()),
            d_inactive_map: CDHashMap::new(&context),
            d_op_nonred_count: RefCell::new(BTreeMap::new()),
            d_arg_reps: RefCell::new(BTreeMap::new()),
            d_func_map_trie: RefCell::new(BTreeMap::new()),
            d_func_map_eqc_trie: RefCell::new(BTreeMap::new()),
            d_fmapRelDom: RefCell::new(BTreeMap::new()),
            d_has_map: CDHashSet::new(&context),
            d_term_elig_eqc: RefCell::new(BTreeMap::new()),
            d_dcproof,
            base,
        }
    }

    /// Finish init, which sets the inference manager
    pub fn finishInit(&self, qim: &Weak<QuantifiersInferenceManager>) {
        *self.d_qim.borrow_mut() = Some(qim.clone());
    }

    /// get number of operators
    pub fn getNumOperators(&self) -> usize {
        self.d_ops.size()
    }

    /// get operator at index i
    pub fn getOperator(&self, i: usize) -> Node {
        Assert!(i < self.d_ops.size());
        self.d_ops.index(i).clone()
    }

    /// ground terms for operator
    /// Get the number of ground terms with operator f that have been added to
    /// the database
    pub fn getNumGroundTerms(&self, f: &TNode) -> usize {
        match self.opList(&Node::from(f)) {
            Some(l) => l.d_list.size(),
            None => 0,
        }
    }

    /// get ground term for operator
    /// Get the i^th ground term with operator f that has been added to the
    /// database
    pub fn getGroundTerm(&self, f: &TNode, i: usize) -> Node {
        if let Some(l) = self.opList(&Node::from(f)) {
            Assert!(i < l.d_list.size());
            return l.d_list.index(i).clone();
        }
        DebugUnhandled!();
        Node::null()
    }

    /// Get ground term list
    pub fn getGroundTermList(&self, f: &TNode) -> Option<Rc<DbList>> {
        self.opList(&Node::from(f))
    }

    /// get num type terms
    /// Get the number of ground terms of tn that have been added to the
    /// database
    pub fn getNumTypeGroundTerms(&self, tn: &TypeNode) -> usize {
        match self.typeList(tn) {
            Some(l) => l.d_list.size(),
            None => 0,
        }
    }

    /// get type ground term
    /// Returns the i^th ground term of type tn
    pub fn getTypeGroundTerm(&self, tn: &TypeNode, i: usize) -> Node {
        if let Some(l) = self.typeList(tn) {
            Assert!(i < l.d_list.size());
            return l.d_list.index(i).clone();
        }
        DebugUnhandled!();
        Node::null()
    }

    /// get or make ground term
    /// Returns the first ground term of type tn, or makes one if none exist.
    /// If reqVar is true, then the ground term must be a variable.
    pub fn getOrMakeTypeGroundTerm(&self, tn: &TypeNode, reqVar: Option<bool>) -> Node {
        let reqVar = reqVar.unwrap_or(false);
        if let Some(l) = self.typeList(tn) {
            Assert!(!l.d_list.empty());
            if !reqVar {
                return l.d_list.index(0).clone();
            }
            for v in l.d_list.begin() {
                if v.isVar() {
                    return v.clone();
                }
            }
        }
        self.getOrMakeTypeFreshVariable(tn)
    }

    /// make fresh variable
    /// Returns a fresh variable of type tn.
    /// This will return only a single fresh
    /// variable per type.
    pub fn getOrMakeTypeFreshVariable(&self, tn: &TypeNode) -> Node {
        if let Some(k) = self.d_type_fv.borrow().get(tn) {
            return k.clone();
        }
        let nm = self.base.nodeManager();
        let sm = nm.getSkolemManager();
        let cacheVals = vec![nm.mkConst(&SortToTerm::new(tn))];
        let k = sm.mkSkolemFunction_cacheVals(SkolemId::GROUND_TERM, &cacheVals);
        // eikon: --inst-max-level is -1 (see the header)
        self.d_type_fv.borrow_mut().insert(tn.clone(), k.clone());
        k
    }

    /// get match operator for term n
    /// If n has a kind that we index, this function will
    /// typically return n.getOperator().
    /// However, for parametric operators f, the match operator is an arbitrary
    /// chosen f-application.  For example, consider array select:
    /// A : (Array Int Int)
    /// B : (Array Bool Int)
    /// We require that terms like (select A 1) and (select B 2) are indexed in
    /// separate
    /// data structures despite the fact that
    ///    (select A 1).getOperator()==(select B 2).getOperator().
    /// Hence, for the above terms, we may return:
    /// getMatchOperator( (select A 1) ) = (select A 1), and
    /// getMatchOperator( (select B 2) ) = (select B 2).
    /// The match operator is the first instance of an application of the
    /// parametric operator of its type.
    /// If n has a kind that we do not index (like ADD),
    /// then this function returns Node::null().
    pub fn getMatchOperator(&self, n: &TNode) -> Node {
        let k = n.getKind();
        // datatype operators may be parametric, always assume they are
        // eikon: not SEP_PTO, which safe mode excludes (see
        // ematching/trigger_term_info.rs)
        if k == Kind::SELECT
            || k == Kind::STORE
            || k == Kind::SET_UNION
            || k == Kind::SET_INTER
            || k == Kind::SET_SUBSET
            || k == Kind::SET_MINUS
            || k == Kind::SET_MEMBER
            || k == Kind::SET_SINGLETON
            || k == Kind::APPLY_SELECTOR
            || k == Kind::APPLY_TESTER
            || k == Kind::HO_APPLY
            || k == Kind::SEQ_NTH
            || k == Kind::STRING_LENGTH
            || k == Kind::BITVECTOR_UBV_TO_INT
            || k == Kind::INT_TO_BITVECTOR
        {
            // since it is parametric, use a particular one as op
            let tn = n[0].getType(None);
            let op = n.getOperator();
            let mut parOpMap = self.d_par_op_map.borrow_mut();
            if let Some(ito) = parOpMap.get(&op)
                && let Some(it) = ito.get(&tn)
            {
                return it.clone();
            }
            parOpMap.entry(op).or_default().insert(tn, Node::from(n));
            return Node::from(n);
        } else if TriggerTermInfo::isAtomicTriggerKind(k) {
            return n.getOperator();
        }
        Node::null()
    }

    /// Is matchable? true if the above method is non-null
    pub fn isMatchable(&self, n: &TNode) -> bool {
        !self.getMatchOperator(n).isNull()
    }

    /// Add a term to the database, which registers it as a term that may be
    /// matched with via E-matching, and can be used in entailment tests below.
    pub fn addTerm(&self, n: &Node) {
        if self.d_processed.contains(n) {
            return;
        }
        self.d_processed.insert(n);
        if !TermUtil::hasInstConstAttr(n) {
            let dlt = self.getOrMkDbListForType(&n.getType(None));
            dlt.d_list.push_back(n);
            // if this is an atomic trigger, consider adding it
            let op = self.getMatchOperator(n);
            if !op.isNull() {
                let dlo = self.getOrMkDbListForOp(&op);
                dlo.d_list.push_back(n);
                // If we are higher-order, we may need to register more terms.
                self.addTermInternal(n);
            }
        } else {
            self.setTermInactive(n);
        }
        if !n.isClosure() {
            for nc in &**n {
                self.addTerm(&Node::from(nc));
            }
        }
    }

    /// eikon: the list of terms of operator f, if any.
    fn opList(&self, f: &Node) -> Option<Rc<DbList>> {
        self.d_opMap.find(f).and_then(|it| it.get().clone())
    }

    /// eikon: the list of terms of type tn, if any.
    fn typeList(&self, tn: &TypeNode) -> Option<Rc<DbList>> {
        self.d_typeMap.find(tn).and_then(|it| it.get().clone())
    }

    /// Get the currently added ground terms of the given type
    pub fn getOrMkDbListForType(&self, tn: &TypeNode) -> Rc<DbList> {
        if let Some(l) = self.typeList(tn) {
            return l;
        }
        let dl = Rc::new(DbList::new(&self.base.context()));
        self.d_typeMap.insert(tn, &Some(dl.clone()));
        dl
    }

    /// Get the currently added ground terms for the given operator
    pub fn getOrMkDbListForOp(&self, op: &TNode) -> Rc<DbList> {
        let opn = Node::from(op);
        if let Some(l) = self.opList(&opn) {
            return l;
        }
        let dl = Rc::new(DbList::new(&self.base.context()));
        self.d_opMap.insert(&opn, &Some(dl.clone()));
        Assert!(op.getKind() != Kind::BOUND_VARIABLE);
        self.d_ops.push_back(&opn);
        dl
    }

    /// get term arg index for all f-applications in the current context
    pub fn getTermArgTrie(&self, f: &Node) -> Option<TNodeTrieRef> {
        let f = self.getOperatorRepresentative(f);
        self.computeUfTerms(&f);
        self.d_func_map_trie.borrow().get(&f).map(|t| TNodeTrieRef {
            d_trie: t.clone(),
            d_child: None,
        })
    }

    /// get the term arg trie for f-applications in the equivalence class of
    /// eqc.
    pub fn getTermArgTrie_eqc(&self, eqc: &Node, f: &Node) -> Option<TNodeTrieRef> {
        let f = self.getOperatorRepresentative(f);
        self.computeUfEqcTerms(&f);
        let tries = self.d_func_map_eqc_trie.borrow();
        let itut = tries.get(&f)?;
        if eqc.isNull() {
            return Some(TNodeTrieRef {
                d_trie: itut.clone(),
                d_child: None,
            });
        }
        let key = TNode::from(eqc);
        if itut.d_data.contains_key(&key) {
            Some(TNodeTrieRef {
                d_trie: itut.clone(),
                d_child: Some(key),
            })
        } else {
            None
        }
    }

    /// get congruent term
    /// If possible, returns a term t such that:
    /// (1) t is a term that is currently indexed by this database,
    /// (2) t is of the form f( t1, ..., tk ) and n is of the form
    /// f( s1, ..., sk ), where ti is in the equivalence class of si for
    /// i=1...k.
    pub fn getCongruentTerm(&self, f: &Node, n: &Node) -> TNode {
        let f = self.getOperatorRepresentative(f);
        self.computeUfTerms(&f);
        let trie = self.d_func_map_trie.borrow().get(&f).cloned();
        if let Some(trie) = trie {
            self.computeArgReps(n);
            let reps = self
                .d_arg_reps
                .borrow()
                .get(&TNode::from(n))
                .cloned()
                .unwrap_or_default();
            return trie.existsTerm(&reps);
        }
        TNode::null()
    }

    /// get congruent term
    /// If possible, returns a term t such that:
    /// (1) t is a term that is currently indexed by this database,
    /// (2) t is of the form f( t1, ..., tk ) where ti is in the
    ///     equivalence class of args[i] for i=1...k.
    /// If not possible, return the null node.
    pub fn getCongruentTerm_args(&self, f: &Node, args: &[TNode]) -> TNode {
        let f = self.getOperatorRepresentative(f);
        self.computeUfTerms(&f);
        let trie = self
            .d_func_map_trie
            .borrow_mut()
            .entry(f)
            .or_default()
            .clone();
        trie.existsTerm(args)
    }

    /// in relevant domain
    /// Returns true if there is at least one term t such that:
    /// (1) t is a term that is currently indexed by this database,
    /// (2) t is of the form f( t1, ..., tk ) and ti is in the
    ///     equivalence class of r.
    pub fn inRelevantDomain(&self, f: &TNode, i: usize, r: &TNode) -> bool {
        // notice if we are not higher-order, getOperatorRepresentative is a
        // no-op
        let f = self.getOperatorRepresentative(&Node::from(f));
        self.computeUfTerms(&f);
        if let Some(ee) = self.qstate().getEqualityEngine() {
            Assert!(!ee.hasTerm(r) || ee.getRepresentative(r) == *r);
        }
        if let Some(it) = self.d_fmapRelDom.borrow().get(&f) {
            Assert!(i < it.len());
            let rd = &it[i];
            return rd.contains(r);
        }
        false
    }

    /// is the term n active in the current context?
    /// By default, all terms are active. A term is inactive if:
    /// (1) it is congruent to another term
    /// (2) it is irrelevant based on the term database mode. This includes
    /// terms that only appear in literals that are not relevant.
    /// (3) it contains instantiation constants (used for CEGQI and cannot be
    /// used in instantiation).
    /// (4) it is explicitly set inactive by a call to setTermInactive(...).
    /// We store whether a term is inactive in a SAT-context-dependent map.
    pub fn isTermActive(&self, n: &Node) -> bool {
        self.d_inactive_map.find(n).is_none()
    }

    /// set that term n is inactive in this context.
    pub fn setTermInactive(&self, n: &Node) {
        self.d_inactive_map.index(n).set(&true);
    }

    /// has term current
    /// This function is used in cases where we restrict which terms appear in
    /// the database, such as for heuristics used in local theory extensions
    /// and for --term-db-mode=relevant.
    /// It returns whether the term n should be indexed in the current context.
    /// If the argument useMode is true, then this method returns a value
    /// based on the option termDbMode.
    /// Otherwise, it returns the lookup in the map d_has_map.
    pub fn hasTermCurrent(&self, n: &Node, useMode: Option<bool>) -> bool {
        if !useMode.unwrap_or(true) {
            return self.d_has_map.contains(n);
        }
        // some assertions are not sent to EE
        if self.base.options().borrow().quantifiers().termDbMode == TermDbMode::ALL {
            return true;
        } else if self.d_trackRlv {
            return self.d_has_map.contains(n);
        }
        DebugUnhandled!("TermDb::hasTermCurrent: Unknown termDbMode");
        false
    }

    /// is term eligble for instantiation?
    pub fn isTermEligibleForInstantiation(&self, n: &TNode, _f: &TNode) -> bool {
        // eikon: --inst-max-level is -1 (see the header)
        // it cannot have instantiation constants, which originate from
        // counterexample-guided instantiation strategies.
        !TermUtil::hasInstConstAttr(&Node::from(n))
    }

    /// get eligible term in equivalence class of r
    pub fn getEligibleTermInEqc(&self, r: &TNode) -> Node {
        if self.isTermEligibleForInstantiation(r, &TNode::null()) {
            return Node::from(r);
        }
        let rn = Node::from(r);
        if let Some(h) = self.d_term_elig_eqc.borrow().get(&rn) {
            return h.clone();
        }
        let mut h = Node::null();
        let ee = self
            .qstate()
            .getEqualityEngine()
            .expect("an equality engine");
        for n in EqClassIterator::new(r, &ee) {
            if self.isTermEligibleForInstantiation(&n, &TNode::null()) {
                h = n;
                break;
            }
        }
        self.d_term_elig_eqc.borrow_mut().insert(rn, h.clone());
        h
    }

    /// Set has term. This marks that n should be added to the term indicies
    /// used for E-matching when term-db is RELEVANT or RELEVANT_ALL_DELAY.
    /// This method is called on all terms that appear in assertions, and on
    /// all terms that appear in the master equality engine at last call
    /// effort if term-db is RELEVANT_ALL_DELAY.
    /// @param n the term to add.
    pub fn setHasTerm(&self, n: &Node) {
        let mut visit: Vec<Node> = vec![n.clone()];
        while let Some(cur) = visit.pop() {
            if !self.d_has_map.contains(&cur) {
                self.d_has_map.insert(&cur);
                visit.extend((&*cur).into_iter().map(Node::from));
            }
        }
    }

    fn qstate(&self) -> Rc<QuantifiersState> {
        self.d_qstate.get()
    }

    /// Finish reset internal, called at the end of reset(e). Returning false
    /// will cause the overall reset to return false.
    fn finishResetInternal(&self, _e: Effort) -> bool {
        // do nothing
        true
    }

    /// Add term internal, called when addTerm(n) is called
    fn addTermInternal(&self, _n: &Node) {
        // do nothing
    }

    /// Get operators that we know are equivalent to f, typically only f
    /// itself
    fn getOperatorsFor(&self, f: &Node, ops: &mut Vec<Node>) {
        ops.push(f.clone());
    }

    /// get the chosen representative for operator op
    fn getOperatorRepresentative(&self, op: &Node) -> Node {
        op.clone()
    }

    /// This method is called when terms a and b are indexed by the same
    /// operator, and have equivalent arguments. This method checks if we are
    /// in conflict, which is the case if a and b are disequal in the equality
    /// engine. If so, it adds any additional arguments that explain why
    /// a = b, e.g. the equivalence of their operators if their operators are
    /// different.
    fn checkCongruentDisequal(&self, a: &TNode, b: &TNode, _exp: &mut Vec<Node>) -> bool {
        self.qstate().areDisequal(a, b)
    }

    /// compute uf eqc terms :
    /// Ensure entries for f are in d_func_map_eqc_trie for all equivalence
    /// classes
    fn computeUfEqcTerms(&self, f: &Node) {
        Assert!(*f == self.getOperatorRepresentative(f));
        if self.d_func_map_eqc_trie.borrow().contains_key(f) {
            return;
        }
        let mut tnt = TNodeTrie::new();
        // get the matchable operators in the equivalence class of f
        let mut ops: Vec<Node> = Vec::new();
        self.getOperatorsFor(f, &mut ops);
        let ee = self
            .qstate()
            .getEqualityEngine()
            .expect("an equality engine");
        for ff in &ops {
            let dbl = self.getOrMkDbListForOp(ff);
            let n_terms = dbl.d_list.size();
            for k in 0..n_terms {
                let n = dbl.d_list.index(k).clone();
                if self.hasTermCurrent(&n, None) && self.isTermActive(&n) {
                    self.computeArgReps(&n);
                    let r = if ee.hasTerm(&n) {
                        ee.getRepresentative(&n)
                    } else {
                        TNode::from(&n)
                    };
                    let reps = self
                        .d_arg_reps
                        .borrow()
                        .get(&TNode::from(&n))
                        .cloned()
                        .unwrap_or_default();
                    tnt.d_data
                        .entry(r)
                        .or_default()
                        .addTerm(&TNode::from(&n), &reps);
                }
            }
        }
        self.d_func_map_eqc_trie
            .borrow_mut()
            .insert(f.clone(), Rc::new(tnt));
    }

    /// compute uf terms
    /// Ensure that an entry for f is in d_func_map_trie
    fn computeUfTerms(&self, f: &Node) {
        if self.d_op_nonred_count.borrow().contains_key(f) {
            // already computed
            return;
        }
        Assert!(*f == self.getOperatorRepresentative(f));
        self.d_op_nonred_count.borrow_mut().insert(f.clone(), 0);
        // get the matchable operators in the equivalence class of f
        let mut ops: Vec<Node> = Vec::new();
        self.getOperatorsFor(f, &mut ops);
        let nm = self.base.nodeManager();
        let qstate = self.qstate();
        // eikon: the trie of f, put in the map once it is built (see the
        // header); cvc5 makes its entry at the first term it adds
        let mut trie: Option<TNodeTrie> = None;
        let finish = |trie: Option<TNodeTrie>| {
            if let Some(t) = trie {
                self.d_func_map_trie
                    .borrow_mut()
                    .insert(f.clone(), Rc::new(t));
            }
        };
        for ff in &ops {
            let Some(dbl) = self.opList(ff) else {
                // no terms for this operator
                continue;
            };
            let n_terms = dbl.d_list.size();
            for k in 0..n_terms {
                let n = dbl.d_list.index(k).clone();
                // to be added to term index, term must be relevant, and exist
                // in EE
                if !self.hasTermCurrent(&n, None) || !qstate.hasTerm(&n) {
                    continue;
                }
                if !self.isTermActive(&n) {
                    continue;
                }
                self.computeArgReps(&n);
                let reps = self
                    .d_arg_reps
                    .borrow()
                    .get(&TNode::from(&n))
                    .cloned()
                    .unwrap_or_default();
                Assert!(qstate.hasTerm(&n));
                let at = Node::from(
                    trie.get_or_insert_with(TNodeTrie::new)
                        .addOrGetTerm(&TNode::from(&n), &reps),
                );
                Assert!(qstate.hasTerm(&at));
                if at != n && qstate.areEqual(&at, &n) {
                    self.setTermInactive(&n);
                    continue;
                }
                let mut antec: Vec<Node> = Vec::new();
                if self.checkCongruentDisequal(&at, &n, &mut antec) {
                    Assert!(at.getNumChildren() == n.getNumChildren());
                    for k in 0..at.getNumChildren() {
                        if at[k] != n[k] {
                            antec.push(nm.mkNode(Kind::EQUAL, (&at[k], &n[k])));
                            Assert!(qstate.areEqual(&at[k], &n[k]));
                        }
                    }
                    let lem = nm.mkNode(Kind::IMPLIES, (&nm.mkAnd(&antec), &at.eqNode(&n)));
                    let qim = self
                        .d_qim
                        .borrow()
                        .as_ref()
                        .expect("TermDb without an inference manager")
                        .get();
                    qim.addPendingLemma(
                        &lem,
                        InferenceId::QUANTIFIERS_TDB_DEQ_CONG,
                        Some(LemmaProperty::NONE),
                        self.d_dcproof.as_ref(),
                        None,
                    );
                    qstate.notifyInConflict();
                    finish(trie);
                    return;
                }
                // Also populate relevant domain. Note this only will add if the
                // term is non-congruent, which is why we wait to compute it
                // here.
                {
                    let mut relDom = self.d_fmapRelDom.borrow_mut();
                    let frds = relDom.entry(f.clone()).or_default();
                    let rsize = reps.len();
                    // ensure the relevant domain vector has been allocated
                    frds.resize(rsize, Vec::new());
                    for (i, r) in reps.iter().enumerate() {
                        let frd = &mut frds[i];
                        if !frd.contains(r) {
                            frd.push(r.clone());
                        }
                    }
                }
                *self
                    .d_op_nonred_count
                    .borrow_mut()
                    .entry(f.clone())
                    .or_default() += 1;
            }
        }
        finish(trie);
    }

    /// compute arg reps
    /// Ensure that an entry for n is in d_arg_reps
    fn computeArgReps(&self, n: &Node) {
        let key = TNode::from(n);
        if self.d_arg_reps.borrow().contains_key(&key) {
            return;
        }
        let ee = self
            .qstate()
            .getEqualityEngine()
            .expect("an equality engine");
        let tars: Vec<TNode> = (&**n)
            .into_iter()
            .map(|nc| {
                if ee.hasTerm(nc) {
                    ee.getRepresentative(nc)
                } else {
                    nc.clone()
                }
            })
            .collect();
        self.d_arg_reps.borrow_mut().insert(key, tars);
    }
}

impl QuantifiersUtil for TermDb {
    /// presolve (called once per user check-sat)
    fn presolve(&self) {}

    /// reset (calculate which terms are active)
    fn reset(&self, effort: Effort) -> bool {
        if effort == EFFORT_STANDARD {
            // not used at standard effort
            return true;
        }
        self.d_op_nonred_count.borrow_mut().clear();
        self.d_arg_reps.borrow_mut().clear();
        self.d_func_map_trie.borrow_mut().clear();
        self.d_func_map_eqc_trie.borrow_mut().clear();
        self.d_fmapRelDom.borrow_mut().clear();

        let qstate = self.qstate();
        Assert!(qstate.getEqualityEngine().is_some_and(|ee| ee.consistent()));

        // compute has map
        if self.d_trackRlv {
            self.d_term_elig_eqc.borrow_mut().clear();
            let logicInfo = qstate.getLogicInfo();
            for t in THEORY_FIRST.0..THEORY_LAST.0 {
                let theoryId = TheoryId(t);
                if !logicInfo.isTheoryEnabled(theoryId) {
                    continue;
                }
                // Mark all terms that appear in assertions as relevant. Note
                // that terms in internal facts are marked relevant when they
                // are asserted, see Valuation::notifyInternalFact.
                for a in qstate.facts(theoryId) {
                    self.setHasTerm(&a.d_assertion);
                }
            }
        }
        // finish reset
        self.finishResetInternal(effort)
    }

    /// register quantified formula
    fn registerQuantifier(&self, q: &Node) {
        let qreg = self.d_qreg.get();
        Assert!(q[0].getNumChildren() == qreg.getNumInstantiationConstants(q));
        for i in 0..q[0].getNumChildren() {
            let ic = qreg.getInstantiationConstant(q, i);
            self.setTermInactive(&ic);
        }
    }

    /// identify
    fn identify(&self) -> String {
        "TermDb".to_string()
    }
}
