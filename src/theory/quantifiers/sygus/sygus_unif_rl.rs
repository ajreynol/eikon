//! Port of src/theory/quantifiers/sygus/sygus_unif_rl.{h,cpp}.
//!
//! sygus_unif_rl
//!
//! eikon: `SygusUnifRl` derives from `SygusUnif`, whose members it holds as
//! `base` (docs/porting.md, "Inheritance and virtual methods"). Its methods
//! take `&self`, with its members in `RefCell`s and `Cell`s, borrowed for no
//! longer than a statement that calls no other object (docs/porting.md,
//! "Mutual references"). It passes itself to its decision trees, so it is
//! made with `Rc::new_cyclic` and gives itself out with `this()`; each
//! decision tree, which its point separator points back to, lives in an `Rc`
//! made the same way. The pointers that they keep, to the unification
//! utility, to the decision tree and to the synthesis conjecture, are `Weak`s.
//! A decision tree's pointer to the strategy of its function-to-synthesize,
//! `d_strategy`, is read only by `initialize`, which it is passed to, and is
//! not kept. The point separator's lazy trie is in a `RefCell`, borrowed
//! while the trie calls back the separator, which reads the conditions, the
//! evaluation points and its own cache, never the trie. The nested classes
//! `SygusUnifRl::DecisionTreeInfo` and
//! `SygusUnifRl::DecisionTreeInfo::PointSeparator` are `DecisionTreeInfo` and
//! `PointSeparator`, beside it. The `Trace` statements, and the code under
//! `TraceIsOn`, are not ported.
//!
//! Left out, since safe mode cannot reach them (docs/porting.md, "Safe mode
//! decides the scope"): the branches for the non-default values of three
//! expert options that nothing sets. `--sygus-bool-ite-return-const` is on,
//! so `initializeCandidate` always restricts Boolean ITEs to constant return
//! values; `--sygus-unif-shuffle-cond` is off and
//! `--sygus-unif-cond-independent-no-repeat-sol` is on, so `buildSol` and
//! `buildSolAllCond` lose the parameters that carried them, the conditions are
//! not shuffled, and a repeated solution is always rejected. The alias
//! `NodePairMap`, which nothing uses, is left out, and so is
//! `BoolNodePairHashFunction`, since eikon's hash table hashes the pair
//! itself.
//!
//! The order of `d_cond_mvs` is eikon's own (docs/porting.md, "Hash tables"):
//! it is the order in which `buildSolAllCond` adds the pooled conditions to the
//! decision tree, and in which `recomputeSolHeuristically` offers them, and so
//! it may change which solution is built.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::metakind::MetaKind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::options::quantifiers_options::SygusUnifPiMode;
use crate::smt::env::Env;
use crate::theory::quantifiers::lazy_trie::{
    IndTriePair, LazyTrie, LazyTrieEvaluator, LazyTrieMulti,
};
use crate::theory::quantifiers::sygus::sygus_unif::{
    SygusUnif, SygusUnif_data, SygusUnif_initializeCandidate,
};
use crate::theory::quantifiers::sygus::sygus_unif_strat::{
    EnumTypeInfoStrat, NodeRole, StrategyRestrictions, StrategyType, SygusUnifStrategy,
};
use crate::theory::quantifiers::sygus::synth_conjecture::SynthConjecture;
use crate::theory::quantifiers::sygus::term_database_sygus::TermDbSygus;
use crate::util::hash::{HashMap, HashSet};
use crate::{AlwaysAssert, Assert, AssertEqual, DebugUnhandled, Kind};

pub type BoolNodePair = (bool, Node);
pub type BoolNodePairMap = HashMap<BoolNodePair, Node>;
pub type NodePair = (Node, Node);

/// Sygus unification Refinement Lemmas utility
///
/// This class implement synthesis-by-unification, where the specification is a
/// set of refinement lemmas. With respect to SygusUnif, it's main interface
/// function is addExample, which adds a refinement lemma to the specification.
pub struct SygusUnifRl {
    base: SygusUnif_data,
    /// eikon: the `Weak` to this object, which `this()` follows.
    d_this: Weak<SygusUnifRl>,
    /// reference to the parent conjecture
    d_parent: Weak<SynthConjecture>,
    /// Whether we are using condition pool enumeration
    d_useCondPool: Cell<bool>,
    /// Whether we are additionally using information gain heuristics
    d_useCondPoolIGain: Cell<bool>,
    /* Functions-to-synthesize (a.k.a. candidates) with unification strategies */
    d_unif_candidates: RefCell<HashSet<Node>>,
    /// maps unif functions-to~synhesize to their last built solutions
    d_cand_to_sol: RefCell<BTreeMap<Node, Node>>,
    //
    //  --------------------------------------------------------------
    //      Purification
    //  --------------------------------------------------------------
    //
    /// maps heads of applications of a unif function-to-synthesize to their tuple
    /// of arguments (which constitute a "data point" aka an "evaluation point")
    d_hd_to_pt: RefCell<BTreeMap<Node, Vec<Node>>>,
    /// maps unif candidates to heads of their evaluation points
    d_cand_to_eval_hds: RefCell<BTreeMap<Node, Vec<Node>>>,
    /// maps applications of unif functions-to-synthesize to the result of their
    /// purification
    d_app_to_purified: RefCell<BTreeMap<Node, Node>>,
    /// maps unif functions-to-synthesize to counters of heads of evaluation
    /// points
    d_cand_to_hd_count: RefCell<BTreeMap<Node, u32>>,
    //
    //  --------------------------------------------------------------
    //      Strategy information
    //  --------------------------------------------------------------
    //
    /// maps strategy points in the strategy tree to the above data
    d_stratpt_to_dt: RefCell<BTreeMap<Node, Rc<DecisionTreeInfo>>>,
    /// maps conditional enumerators to strategy points in which they occur
    d_cenum_to_stratpt: RefCell<BTreeMap<Node, Vec<Node>>>,
    /// maps unif candidates to their conditional enumerators
    d_cand_cenums: RefCell<BTreeMap<Node, Vec<Node>>>,
    /// all conditional enumerators
    d_cond_enums: RefCell<Vec<Node>>,
}

impl SygusUnifRl {
    pub fn new(env: &Rc<Env>, p: &Weak<SynthConjecture>) -> Rc<Self> {
        Rc::new_cyclic(|this| SygusUnifRl {
            base: SygusUnif_data::new(env),
            d_this: this.clone(),
            d_parent: p.clone(),
            d_useCondPool: Cell::new(false),
            d_useCondPoolIGain: Cell::new(false),
            d_unif_candidates: RefCell::new(HashSet::default()),
            d_cand_to_sol: RefCell::new(BTreeMap::new()),
            d_hd_to_pt: RefCell::new(BTreeMap::new()),
            d_cand_to_eval_hds: RefCell::new(BTreeMap::new()),
            d_app_to_purified: RefCell::new(BTreeMap::new()),
            d_cand_to_hd_count: RefCell::new(BTreeMap::new()),
            d_stratpt_to_dt: RefCell::new(BTreeMap::new()),
            d_cenum_to_stratpt: RefCell::new(BTreeMap::new()),
            d_cand_cenums: RefCell::new(BTreeMap::new()),
            d_cond_enums: RefCell::new(Vec::new()),
        })
    }

    /// eikon: this object, as cvc5's `this`.
    pub fn this(&self) -> Rc<SygusUnifRl> {
        self.d_this.get()
    }

    /// add refinement lemma
    ///
    /// This adds a lemma to the specification. It returns the purified form
    /// of the lemma based on the method purifyLemma below. The method adds the
    /// head of "evaluation points" to the map eval_hds, where an evaluation point
    /// is a term of the form:
    ///   ev( e1, c1...cn )
    /// where ev is an evaluation function for the sygus deep embedding, e1 is of
    /// sygus datatype type (the "head" of the evaluation point), and c1...cn are
    /// constants. If ev( e1, c1...cn ) is the purified form of ev( e, t1...tn ),
    /// then e1 is added to eval_hds[e]. We add evaluation points to eval_hds only
    /// for those terms that are newly generated by this call (and have not been
    /// returned by a previous call to this method).
    pub fn addRefLemma(&self, lemma: &Node, eval_hds: &mut BTreeMap<Node, Vec<Node>>) -> Node {
        let mut model_guards: Vec<Node> = Vec::new();
        let mut cache: BoolNodePairMap = HashMap::default();
        // cache previous sizes
        let mut prev_n_eval_hds: BTreeMap<Node, u32> = BTreeMap::new();
        for (cp_first, cp_second) in self.d_cand_to_eval_hds.borrow().iter() {
            prev_n_eval_hds.insert(cp_first.clone(), cp_second.len() as u32);
        }

        // Make the purified lemma which will guide the unification utility.
        let mut plem = self.purifyLemma(lemma, false, &mut model_guards, &mut cache);
        if !model_guards.is_empty() {
            model_guards.push(plem.clone());
            plem = self.base.base.nodeManager().mkNode(Kind::OR, &model_guards);
        }
        plem = self.base.base.rewrite(&plem);
        let cand_to_eval_hds: Vec<(Node, Vec<Node>)> = self
            .d_cand_to_eval_hds
            .borrow()
            .iter()
            .map(|(c, hds)| (c.clone(), hds.clone()))
            .collect();
        for (c, cp_second) in &cand_to_eval_hds {
            let prevn = prev_n_eval_hds.get(c).copied().unwrap_or(0);
            for hd in cp_second.iter().skip(prevn as usize) {
                eval_hds.entry(c.clone()).or_default().push(hd.clone());
                // Add new point to respective decision trees
                Assert!(self.d_cand_cenums.borrow().contains_key(c));
                let cenums = self
                    .d_cand_cenums
                    .borrow_mut()
                    .entry(c.clone())
                    .or_default()
                    .clone();
                for cenum in &cenums {
                    Assert!(self.d_cenum_to_stratpt.borrow().contains_key(cenum));
                    let stratpts = self
                        .d_cenum_to_stratpt
                        .borrow_mut()
                        .entry(cenum.clone())
                        .or_default()
                        .clone();
                    for stratpt in &stratpts {
                        let dt = self.d_stratpt_to_dt.borrow().get(stratpt).cloned();
                        Assert!(dt.is_some());
                        // Register new point from new head
                        dt.expect("a decision tree for the strategy point")
                            .d_hds
                            .borrow_mut()
                            .push(hd.clone());
                    }
                }
            }
        }
        plem
    }

    /// whether f is being synthesized with unification strategies. This can be
    /// checked through wehether f has conditional or point enumerators (we use the
    /// former)
    pub fn usingUnif(&self, f: &Node) -> bool {
        self.d_unif_candidates.borrow().contains(f)
    }

    /// get condition for evaluation point
    ///
    /// Returns the strategy point corresponding to the condition of the strategy
    /// point e.
    pub fn getConditionForEvaluationPoint(&self, e: &Node) -> Node {
        let it = self.d_stratpt_to_dt.borrow().get(e).cloned();
        Assert!(it.is_some());
        it.expect("a decision tree for the strategy point")
            .getConditionEnumerator()
    }

    /// set conditional enumerators
    ///
    /// This informs this class that the current set of conditions for evaluation
    /// point e are enumerated by "enums" and have values "conds"; "guard" is
    /// Boolean variable whose semantics correspond to "there is a solution using
    /// at most enums.size() conditions."
    pub fn setConditions(&self, e: &Node, guard: &Node, enums: &[Node], conds: &[Node]) {
        let it = self.d_stratpt_to_dt.borrow().get(e).cloned();
        Assert!(it.is_some());
        // set the conditions for the appropriate tree
        it.expect("a decision tree for the strategy point")
            .setConditions(guard, enums, conds);
    }

    /// retrieve the head of evaluation points for candidate c, if any
    pub fn getEvalPointHeads(&self, c: &Node) -> Vec<Node> {
        self.d_cand_to_eval_hds
            .borrow()
            .get(c)
            .cloned()
            .unwrap_or_default()
    }

    /// Whether we are using condition pool enumeration (Section 4 of Barbosa et al
    /// FMCAD 2019). This is determined by option::sygusUnifPi().
    pub fn usingConditionPool(&self) -> bool {
        self.d_useCondPool.get()
    }

    /// Whether we are additionally using information gain.
    pub fn usingConditionPoolInfoGain(&self) -> bool {
        self.d_useCondPoolIGain.get()
    }

    /// This is called on the refinement lemma and will rewrite applications of
    /// functions-to-synthesize to their respective purified form, i.e. such that
    /// all unification functions are applied over concrete values. Moreover
    /// unification functions are also rewritten such that every different tuple of
    /// arguments has a fresh function symbol applied to it.
    ///
    /// Non-unification functions are also equated to their model values when they
    /// occur as arguments of unification functions.
    ///
    /// A vector of guards with the (negated) equalities between the original
    /// arguments and their model values is populated accordingly.
    ///
    /// When the traversal encounters an application of a unification
    /// function-to-synthesize it will proceed to ensure that the arguments of that
    /// function application are constants (ensureConst becomes "true"). If an
    /// applicatin of a non-unif function-to-synthesize is reached, the requirement
    /// is lifted (ensureConst becomes "false"). This avoides introducing spurious
    /// equalities in model_guards.
    ///
    /// For example if "f" is being synthesized with a unification strategy and "g"
    /// is not then the application
    ///   f(g(f(g(0))))=1
    /// would be purified into
    ///   g(0) = c1 ^ g(f1(c1)) = c3 => f2(c3)
    ///
    /// Similarly
    ///   f(+(0,f(g(0))))
    /// would be purified into
    ///   g(0) = c1 ^ f1(c1) = c2 => f2(+(0,c2))
    ///
    /// This function also populates the maps between candidates, heads and
    /// evaluation points
    fn purifyLemma(
        &self,
        n: &Node,
        ensureConst: bool,
        model_guards: &mut Vec<Node>,
        cache: &mut BoolNodePairMap,
    ) -> Node {
        if let Some(it0) = cache.get(&(ensureConst, n.clone())) {
            return it0.clone();
        }
        // Recurse
        let size = n.getNumChildren();
        let k = n.getKind();
        // We retrive model value now because purified node may not have a value
        let mut nv = n.clone();
        // Whether application of a function-to-synthesize
        let fapp = n.getKind() == Kind::DT_SYGUS_EVAL;
        let mut u_fapp = false;
        let mut nu_fapp = false;
        if fapp {
            let n0 = Node::from(&n[0]);
            Assert!(self.base.d_candidates.borrow().contains(&n0));
            // Whether application of a (non-)unification function-to-synthesize
            u_fapp = self.usingUnif(&n0);
            nu_fapp = !self.usingUnif(&n0);
            // get model value of non-top level applications of functions-to-synthesize
            // occurring under a unification function-to-synthesize
            if ensureConst {
                let it1 = self.d_cand_to_sol.borrow().get(&n0).cloned();
                // if function-to-synthesize, retrieve its built solution to replace in
                // the application before computing the model value
                AlwaysAssert!(!u_fapp || it1.is_some());
                if let Some(it1) = it1 {
                    let cand = TNode::from(&n0);
                    let tmp = n.substitute(&cand, &TNode::from(&it1), None);
                    // should be concrete, can just use the rewriter
                    nv = self.base.base.rewrite(&tmp);
                } else {
                    nv = self.d_parent.get().getModelValue(n);
                }
                Assert!(*n != nv);
            }
        }
        // Travese to purify
        let mut childChanged = false;
        let mut children: Vec<Node> = Vec::new();
        let nm = self.base.base.nodeManager();
        for i in 0..size {
            if i == 0 && fapp {
                children.push(Node::from(&n[i]));
                continue;
            }
            // Arguments of non-unif functions do not need to be constant
            let child = self.purifyLemma(
                &Node::from(&n[i]),
                !nu_fapp && (ensureConst || u_fapp),
                model_guards,
                cache,
            );
            childChanged = childChanged || child != n[i];
            children.push(child);
        }
        let mut nb: Node;
        if childChanged {
            if n.getMetaKind() == MetaKind::PARAMETERIZED {
                children.insert(0, n.getOperator());
            }
            nb = nm.mkNode(k, &children);
        } else {
            nb = n.clone();
        }
        // Map to point enumerator every unification function-to-synthesize
        if u_fapp {
            let it2 = self.d_app_to_purified.borrow().get(&nb).cloned();
            let np = match it2 {
                None => {
                    // Build purified head with fresh skolem and recreate node
                    let nb0 = Node::from(&nb[0]);
                    let count = {
                        let mut counts = self.d_cand_to_hd_count.borrow_mut();
                        let count = counts.entry(nb0.clone()).or_default();
                        let c = *count;
                        *count += 1;
                        c
                    };
                    let name = format!("{}_{}", nb0.toString(), count);
                    let new_f = NodeManager::mkDummySkolem(&name, &nb0.getType(None), None);
                    // Adds new enumerator to map from candidate
                    self.d_cand_to_eval_hds
                        .borrow_mut()
                        .entry(nb0.clone())
                        .or_default()
                        .push(new_f.clone());
                    // Maps new enumerator to its respective tuple of arguments
                    self.d_hd_to_pt
                        .borrow_mut()
                        .insert(new_f.clone(), children[1..].to_vec());
                    // replace first child and rebulid node
                    Assert!(!children.is_empty());
                    children[0] = new_f;
                    let np = nm.mkNode(Kind::DT_SYGUS_EVAL, &children);
                    self.d_app_to_purified
                        .borrow_mut()
                        .insert(nb.clone(), np.clone());
                    np
                }
                Some(np) => np,
            };
            nb = np;
        }
        // Add equality between purified fapp and model value
        if ensureConst && fapp {
            model_guards.push(nm.mkNode(Kind::EQUAL, (&nv, &nb)).negate());
            nb = nv;
        }
        nb = self.base.base.rewrite(&nb);
        // every non-top level application of function-to-synthesize must be reduced
        // to a concrete constant
        Assert!(!ensureConst || nb.isConst());
        cache.insert((ensureConst, n.clone()), nb.clone());
        nb
    }

    /// register strategy
    ///
    /// Initialize the above data for the relevant enumerators in the strategy tree
    /// of candidate variable f. For each strategy point e which there is a
    /// decision tree strategy, we add e to enums. For each strategy with index
    /// i in an strategy point e, if we are not using the strategy, we add i to
    /// unused_strats[e]. This map is later passed to
    /// SygusUnifStrategy::staticLearnRedundantOps.
    fn registerStrategy(
        &self,
        f: &Node,
        enums: &mut Vec<Node>,
        unused_strats: &mut BTreeMap<Node, HashSet<u32>>,
    ) {
        let e = self
            .base
            .d_strategy
            .borrow()
            .get(f)
            .expect("a strategy for the function")
            .getRootEnumerator();
        let mut visited: BTreeMap<Node, BTreeMap<NodeRole, bool>> = BTreeMap::new();
        self.registerStrategyNode(
            f,
            &e,
            NodeRole::role_equal,
            &mut visited,
            enums,
            unused_strats,
        );
    }

    /// register strategy node
    ///
    /// Called while traversing the strategy tree of f. The arguments e and nrole
    /// indicate the current node in the tree we are traversing, and visited
    /// indicates the nodes we have already visited. The arguments enums and
    /// unused_strats are modified as described above.
    fn registerStrategyNode(
        &self,
        f: &Node,
        e: &Node,
        nrole: NodeRole,
        visited: &mut BTreeMap<Node, BTreeMap<NodeRole, bool>>,
        enums: &mut Vec<Node>,
        unused_strats: &mut BTreeMap<Node, HashSet<u32>>,
    ) {
        if visited.entry(e.clone()).or_default().contains_key(&nrole) {
            return;
        }
        visited.entry(e.clone()).or_default().insert(nrole, true);
        let etn = e.getType(None);
        let strats: Vec<Rc<EnumTypeInfoStrat>> = self
            .base
            .d_strategy
            .borrow_mut()
            .get_mut(f)
            .expect("a strategy for the function")
            .getEnumTypeInfo(&etn)
            .getStrategyNode(nrole)
            .d_strats
            .clone();
        for (j, etis) in strats.iter().enumerate() {
            let strat = etis.d_this;
            // is this a simple recursive ITE strategy?
            let mut success = false;
            if strat == StrategyType::strat_ITE && nrole == NodeRole::role_equal {
                success = true;
                for child in &etis.d_cenum[1..=2] {
                    if child.0 != *e || child.1 != nrole {
                        success = false;
                        break;
                    }
                }
                if success {
                    let cond = etis.d_cenum[0].0.clone();
                    Assert!(etis.d_cenum[0].1 == NodeRole::role_ite_condition);
                    // indicate that we will be enumerating values for cond
                    self.registerConditionalEnumerator(f, e, &cond, j as u32);
                    // we will be using a strategy for e
                    enums.push(e.clone());
                }
            }
            if !success {
                unused_strats.entry(e.clone()).or_default().insert(j as u32);
            }
            // TODO: recurse? for (std::pair<Node, NodeRole>& cec : etis->d_cenum)
        }
    }

    /// register conditional enumerator
    ///
    /// Registers that cond is a conditional enumerator for building a (recursive)
    /// decision tree at strategy node e within the strategy tree of f.
    fn registerConditionalEnumerator(&self, f: &Node, e: &Node, cond: &Node, strategy_index: u32) {
        // only allow one decision tree per strategy point
        if self.d_stratpt_to_dt.borrow().contains_key(e) {
            return;
        }
        // we will do unification for this candidate
        self.d_unif_candidates.borrow_mut().insert(f.clone());
        // add to the list of all conditional enumerators
        if !self.d_cond_enums.borrow().contains(cond) {
            self.d_cond_enums.borrow_mut().push(cond.clone());
            self.d_cand_cenums
                .borrow_mut()
                .entry(f.clone())
                .or_default()
                .push(cond.clone());
            self.d_cenum_to_stratpt
                .borrow_mut()
                .entry(cond.clone())
                .or_default()
                .clear();
        }
        // register that this strategy node has a decision tree construction
        let dt = self
            .d_stratpt_to_dt
            .borrow_mut()
            .entry(e.clone())
            .or_insert_with(DecisionTreeInfo::new)
            .clone();
        {
            let mut strategy = self.base.d_strategy.borrow_mut();
            let s = strategy.get_mut(f).expect("a strategy for the function");
            dt.initialize(
                &self.base.base.nodeManager(),
                cond,
                &self.d_this,
                s,
                strategy_index,
            );
        }
        // associate conditional enumerator with strategy node
        self.d_cenum_to_stratpt
            .borrow_mut()
            .entry(cond.clone())
            .or_default()
            .push(e.clone());
    }
}

impl SygusUnif for SygusUnifRl {
    fn SygusUnif_data(&self) -> &SygusUnif_data {
        &self.base
    }

    /// initialize
    fn initializeCandidate(
        &self,
        tds: &Rc<TermDbSygus>,
        f: &Node,
        enums: &mut Vec<Node>,
        strategy_lemmas: &mut BTreeMap<Node, Vec<Node>>,
    ) {
        // initialize
        let mut all_enums: Vec<Node> = Vec::new();
        SygusUnif_initializeCandidate(self, tds, f, &mut all_enums, strategy_lemmas);
        // based on the strategy inferred for each function, determine if we are
        // using a unification strategy that is compatible our approach.
        // eikon: --sygus-bool-ite-return-const, an expert option, is always on.
        let mut restrictions = StrategyRestrictions {
            d_iteReturnBoolConst: true,
            ..StrategyRestrictions::default()
        };
        // register the strategy
        self.registerStrategy(f, enums, &mut restrictions.d_unused_strategies);
        {
            let mut strategy = self.base.d_strategy.borrow_mut();
            let s = strategy.get_mut(f);
            Assert!(s.is_some());
            s.expect("a strategy for the function")
                .staticLearnRedundantOps(strategy_lemmas, Some(&mut restrictions));
        }
        // Copy candidates and check whether CegisUnif for any of them
        if self.d_unif_candidates.borrow().contains(f) {
            self.d_hd_to_pt
                .borrow_mut()
                .entry(f.clone())
                .or_default()
                .clear();
            self.d_cand_to_eval_hds
                .borrow_mut()
                .entry(f.clone())
                .or_default()
                .clear();
            self.d_cand_to_hd_count.borrow_mut().insert(f.clone(), 0);
        }
        // check whether we are using condition enumeration
        let mode = self.base.base.options().borrow().quantifiers().sygusUnifPi;
        self.d_useCondPool
            .set(mode == SygusUnifPiMode::CENUM || mode == SygusUnifPiMode::CENUM_IGAIN);
        self.d_useCondPoolIGain
            .set(mode == SygusUnifPiMode::CENUM_IGAIN);
    }

    /// Notify enumeration (unused)
    fn notifyEnumeration(&self, _e: &Node, _v: &Node, _lemmas: &mut Vec<Node>) {
        // we do not use notify enumeration
        DebugUnhandled!();
    }

    /// Construct solution
    fn constructSolution(&self, sols: &mut Vec<Node>, lemmas: &mut Vec<Node>) -> bool {
        self.initializeConstructSol();
        let mut successful = true;
        let candidates = self.base.d_candidates.borrow().clone();
        for c in &candidates {
            if !self.usingUnif(c) {
                let v = self.d_parent.get().getModelValue(c);
                sols.push(v);
                continue;
            }
            self.initializeConstructSolFor(c);
            let re = self
                .base
                .d_strategy
                .borrow()
                .get(c)
                .expect("a strategy for the function")
                .getRootEnumerator();
            let v = self.constructSol(c, &re, NodeRole::role_equal, 0, lemmas);
            if v.isNull() {
                // we continue trying to build solutions to accumulate potentitial
                // separation conditions from other decision trees
                successful = false;
                continue;
            }
            sols.push(v.clone());
            self.d_cand_to_sol.borrow_mut().insert(c.clone(), v);
        }
        successful
    }

    /// collects data from refinement lemmas to drive solution construction
    ///
    /// In particular it rebuilds d_app_to_pt whenever d_prev_rlemmas is different
    /// from d_rlemmas, in which case we may have added or removed data points
    fn initializeConstructSol(&self) {}

    /// initialize construction solution for function-to-synthesize f
    fn initializeConstructSolFor(&self, _f: &Node) {}

    /// construct sol
    fn constructSol(
        &self,
        f: &Node,
        e: &Node,
        nrole: NodeRole,
        _ind: i32,
        lemmas: &mut Vec<Node>,
    ) -> Node {
        // retrieve strategy information
        let etn = e.getType(None);
        let strats: Vec<Rc<EnumTypeInfoStrat>> = self
            .base
            .d_strategy
            .borrow_mut()
            .get_mut(f)
            .expect("a strategy for the function")
            .getEnumTypeInfo(&etn)
            .getStrategyNode(nrole)
            .d_strats
            .clone();
        if nrole != NodeRole::role_equal {
            return Node::null();
        }
        // is there a decision tree strategy?
        let itd = self.d_stratpt_to_dt.borrow().get(e).cloned();
        // for now only considering simple case of sole "ITE(cond, e, e)" strategy
        let Some(itd) = itd else {
            return Node::null();
        };
        // whether empty set of points
        if self
            .d_cand_to_eval_hds
            .borrow_mut()
            .entry(f.clone())
            .or_default()
            .is_empty()
        {
            return self.d_parent.get().getModelValue(e);
        }
        let etis = strats[itd.getStrategyIndex() as usize].clone();
        let sol = itd.buildSol(&etis.d_cons, lemmas);
        Assert!(self.d_useCondPool.get() || !sol.isNull() || !lemmas.is_empty());
        sol
    }
}

/// This class stores the necessary information for building a decision tree
/// for a particular node in the strategy tree of a candidate variable f.
///
/// eikon: `SygusUnifRl::DecisionTreeInfo`.
pub struct DecisionTreeInfo {
    /// eikon: the `Weak` to this object, which its point separator keeps.
    d_this: Weak<DecisionTreeInfo>,
    /// reference to parent unif util
    pub d_unif: RefCell<Weak<SygusUnifRl>>,
    /// enumerator template (if no templates, nodes in pair are Node::null())
    pub d_template: RefCell<NodePair>,
    /// enumerated condition values, this is set by setConditions(...).
    pub d_conds: RefCell<Vec<Node>>,
    /// gathered evaluation point heads
    pub d_hds: RefCell<Vec<Node>>,
    /// all enumerated model values for conditions
    pub d_cond_mvs: RefCell<HashSet<Node>>,
    /// Pointer to node manager
    d_nm: RefCell<Weak<NodeManager>>,
    /// true and false nodes
    d_true: RefCell<Node>,
    d_false: RefCell<Node>,
    /// Accumulates solutions built when considering all enumerated condition
    /// values (which may generate repeated solutions)
    d_sols: RefCell<HashSet<Node>>,
    /// Conditional enumerator variables corresponding to the condition values in
    /// d_conds. These are used for generating separation lemmas during
    /// buildSol. This is set by setConditions(...).
    d_enums: RefCell<Vec<Node>>,
    /// The guard literal whose semantics is "we need at most d_enums.size()
    /// conditions in our solution. This is set by setConditions(...).
    d_guard: RefCell<Node>,
    /// index of strategy information of strategy node this DT is based on
    ///
    /// this is the index of the strategy (d_strats[index]) in the strategy node
    /// to which this decision tree corresponds, which can be accessed through
    /// the above strategy reference
    d_strategy_index: Cell<u32>,
    /// The enumerator in the strategy tree that stores conditions of the
    /// decision tree.
    d_cond_enum: RefCell<Node>,
    /// Utility for determining how evaluation points are separated by currently
    /// enumerated condiotion values
    d_pt_sep: PointSeparator,
}

impl DecisionTreeInfo {
    pub fn new() -> Rc<Self> {
        Rc::new_cyclic(|this| DecisionTreeInfo {
            d_this: this.clone(),
            d_unif: RefCell::new(Weak::new()),
            d_template: RefCell::new((Node::null(), Node::null())),
            d_conds: RefCell::new(Vec::new()),
            d_hds: RefCell::new(Vec::new()),
            d_cond_mvs: RefCell::new(HashSet::default()),
            d_nm: RefCell::new(Weak::new()),
            d_true: RefCell::new(Node::null()),
            d_false: RefCell::new(Node::null()),
            d_sols: RefCell::new(HashSet::default()),
            d_enums: RefCell::new(Vec::new()),
            d_guard: RefCell::new(Node::null()),
            d_strategy_index: Cell::new(0),
            d_cond_enum: RefCell::new(Node::null()),
            d_pt_sep: PointSeparator::default(),
        })
    }

    /// initializes this class
    pub fn initialize(
        &self,
        nm: &Rc<NodeManager>,
        cond_enum: &Node,
        unif: &Weak<SygusUnifRl>,
        strategy: &mut SygusUnifStrategy,
        strategy_index: u32,
    ) {
        *self.d_nm.borrow_mut() = Rc::downgrade(nm);
        *self.d_cond_enum.borrow_mut() = cond_enum.clone();
        *self.d_unif.borrow_mut() = unif.clone();
        self.d_strategy_index.set(strategy_index);
        *self.d_true.borrow_mut() = nm.mkConst(&true);
        *self.d_false.borrow_mut() = nm.mkConst(&false);
        // Retrieve template
        let eiv = strategy.getEnumInfo(cond_enum);
        *self.d_template.borrow_mut() = (eiv.d_template.clone(), eiv.d_template_arg.clone());
        // Initialize classifier
        self.d_pt_sep.initialize(&self.d_this);
    }

    /// returns index of strategy information of strategy node for this DT
    pub fn getStrategyIndex(&self) -> u32 {
        self.d_strategy_index.get()
    }

    /// builds solution, if possible, using the given constructor
    ///
    /// A solution is possible when all different valued heads can be separated,
    /// i.e. the current set of conditions separates them in a decision tree
    pub fn buildSol(&self, cons: &Node, lemmas: &mut Vec<Node>) -> Node {
        if !self.d_template.borrow().0.isNull() {
            return Node::null();
        }
        // reset the trie
        self.d_pt_sep.d_trie.borrow_mut().clear();
        if self.d_unif.borrow().get().usingConditionPool() {
            self.buildSolAllCond(cons)
        } else {
            self.buildSolMinCond(cons, lemmas)
        }
    }

    /// bulids a solution by considering all condition values ever enumerated
    pub fn buildSolAllCond(&self, cons: &Node) -> Node {
        // model values for evaluation heads
        let mut hd_mv: BTreeMap<Node, Node> = BTreeMap::new();
        // add conditions
        {
            let cond_mvs: Vec<Node> = self.d_cond_mvs.borrow().iter().cloned().collect();
            let mut conds = self.d_conds.borrow_mut();
            conds.clear();
            conds.extend(cond_mvs);
        }
        let num_conds = self.d_conds.borrow().len() as u32;
        for i in 0..num_conds {
            self.d_pt_sep
                .d_trie
                .borrow_mut()
                .addClassifier(&self.d_pt_sep, i);
        }
        // add heads
        let hds = self.d_hds.borrow().clone();
        let parent = self.d_unif.borrow().get().d_parent.get();
        for e in &hds {
            let v = parent.getModelValue(e);
            hd_mv.insert(e.clone(), v);
            let er = self
                .d_pt_sep
                .d_trie
                .borrow_mut()
                .add(e, &self.d_pt_sep, num_conds);
            // are we in conflict?
            if er == *e {
                // new separation class, no conflict
                continue;
            }
            Assert!(hd_mv.contains_key(&er));
            // merged into separation class with same model value, no conflict
            if hd_mv[e] == hd_mv[&er] {
                continue;
            }
            // conflict. Explanation?
            return Node::null();
        }
        let sol = self.extractSol(cons, &mut hd_mv);
        // repeated solution
        if self.d_sols.borrow().contains(&sol) {
            return Node::null();
        }
        self.d_sols.borrow_mut().insert(sol.clone());
        sol
    }

    /// builds a solution by incrementally adding points and conditions to DT
    ///
    /// Differently from the above method, here a condition is only added to the
    /// DT when it's necessary for resolving a separation conflict (i.e. heads
    /// with different values in the same leaf of the DT). Only one value per
    /// condition enumerated is considered.
    ///
    /// If a solution cannot be built, then there are more conflicts to be
    /// resolved than condition enumerators. A conflict lemma is added to lemmas
    /// that forces a new assigment in which the conflict is removed (heads are
    /// made equal) or a new condition is enumerated to try to separate them.
    pub fn buildSolMinCond(&self, cons: &Node, lemmas: &mut Vec<Node>) -> Node {
        let unif = self.d_unif.borrow().get();
        let nm = self.d_nm.borrow().get();
        // model values for evaluation heads
        let mut hd_mv: BTreeMap<Node, Node> = BTreeMap::new();
        // the current explanation of why there has not yet been a separation conflict
        let mut exp: Vec<Node> = Vec::new();
        // is the above explanation ready to be sent out as a lemma?
        let mut exp_conflict = false;
        // the index of the head we are considering
        let mut hd_counter: u32 = 0;
        // the index of the condition we are considering
        let mut c_counter: u32 = 0;
        // do we need to resolve a separation conflict?
        let mut needs_sep_resolve = false;
        // This loop simultaneously builds the solution in terms of a lazy trie
        // (LazyTrieMulti), and checks whether a separation conflict exists. We
        // enforce that the separation conflicts we encounter while building
        // this solution are resolved, in order, by the condition enumerators.
        // If not, then we add a (conflict) lemma stating that the current model
        // value of the condition enumerator must be different. We also call this
        // a "separation lemma".
        //
        // As a simple example, say we have:
        //   evalution heads: (eval e1 0 0), (eval e2 1 2)
        //   conditions: c1
        // where M(e1) = x, M(e2) = y, and M(c1) = x>1. After adding e1 and e2, we are
        // in conflict since { e1, e2 } form a separation class, M(e1)!=M(e2), and
        // M(c1) does not separate e1 and e2 since:
        //   (x>1){x->0,y->0} = (x>1){x->1,y->2} = false
        // Hence, we would fail to build a solution in this case, and instead send a
        // separation lemma of the form:
        //   ~( e1 != e2 ^ c1 = [x<1] )
        //
        // Say we have:
        //   evalution heads: (eval e1 0 0), (eval e2 1 2), (eval e3 1 3)
        //   conditions: c1 c2
        // where M(e1) = x, M(e2) = y, M(e3) = x+1, M(c1) = x>0 and M(c2) = x<0.
        // After adding e1 and e2, { e1, e2 } form a separation class, M(e1)!=M(e2),
        // but M(c1) separates e1 and e2 since
        //   (x>0){x->0,y->0} = false, and
        //   (x>1){x->1,y->2} = true
        // Hence, we get new separation classes { e1 } and { e2 }, and afterwards
        // add e3. We then get { e2, e3 } as a separation class, which is also a
        // conflict since M(e2)!=M(e3). We check if M(c2) resolves this conflict.
        // It does not, since (x<1){x->0,y->0} = (x<1){x->1,y->2} = false. Hence,
        // we get a separation lemma:
        //  ~( c1 = [x>1] ^ e2 != e3 ^ c2 = [x<1] )
        //
        // Say we have:
        //   evalution heads: (eval e1 0 0), (eval e2 1 2), (eval e3 1 3)
        //   conditions: c1
        // where M(e1) = x, M(e2) = x, M(e3) = y, M(c1) = x>0.
        // After adding e1 and e2, we have separation class { e1, e2 }. This is not a
        // conflict since M(e1)=M(e2). We then add e3, obtaining separation class
        // { e1, e2, e3 }, which is in conflict since M(e3)!=M(e1), and the condition
        // c1 does not separate e3 and the representative of this class, e1. Hence we
        // get a separation lemma of the form:
        //  ~( e1 = e2 ^ e1 != e3 ^ c1 = [x>0] )
        //
        // It also may be the case that we exhaust the pool of condition enumerators.
        // Say we have:
        //   evalution heads: (eval e1 0 0), (eval e2 1 2), (eval e3 1 3)
        //   conditions: c1
        // where M(e1) = x, M(e2) = x, M(e3) = y, M(c1) = y>0. After adding e1, e2,
        // and e3, we have a separation class { e1, e2, e3 } that is in conflict
        // since M(e3)!=M(e1). We add the condition c1, which separates into new
        // equivalence classes { e1 }, { e2, e3 }. We are still in separation conflict
        // since M(e3)!=M(e2). However, we do not have any further conditions to use
        // to resolve this conflict. Thus, we add the separation lemma:
        //  ~( e1 = e2 ^ e1 != e3 ^ e2 != e3 ^ c1 = [y>0] ^ G_1 )
        // where G_1 is a guard stating that we use at most 1 condition.
        let mut e = Node::null();
        let mut er = Node::null();
        while (hd_counter as usize) < self.d_hds.borrow().len() || needs_sep_resolve {
            if !needs_sep_resolve {
                // add the head to the trie
                e = self.d_hds.borrow()[hd_counter as usize].clone();
                let mv = unif.d_parent.get().getModelValue(&e);
                hd_mv.insert(e.clone(), mv);
                hd_counter += 1;
                // get the representative of the trie
                er = self
                    .d_pt_sep
                    .d_trie
                    .borrow_mut()
                    .add(&e, &self.d_pt_sep, c_counter);
                // are we in conflict?
                if er == e {
                    // new separation class, no conflict
                    continue;
                }
                Assert!(hd_mv.contains_key(&er));
                if hd_mv[&er] == hd_mv[&e] {
                    // merged into separation class with same model value, no conflict
                    // add to explanation
                    // this states that it mattered that (er = e) at the time that e was
                    // added to the trie. Notice that er and e may become separated later,
                    // but to ensure the overall invariant, this equality must persist in
                    // the explanation.
                    exp.push(er.eqNode(&e));
                    continue;
                }
            }
            // must include in the explanation that we hit a conflict at this point in
            // the construction
            exp.push(e.eqNode(&er).negate());
            // we are in separation conflict, does the next condition resolve this?
            // check whether we have have exhausted our condition pool. If so, we
            // are in conflict and this conflict depends on the guard.
            if c_counter as usize >= self.d_conds.borrow().len() {
                // truncated separation lemma
                Assert!(!self.d_guard.borrow().isNull());
                exp.push(self.d_guard.borrow().clone());
                exp_conflict = true;
                break;
            }
            Assert!((c_counter as usize) < self.d_conds.borrow().len());
            let ce = self.d_enums.borrow()[c_counter as usize].clone();
            let cv = self.d_conds.borrow()[c_counter as usize].clone();
            AssertEqual!(ce.getType(None), cv.getType(None));
            // cache the separation class
            let prev_sep_c: Vec<Node> = self
                .d_pt_sep
                .d_trie
                .borrow_mut()
                .d_rep_to_class
                .entry(er.clone())
                .or_default()
                .clone();
            // add new classifier
            self.d_pt_sep
                .d_trie
                .borrow_mut()
                .addClassifier(&self.d_pt_sep, c_counter);
            c_counter += 1;
            // add to explanation
            // c_exp is a conjunction of testers applied to shared selector chains
            let tds = unif.base.d_tds();
            let c_exp = tds
                .getExplain()
                .getExplanationForEquality_node(&ce, &cv, None);
            exp.push(c_exp);
            // since e is last in its separation class, if it becomes a representative,
            // then it is separated from all values in prev_sep_c
            if self
                .d_pt_sep
                .d_trie
                .borrow()
                .d_rep_to_class
                .contains_key(&e)
            {
                needs_sep_resolve = false;
                continue;
            }
            let e_in_class_of_er = {
                let trie = self.d_pt_sep.d_trie.borrow();
                let itr = trie.d_rep_to_class.get(&er);
                // since er is first in its separation class, it remains a representative
                Assert!(itr.is_some());
                // is e still in the separation class of er?
                itr.is_some_and(|cls| cls.contains(&e))
            };
            if e_in_class_of_er {
                // the condition does not separate e and er
                // this violates the invariant that the i^th conditional enumerator
                // resolves the i^th separation conflict
                exp_conflict = true;
                let ti = tds.getTypeInfo(&ce.getType(None));
                // The reasoning below is only necessary if we use symbolic constructors.
                if !ti.hasSubtermSymbolicCons() {
                    break;
                }
                // Since the explanation of the condition (c_exp above) does not account
                // for builtin subterms, we additionally require that the valuation of
                // the condition is indeed different on the two points.
                // For example, say ce has model value equal to the SyGuS datatype term:
                //   C_leq_xy( 0, 1 )
                // where C_leq_xy is a SyGuS datatype constructor taking two integer
                // constants c_x and c_y, and whose builtin version is:
                //   (0*x + 1*y >= 0)
                // Then, c_exp above is:
                //   is-C_leq_xy( ce )
                // which is added to our explanation of the conflict, which does not
                // account for the values of the arguments of C_leq_xy.
                // Now, say that we are in a separation conflict due to f(1,2) and f(2,3)
                // being assigned different values; the value of ce does not separate
                // these two terms since:
                //   (y>=0) { x -> 1, y -> 2 } = (y>=0) { x -> 2, y -> 3 } = true
                // The code below adds a constraint that states that the above values are
                // the same, which is part of the reason for the conflict. In the above
                // example, we generate:
                //   (DT_SYGUS_EVAL ce 1 2) == (DT_SYGUS_EVAL ce 2 3) { ce -> M(ce) }
                // which unfolds via the SygusEvalUnfold utility to:
                //   ( (c_x ce)*1 + (c_y ce)*2 >= 0 ) == ( (c_x ce)*2 + (c_y ce)*3 >= 0 )
                // where c_x and c_y are the selectors of the subfields of C_leq_xy.
                let mut ceApp: [Node; 2] = [Node::null(), Node::null()];
                let eunf = tds.getEvalUnfold();
                let mut vtm: BTreeMap<Node, Node> = BTreeMap::new();
                vtm.insert(ce.clone(), cv.clone());
                for (r, ceApp_r) in ceApp.iter_mut().enumerate() {
                    let mut cechildren: Vec<Node> = vec![ce.clone()];
                    let ecurr = if r == 0 { &e } else { &er };
                    let ith = unif.d_hd_to_pt.borrow().get(ecurr).cloned();
                    AlwaysAssert!(ith.is_some());
                    cechildren.extend(ith.unwrap_or_default());
                    let mut cea = nm.mkNode(Kind::DT_SYGUS_EVAL, &cechildren);
                    let mut tmpExp: Vec<Node> = Vec::new();
                    cea = eunf.unfold(&cea, &mut vtm, &mut tmpExp, Some(true), Some(true));
                    *ceApp_r = cea;
                }
                let ceAppEq = ceApp[0].eqNode(&ceApp[1]);
                exp.push(ceAppEq);
                break;
            }
            // find the new term to resolve a separation
            let mut new_er = Node::null();
            // scan the previous list and find the representative of the class that e is
            // now in
            {
                let trie = self.d_pt_sep.d_trie.borrow();
                for check_er in &prev_sep_c {
                    if *check_er != er
                        && *check_er != e
                        && let Some(itr) = trie.d_rep_to_class.get(check_er)
                        && itr.contains(&e)
                    {
                        new_er = check_er.clone();
                        break;
                    }
                }
            }
            // should find exactly one
            Assert!(!new_er.isNull());
            er = new_er;
            needs_sep_resolve = true;
        }
        if exp_conflict {
            let mut lemma = nm.mkAnd(&exp);
            lemma = lemma.negate();
            lemmas.push(lemma);
            return Node::null();
        }

        self.extractSol(cons, &mut hd_mv)
    }

    /// get condition enumerator
    pub fn getConditionEnumerator(&self) -> Node {
        self.d_cond_enum.borrow().clone()
    }

    /// set conditions
    pub fn setConditions(&self, guard: &Node, enums: &[Node], conds: &[Node]) {
        Assert!(enums.len() == conds.len());
        // set the guard
        *self.d_guard.borrow_mut() = guard.clone();
        // clear old condition values
        self.d_enums.borrow_mut().clear();
        self.d_conds.borrow_mut().clear();
        // set new condition values
        self.d_enums.borrow_mut().extend(enums.iter().cloned());
        self.d_conds.borrow_mut().extend(conds.iter().cloned());
        // add to condition pool
        if self.d_unif.borrow().get().usingConditionPool() {
            self.d_cond_mvs.borrow_mut().extend(conds.iter().cloned());
        }
    }

    /// extracts solution from decision tree built
    ///
    /// Depending on the active options, the decision tree might be rebuilt
    /// before a solution is extracted, for example to optimize size (smaller
    /// DTs) or chance of having a general solution (information gain heuristics)
    fn extractSol(&self, cons: &Node, hd_mv: &mut BTreeMap<Node, Node>) -> Node {
        // rebuild decision tree using heuristic learning
        if self.d_unif.borrow().get().usingConditionPoolInfoGain() {
            self.recomputeSolHeuristically(hd_mv);
        }
        let nm = self.d_nm.borrow().get();
        self.d_pt_sep.extractSol(&nm, cons, hd_mv)
    }

    /// rebuild decision tree using information gain heuristic
    ///
    /// In a scenario in which the decision tree potentially contains more
    /// conditions than necessary, it is beneficial to rebuild it in a way that
    /// "better" conditions occurr closer to the top.
    ///
    /// The information gain heuristic selects conditions that lead to a
    /// greater reduction of the Shannon entropy in the set of points
    fn recomputeSolHeuristically(&self, hd_mv: &mut BTreeMap<Node, Node>) {
        // reset the trie
        self.d_pt_sep.d_trie.borrow_mut().clear();
        // TODO workaround and not really sure this is the last condition, since I put
        // a set here. Maybe make d_cond_mvs into a vector
        let backup_last_cond = self.d_conds.borrow().last().cloned();
        Assert!(backup_last_cond.is_some());
        let backup_last_cond = backup_last_cond.expect("a condition");
        self.d_conds.borrow_mut().clear();
        let hds = self.d_hds.borrow().clone();
        for e in &hds {
            self.d_pt_sep.d_trie.borrow_mut().add(e, &self.d_pt_sep, 0);
        }
        // init vector of conds
        let conds: Vec<Node> = self.d_cond_mvs.borrow().iter().cloned().collect();
        // recursively build trie by picking best condition for respective points
        self.buildDtInfoGain(&hds, conds, hd_mv, 1);
        // if no condition was added (i.e. points are already classified at root
        // level), use last condition as candidate
        if self.d_conds.borrow().is_empty() {
            self.d_conds.borrow_mut().push(backup_last_cond);
            let last = self.d_conds.borrow().len() as u32 - 1;
            self.d_pt_sep
                .d_trie
                .borrow_mut()
                .addClassifier(&self.d_pt_sep, last);
        }
    }

    /// recursively select (best) conditions to split heads
    ///
    /// At each call picks the best condition based on the information gain
    /// heuristic and splits the set of heads accordingly, then recurses on
    /// them.
    ///
    /// The base case is a set being fully classified (i.e. all heads have the
    /// same value)
    ///
    /// hds is the set of evaluation point heads we must classify with the
    /// values in conds. The classification is guided by how a condition value
    /// splits the heads through its evaluation on the points associated with
    /// the heads. The metric is based on the model values of the heads (hd_mv)
    /// in the resulting splits.
    ///
    /// ind is the current level of indentation (for debugging)
    #[allow(clippy::only_used_in_recursion)]
    fn buildDtInfoGain(
        &self,
        hds: &[Node],
        mut conds: Vec<Node>,
        hd_mv: &mut BTreeMap<Node, Node>,
        ind: i32,
    ) {
        // test if fully classified
        if hds.len() < 2 {
            return;
        }
        let v1 = hd_mv.entry(hds[0].clone()).or_default().clone();
        let size = hds.len();
        let mut i: usize = 1;
        while i < size {
            if *hd_mv.entry(hds[i].clone()).or_default() != v1 {
                break;
            }
            i += 1;
        }
        if i == size {
            return;
        }
        // pick condition to further classify
        let mut maxgain: f64 = -1.0;
        let mut picked_cond: usize = 0;
        let mut splits: Vec<(Vec<Node>, Vec<Node>)> = Vec::new();
        let current_set_entropy = self.getEntropy(hds, hd_mv);
        for (j, cj) in conds.iter().enumerate() {
            let split = self.evaluateCond(hds, cj);
            Assert!(hds.len() == split.0.len() + split.1.len());
            // Use split_fst_entropy and split_snd_entropy to ensure deterministic node
            // ID assignments
            let split_fst_entropy = self.getEntropy(&split.0, hd_mv);
            let split_snd_entropy = self.getEntropy(&split.1, hd_mv);
            let gain = current_set_entropy
                - (split.0.len() as f64 * split_fst_entropy
                    + split.1.len() as f64 * split_snd_entropy)
                    / hds.len() as f64;
            splits.push(split);
            if gain > maxgain {
                maxgain = gain;
                picked_cond = j;
            }
        }
        // add picked condition
        self.d_conds.borrow_mut().push(conds[picked_cond].clone());
        conds.remove(picked_cond);
        let last = self.d_conds.borrow().len() as u32 - 1;
        self.d_pt_sep
            .d_trie
            .borrow_mut()
            .addClassifier(&self.d_pt_sep, last);
        // recurse
        self.buildDtInfoGain(&splits[picked_cond].0, conds.clone(), hd_mv, ind + 1);
        self.buildDtInfoGain(&splits[picked_cond].1, conds, hd_mv, ind + 1);
    }

    /// computes the Shannon entropy of a set of heads
    ///
    /// The entropy depends on how many positive and negative heads are in the
    /// set and in their distribution. The polarity of the evaluation heads is
    /// queried from their model values in hd_mv.
    fn getEntropy(&self, hds: &[Node], hd_mv: &mut BTreeMap<Node, Node>) -> f64 {
        let mut p: f64 = 0.0;
        let mut n: f64 = 0.0;
        let tds = self.d_unif.borrow().get().base.d_tds();
        let d_true = self.d_true.borrow().clone();
        // get number of points evaluated positively and negatively with feature
        for e in hds {
            let mv = hd_mv.entry(e.clone()).or_default().clone();
            if tds.sygusToBuiltin_self(&mv) == d_true {
                p += 1.0;
                continue;
            }
            Assert!(tds.sygusToBuiltin_self(&mv) == *self.d_false.borrow());
            n += 1.0;
        }
        // compute entropy
        if p == 0.0 || n == 0.0 {
            0.0
        } else {
            ((-p / (p + n)) * (p / (p + n)).log2()) - ((n / (p + n)) * (n / (p + n)).log2())
        }
    }

    /// evaluates a condition on a set of points
    ///
    /// The result is two sets of points: those on which the condition holds
    /// and those on which it does not
    fn evaluateCond(&self, pts: &[Node], cond: &Node) -> (Vec<Node>, Vec<Node>) {
        let mut good: Vec<Node> = Vec::new();
        let mut bad: Vec<Node> = Vec::new();
        for pt in pts {
            if self.d_pt_sep.computeCond(cond, pt) == *self.d_true.borrow() {
                good.push(pt.clone());
                continue;
            }
            Assert!(self.d_pt_sep.computeCond(cond, pt) == *self.d_false.borrow());
            bad.push(pt.clone());
        }
        (good, bad)
    }
}

/// Classifies evaluation points according to enumerated condition values
///
/// Maintains the invariant that points evaluated in the same way in the
/// current condition values are kept in the same "separation class."
///
/// eikon: `SygusUnifRl::DecisionTreeInfo::PointSeparator`.
#[derive(Default)]
pub struct PointSeparator {
    /// the lazy trie for building the separation classes
    pub d_trie: RefCell<LazyTrieMulti>,
    /// reference to parent unif util
    d_dt: RefCell<Weak<DecisionTreeInfo>>,
    /// cache of conditions evaluations on heads
    ///
    /// If for example cond is (\lambda xy. x < y) and hd is an evaluation head
    /// in point (hd 0 1), then after invoking computeCond(cond, hd) this map
    /// will contain d_eval_cond_hd[<cond, hd>] = true, since
    ///
    ///   (\lambda xy. x < y) 0 1 evaluates to true
    d_eval_cond_hd: RefCell<BTreeMap<(Node, Node), Node>>,
}

impl LazyTrieEvaluator for PointSeparator {
    /// evaluates the respective evaluation point of the head n on the index-th
    /// condition
    fn evaluate(&self, n: &Node, index: u32) -> Node {
        let dt = self.d_dt.borrow().get();
        Assert!((index as usize) < dt.d_conds.borrow().len());
        // Retrieve respective built_in condition
        let cond = dt.d_conds.borrow()[index as usize].clone();
        self.computeCond(&cond, n)
    }
}

impl PointSeparator {
    /// initializes this class
    pub fn initialize(&self, dt: &Weak<DecisionTreeInfo>) {
        *self.d_dt.borrow_mut() = dt.clone();
    }

    /// extracts solution from decision tree built
    pub fn extractSol(
        &self,
        nm: &NodeManager,
        cons: &Node,
        hd_mv: &mut BTreeMap<Node, Node>,
    ) -> Node {
        let dt = self.d_dt.borrow().get();
        let d_trie = self.d_trie.borrow();
        // Traverse trie and build ITE with cons
        let mut cache: BTreeMap<IndTriePair, Node> = BTreeMap::new();
        let mut visit: Vec<(u32, &LazyTrie)> = Vec::new();
        let root: (u32, &LazyTrie) = (0, &d_trie.d_trie);
        let root_key: IndTriePair = (0, &d_trie.d_trie as *const LazyTrie);
        visit.push(root);
        while let Some((index, trie)) = visit.pop() {
            let cur: IndTriePair = (index, trie as *const LazyTrie);
            // traverse children so results are saved to build node for parent
            if !cache.contains_key(&cur) {
                // leaf
                if trie.d_children.is_empty() {
                    Assert!(hd_mv.contains_key(&trie.d_lazy_child));
                    let v = hd_mv.entry(trie.d_lazy_child.clone()).or_default().clone();
                    cache.insert(cur, v);
                    continue;
                }
                cache.insert(cur, Node::null());
                visit.push((index, trie));
                for p_nt_second in trie.d_children.values() {
                    visit.push((index + 1, p_nt_second));
                }
                continue;
            }
            // retrieve terms of children and build result
            Assert!(cache[&cur].isNull());
            Assert!(trie.d_children.len() == 1 || trie.d_children.len() == 2);
            let mut children: Vec<Node> = vec![Node::null(); 4];
            children[0] = cons.clone();
            children[1] = dt.d_conds.borrow()[index as usize].clone();
            let mut i: usize = 0;
            for (p_nt_first, p_nt_second) in &trie.d_children {
                i = if *p_nt_first.getConst::<bool>() { 2 } else { 3 };
                let key: IndTriePair = (index + 1, p_nt_second as *const LazyTrie);
                Assert!(cache.contains_key(&key));
                children[i] = cache.entry(key).or_default().clone();
                Assert!(!children[i].isNull());
            }
            // condition is useless or result children are equal, no no need for ITE
            if trie.d_children.len() == 1 || children[2] == children[3] {
                cache.insert(cur, children[i].clone());
                continue;
            }
            Assert!(trie.d_children.len() == 2);
            cache.insert(cur, nm.mkNode(Kind::APPLY_CONSTRUCTOR, &children));
        }
        Assert!(cache.contains_key(&root_key));
        Assert!(!cache[&root_key].isNull());
        cache.entry(root_key).or_default().clone()
    }

    /// computes the result of applying cond on the respective point of hd
    ///
    /// If for example cond is (\lambda xy. x < y) and hd is an evaluation head
    /// in point (hd 0 1) this function will result in true, since
    ///   (\lambda xy. x < y) 0 1 evaluates to true
    pub fn computeCond(&self, cond: &Node, hd: &Node) -> Node {
        let cond_hd: (Node, Node) = (cond.clone(), hd.clone());
        if let Some(it) = self.d_eval_cond_hd.borrow().get(&cond_hd) {
            return it.clone();
        }
        let dt = self.d_dt.borrow().get();
        let unif = dt.d_unif.borrow().get();
        let tds = unif.base.d_tds();
        let tn = cond.getType(None);
        let builtin_cond = tds.sygusToBuiltin(cond, &tn);
        // Retrieve evaluation point
        Assert!(unif.d_hd_to_pt.borrow().contains_key(hd));
        let pt: Vec<Node> = unif
            .d_hd_to_pt
            .borrow_mut()
            .entry(hd.clone())
            .or_default()
            .clone();
        // compute the result
        let mut res = tds.evaluateBuiltin(&tn, &builtin_cond, &pt, None);
        // If condition is templated, recompute result accordingly
        let (templ, templ_var) = dt.d_template.borrow().clone();
        if !templ.isNull() {
            res = templ.substitute(&TNode::from(&templ_var), &TNode::from(&res), None);
            res = tds.rewriteNode(&res);
        }
        Assert!(res.isConst());
        self.d_eval_cond_hd
            .borrow_mut()
            .insert(cond_hd, res.clone());
        res
    }
}
