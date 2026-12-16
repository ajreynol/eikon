//! Port of src/theory/quantifiers/sygus/cegis_unif.{h,cpp}.
//!
//! cegis with unification techinques.
//!
//! eikon: `CegisUnifEnumDecisionStrategy` derives from `DecisionStrategyFmf`,
//! whose members it holds as `base`, and `CegisUnif` derives from `Cegis`,
//! whose members it holds as `base` (docs/porting.md, "Inheritance and virtual
//! methods"). Their methods take `&self`, with their members in `Cell`s and
//! `RefCell`s, borrowed for no longer than a statement that calls no other
//! object (docs/porting.md, "Mutual references"). The decision strategy
//! registers itself with the decision manager, so it is made with
//! `Rc::new_cyclic` and gives itself out with `this()`; `CegisUnif` holds it,
//! and its unification utility, which passes itself to its decision trees, in
//! `Rc`s. The objects they do not own (the inference manager, the synthesis
//! conjecture) are kept by `Weak`s, and the sygus term database by an `Rc`, as
//! `SygusModule` keeps it. The strategy's `initialize` overload that takes
//! the strategy points is `initialize_pts`, since `DecisionStrategy::initialize`
//! keeps the name (docs/porting.md, "Conventions"). `setUpEnumerator` takes the
//! strategy point whose information it updates, where cvc5 passes a reference
//! to that information. The nested class
//! `CegisUnifEnumDecisionStrategy::StrategyPtInfo` is `StrategyPtInfo`, beside
//! it. The `Trace` statements, and the code under `TraceIsOn`, are not ported.
//!
//! Left out as code that nothing reaches (cvc5-changes.md, "Code that nothing
//! reaches"): the members `d_null` of both classes and `CegisUnif`'s
//! `d_cenum_to_strat_pt`, which nothing reads or writes.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::sygus_grammar::SygusGrammar;
use crate::expr::type_node::TypeNode;
use crate::options::quantifiers_options::SygusUnifPiMode;
use crate::smt::env::Env;
use crate::theory::datatypes::sygus_datatype_utils::getSygusTermSize;
use crate::theory::decision_manager::StrategyId;
use crate::theory::decision_strategy::{
    DecisionStrategy, DecisionStrategyFmf, DecisionStrategyFmf_data,
    DecisionStrategyFmf_getNextDecisionRequest, DecisionStrategyFmf_initialize,
};
use crate::theory::inference_id::InferenceId;
use crate::theory::inference_manager_buffered::InferenceManagerBuffered;
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::sygus::cegis::{
    Cegis, Cegis_constructCandidates, Cegis_data, Cegis_initialize,
    Cegis_processConstructCandidates, Cegis_usingRepairConst,
};
use crate::theory::quantifiers::sygus::sygus_module::{SygusModule, SygusModule_data};
use crate::theory::quantifiers::sygus::sygus_unif::SygusUnif;
use crate::theory::quantifiers::sygus::sygus_unif_rl::SygusUnifRl;
use crate::theory::quantifiers::sygus::synth_conjecture::SynthConjecture;
use crate::theory::quantifiers::sygus::term_database_sygus::{EnumeratorRole, TermDbSygus};
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::theory::theory_state::TheoryState;
use crate::util::rational::Rational;
use crate::{AlwaysAssert, Assert, AssertEqual, Integer, Kind};

/// Cegis Unif Enumerators Decision Strategy
///
/// This class enforces a decision strategy that limits the number of
/// unique values given to the set of heads of evaluation points and conditions
/// enumerators for these points, which are variables of sygus datatype type that
/// are introduced by CegisUnif.
///
/// It maintains a set of guards, call them G_uq_1 ... G_uq_n, where the
/// semantics of G_uq_i is "for each type, the heads of evaluation points of that
/// type are interpreted as a value in a set whose cardinality is at most i".
/// We also enforce that the number of condition enumerators for evaluation
/// points is equal to (n-1).
///
/// To enforce this, we introduce sygus enumerator(s) of the same type as the
/// heads of evaluation points and condition enumerators registered to this class
/// and add lemmas that enforce that these terms are equal to at least one
/// enumerator (see registerEvalPtAtSize).
pub struct CegisUnifEnumDecisionStrategy {
    base: DecisionStrategyFmf_data,
    /// eikon: the `Weak` to this object, which `this()` follows.
    d_this: Weak<CegisUnifEnumDecisionStrategy>,
    /// Reference to the quantifiers inference manager
    d_qim: Weak<QuantifiersInferenceManager>,
    /// sygus term database of d_qe
    d_tds: Rc<TermDbSygus>,
    /// reference to the parent conjecture
    d_parent: Weak<SynthConjecture>,
    /// Whether we are using condition pool enumeration (Section 4 of Barbosa et al
    /// FMCAD 2019). This is determined by option::sygusUnifPi().
    d_useCondPool: bool,
    /// whether this module has been initialized
    d_initialized: Cell<bool>,
    /// map strategy points to the above info
    d_ce_info: RefCell<BTreeMap<Node, StrategyPtInfo>>,
    /// the "virtual" enumerator
    ///
    /// This enumerator is used for enforcing fairness. In particular, we relate
    /// its size to the number of conditions allocated by this class such that:
    ///    ~G_uq_i => size(d_virtual_enum) >= floor( log2( i-1 ) )
    /// In other words, if we are using (i-1) conditions in our solution,
    /// the size of the virtual enumerator is at least the floor of the log (base
    /// two) of (i-1). Due to the default fairness scheme in the quantifier-free
    /// datatypes solver (if --sygus-fair-max is enabled), this ensures that other
    /// enumerators are allowed to have at least this size. This affect other
    /// fairness schemes in an analogous fashion. In particular, we enumerate
    /// based on the tuples for (term size, #conditions):
    ///   (0,0), (0,1)                                             [size 0]
    ///   (0,2), (0,3), (1,1), (1,2), (1,3)                        [size 1]
    ///   (0,4), ..., (0,7), (1,4), ..., (1,7), (2,0), ..., (2,7)  [size 2]
    ///   (0,8), ..., (0,15), (1,8), ..., (1,15), ...              [size 3]
    d_virtual_enum: RefCell<Node>,
}

/// information per initialized type
///
/// eikon: `CegisUnifEnumDecisionStrategy::StrategyPtInfo`.
#[derive(Default)]
pub struct StrategyPtInfo {
    /// strategy point for this type
    pub d_pt: Node,
    /// the set of enumerators we have allocated for this strategy point
    ///
    /// Index 0 stores the return value enumerators, and index 1 stores the
    /// conditional enumerators. We have that
    ///   d_enums[0].size()==d_enums[1].size()+1.
    pub d_enums: [Vec<Node>; 2],
    /// the type of conditional enumerators for this strategy point
    pub d_ce_type: TypeNode,
    /// The set of evaluation points of this type. In models, we ensure that
    /// each of these are equal to one of d_enums[0].
    pub d_eval_points: Vec<Node>,
    /// symmetry breaking lemma template for this strategy point
    ///
    /// Each pair stores (the symmetry breaking lemma template, argument (to be
    /// instantiated) of symmetry breaking lemma template).
    ///
    /// Index 0 stores the symmetry breaking lemma template for return values,
    /// index 1 stores the template for conditions.
    pub d_sbt_lemma_tmpl: [(Node, Node); 2],
}

impl CegisUnifEnumDecisionStrategy {
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        qim: &Weak<QuantifiersInferenceManager>,
        tds: &Rc<TermDbSygus>,
        parent: &Weak<SynthConjecture>,
    ) -> Rc<Self> {
        let base = DecisionStrategyFmf_data::new(env, qs.get().getValuation());
        let mode = base.base.options().borrow().quantifiers().sygusUnifPi;
        let d_useCondPool = mode == SygusUnifPiMode::CENUM || mode == SygusUnifPiMode::CENUM_IGAIN;
        Rc::new_cyclic(|this| CegisUnifEnumDecisionStrategy {
            base,
            d_this: this.clone(),
            d_qim: qim.clone(),
            d_tds: tds.clone(),
            d_parent: parent.clone(),
            d_useCondPool,
            d_initialized: Cell::new(false),
            d_ce_info: RefCell::new(BTreeMap::new()),
            d_virtual_enum: RefCell::new(Node::null()),
        })
    }

    /// eikon: this object, as cvc5's `this`.
    pub fn this(&self) -> Rc<CegisUnifEnumDecisionStrategy> {
        self.d_this.get()
    }

    /// initialize candidates
    ///
    /// Notify this class that it will be managing enumerators for the vector
    /// of strategy points es. This function should only be called once.
    ///
    /// Each strategy point in es should be such that we are using a
    /// synthesis-by-unification approach for its candidate.
    #[allow(clippy::needless_range_loop)]
    pub fn initialize_pts(
        &self,
        es: &[Node],
        e_to_cond: &BTreeMap<Node, Node>,
        strategy_lemmas: &BTreeMap<Node, Vec<Node>>,
    ) {
        Assert!(!self.d_initialized.get());
        self.d_initialized.set(true);
        if es.is_empty() {
            return;
        }
        // initialize type information for candidates
        let nm = self.base.base.nodeManager();
        for e in es {
            // currently, we allocate the same enumerators for candidates of the same
            // type
            let mut ce_info = self.d_ce_info.borrow_mut();
            let info = ce_info.entry(e.clone()).or_default();
            info.d_pt = e.clone();
            let itcc = e_to_cond.get(e);
            Assert!(itcc.is_some());
            let cond = itcc.expect("the condition of the strategy point").clone();
            info.d_ce_type = cond.getType(None);
            // initialize the symmetry breaking lemma templates
            for index in 0..2 {
                Assert!(info.d_sbt_lemma_tmpl[index].0.isNull());
                let sp = if index == 0 { e } else { &cond };
                let Some(it) = strategy_lemmas.get(sp) else {
                    continue;
                };
                // collect lemmas for removing redundant ops for this candidate's type
                let d_sbt_lemma = if it.len() == 1 {
                    it[0].clone()
                } else {
                    nm.mkNode(Kind::AND, it)
                };
                info.d_sbt_lemma_tmpl[index] = (d_sbt_lemma, sp.clone());
            }
        }
        // register this strategy
        let ds: Rc<dyn DecisionStrategy> = self.this();
        self.d_qim
            .get()
            .getDecisionManager()
            .expect("a decision manager")
            .registerStrategy(StrategyId::STRAT_QUANT_CEGIS_UNIF_NUM_ENUMS, &ds, None);

        // create single condition enumerator for each decision tree strategy
        if self.d_useCondPool {
            // allocate a condition enumerator for each candidate
            let keys: Vec<Node> = self.d_ce_info.borrow().keys().cloned().collect();
            for c in &keys {
                let ce_type = self.d_ce_info.borrow()[c].d_ce_type.clone();
                let ceu = NodeManager::mkDummySkolem("cu", &ce_type, None);
                self.setUpEnumerator(&ceu, c, 1);
            }
        }
    }

    /// get the current set of enumerators for strategy point e
    ///
    /// Index 0 adds the set of return value enumerators to es, index 1 adds the
    /// set of condition enumerators to es.
    pub fn getEnumeratorsForStrategyPt(&self, e: &Node, es: &mut Vec<Node>, index: u32) {
        // the number of active enumerators is related to the current cost value
        let mut num_enums: u32 = 0;
        let has_num_enums = self.getAssertedLiteralIndex(&mut num_enums);
        AlwaysAssert!(has_num_enums);
        num_enums += 1;
        if index == 1 {
            // we always use (cost-1) conditions, or 1 if in the indepedent case
            num_enums = if !self.d_useCondPool {
                num_enums - 1
            } else {
                1
            };
        }
        if num_enums > 0 {
            let ce_info = self.d_ce_info.borrow();
            let itc = ce_info.get(e);
            Assert!(itc.is_some());
            let itc = itc.expect("information for the strategy point");
            Assert!(num_enums as usize <= itc.d_enums[index as usize].len());
            es.extend(
                itc.d_enums[index as usize][..num_enums as usize]
                    .iter()
                    .cloned(),
            );
        }
    }

    /// register evaluation point for candidate
    ///
    /// This notifies this class that eis is a set of heads of evaluation points
    /// for strategy point e, where e was passed to initialize in the vector es.
    ///
    /// This may add new lemmas of the form described above
    /// registerEvalPtAtSize on the output channel of d_qe.
    pub fn registerEvalPts(&self, eis: &[Node], e: &Node) {
        // candidates of the same type are managed
        {
            let mut ce_info = self.d_ce_info.borrow_mut();
            let it = ce_info.get_mut(e);
            Assert!(it.is_some());
            it.expect("information for the strategy point")
                .d_eval_points
                .extend(eis.iter().cloned());
        }
        // register at all already allocated sizes
        for ei in eis {
            AssertEqual!(ei.getType(None), e.getType(None));
            let mut j: usize = 0;
            while j < self.base.d_literals.borrow().len() {
                let lit = self.base.d_literals.borrow()[j].clone();
                self.registerEvalPtAtSize(e, ei, &lit, j as u32 + 1);
                j += 1;
            }
        }
    }

    /// Registers an enumerator and adds symmetry breaking lemmas
    ///
    /// The symmetry breaking lemmas are generated according to the stored
    /// information from the enumerator's respective strategy point and whether it
    /// is a condition or return value enumerator. For the latter we add symmetry
    /// breaking lemmas that force enumerators to consider values in an increasing
    /// order of size.
    ///
    /// eikon: si is the strategy point whose information cvc5 passes.
    fn setUpEnumerator(&self, e: &Node, si: &Node, index: u32) {
        let nm = self.base.base.nodeManager();
        let qim = self.d_qim.get();
        let (sbt_lemma_tmpl, e_prev, d_pt) = {
            let ce_info = self.d_ce_info.borrow();
            let info = &ce_info[si];
            (
                info.d_sbt_lemma_tmpl[index as usize].clone(),
                info.d_enums[index as usize].last().cloned(),
                info.d_pt.clone(),
            )
        };
        // instantiate template for removing redundant operators
        if !sbt_lemma_tmpl.0.isNull() {
            let templ = sbt_lemma_tmpl.0;
            let templ_var = TNode::from(&sbt_lemma_tmpl.1);
            let sym_break_red_ops = templ.substitute(&templ_var, &TNode::from(e), None);
            qim.lemma(
                &TNode::from(&sym_break_red_ops),
                InferenceId::QUANTIFIERS_SYGUS_UNIF_PI_REM_OPS,
                None,
            );
        }
        // symmetry breaking between enumerators
        if let Some(e_prev) = e_prev
            && index == 0
        {
            let size_e = nm.mkNode(Kind::DT_SIZE, e);
            let size_e_prev = nm.mkNode(Kind::DT_SIZE, &e_prev);
            let sym_break = nm.mkNode(Kind::GEQ, (&size_e, &size_e_prev));
            qim.lemma(
                &TNode::from(&sym_break),
                InferenceId::QUANTIFIERS_SYGUS_UNIF_PI_ENUM_SB,
                None,
            );
        }
        // register the enumerator
        self.d_ce_info
            .borrow_mut()
            .get_mut(si)
            .expect("information for the strategy point")
            .d_enums[index as usize]
            .push(e.clone());
        let mut erole = EnumeratorRole::ROLE_ENUM_CONSTRAINED;
        // if we are using a single independent enumerator for conditions, then we
        // allocate an active guard, and are eligible to use variable-agnostic
        // enumeration.
        if self.d_useCondPool && index == 1 {
            erole = EnumeratorRole::ROLE_ENUM_POOL;
        }
        self.d_tds
            .registerEnumerator(e, &d_pt, Some(&self.d_parent), erole);
    }

    /// register evaluation point at size
    ///
    /// This sends a lemma of the form:
    ///   G_uq_n => ei = d1 V ... V ei = dn
    /// on the output channel of d_qe, where d1...dn are sygus enumerators of the
    /// same type as e and ei, and ei is an evaluation point of strategy point e.
    fn registerEvalPtAtSize(&self, e: &Node, ei: &Node, guq_lit: &Node, n: u32) {
        // must be equal to one of the first n enums
        let enums0: Vec<Node> = {
            let ce_info = self.d_ce_info.borrow();
            let itc = ce_info.get(e);
            Assert!(itc.is_some());
            itc.expect("information for the strategy point").d_enums[0].clone()
        };
        Assert!(enums0.len() >= n as usize);
        let mut disj: Vec<Node> = Vec::new();
        disj.push(guq_lit.negate());
        for en in &enums0[..n as usize] {
            disj.push(ei.eqNode(en));
        }
        let lem = self.base.base.nodeManager().mkNode(Kind::OR, &disj);
        self.d_qim.get().lemma(
            &TNode::from(&lem),
            InferenceId::QUANTIFIERS_SYGUS_UNIF_PI_DOMAIN,
            None,
        );
    }
}

impl DecisionStrategy for CegisUnifEnumDecisionStrategy {
    fn initialize(&self) {
        DecisionStrategyFmf_initialize(self)
    }

    fn getNextDecisionRequest(&self) -> Node {
        DecisionStrategyFmf_getNextDecisionRequest(self)
    }

    /// identify
    fn identify(&self) -> String {
        String::from("cegis_unif_num_enums")
    }
}

impl DecisionStrategyFmf for CegisUnifEnumDecisionStrategy {
    fn DecisionStrategyFmf_data(&self) -> &DecisionStrategyFmf_data {
        &self.base
    }

    /// Make the n^th literal of this strategy (G_uq_n).
    ///
    /// This call may add new lemmas of the form described above
    /// registerEvalPtAtValue on the output channel of d_qe.
    fn mkLiteral(&self, n: u32) -> Node {
        let nm = self.base.base.nodeManager();
        let newLit = NodeManager::mkDummySkolem("G_cost", &nm.booleanType(), None);
        let new_size = n + 1;

        // allocate an enumerator for each candidate
        let keys: Vec<Node> = self.d_ce_info.borrow().keys().cloned().collect();
        for c in &keys {
            let ct = c.getType(None);
            let eu = NodeManager::mkDummySkolem("eu", &ct, None);
            let mut ceu = Node::null();
            let (enums0_empty, ce_type) = {
                let ce_info = self.d_ce_info.borrow();
                let ci = &ce_info[c];
                (ci.d_enums[0].is_empty(), ci.d_ce_type.clone())
            };
            if !self.d_useCondPool && !enums0_empty {
                // make a new conditional enumerator as well, starting the
                // second type around
                ceu = NodeManager::mkDummySkolem("cu", &ce_type, None);
            }
            // register the new enumerators
            for index in 0..2 {
                let e = if index == 0 { &eu } else { &ceu };
                if e.isNull() {
                    continue;
                }
                self.setUpEnumerator(e, c, index);
            }
        }
        // register the evaluation points at the new value
        for c in &keys {
            let eval_points = self.d_ce_info.borrow()[c].d_eval_points.clone();
            for ei in &eval_points {
                self.registerEvalPtAtSize(c, ei, &newLit, new_size);
            }
        }
        // enforce fairness between number of enumerators and enumerator size
        if new_size > 1 {
            // construct the "virtual enumerator"
            if self.d_virtual_enum.borrow().isNull() {
                // we construct the default integer grammar with no variables, e.g.:
                //   A -> 1 | A + A
                let a = NodeManager::mkBoundVar("_virtual_enum_grammar", &nm.integerType());
                let mut g = SygusGrammar::new(&[], std::slice::from_ref(&a));
                g.addRules(
                    &a,
                    &[
                        nm.mkConstInt(&Rational::from(1)),
                        nm.mkNode(Kind::ADD, (&a, &a)),
                    ],
                );
                let ve = NodeManager::mkDummySkolem("_ve", &g.resolve(None), None);
                *self.d_virtual_enum.borrow_mut() = ve.clone();
                self.d_tds.registerEnumerator(
                    &ve,
                    &Node::null(),
                    Some(&self.d_parent),
                    EnumeratorRole::ROLE_ENUM_CONSTRAINED,
                );
            }
            // if new_size is a power of two, then isPow2 returns log2(new_size)+1
            // otherwise, this returns 0. In the case it returns 0, we don't care
            // since the floor( log2( i ) ) = floor( log2( i - 1 ) ) and we do not
            // increase our size bound.
            let pow_two = Integer::from(new_size).isPow2();
            if pow_two > 0 {
                let ve = self.d_virtual_enum.borrow().clone();
                let size_ve = nm.mkNode(Kind::DT_SIZE, &ve);
                let mut fair_lemma = nm.mkNode(
                    Kind::GEQ,
                    (&size_ve, &nm.mkConstInt(&Rational::from(pow_two - 1))),
                );
                fair_lemma = nm.mkNode(Kind::OR, (&newLit, &fair_lemma));
                // this lemma relates the number of conditions we enumerate and the
                // maximum size of a term that is part of our solution. It is of the
                // form:
                //   G_uq_i => size(ve) >= log_2( i-1 )
                // In other words, if we use i conditions, then we allow terms in our
                // solution whose size is at most log_2(i-1).
                self.d_qim.get().lemma(
                    &TNode::from(&fair_lemma),
                    InferenceId::QUANTIFIERS_SYGUS_UNIF_PI_FAIR_SIZE,
                    None,
                );
            }
        }

        newLit
    }
}

/// Synthesizes functions in a data-driven SyGuS approach
///
/// Data is derived from refinement lemmas generated through the regular CEGIS
/// approach. SyGuS is used to generate terms for classifying the data
/// (e.g. using decision tree learning) and thus generate a candidates for
/// functions-to-synthesize.
///
/// This approach is inspired by the divide and conquer synthesis through
/// unification approach by Alur et al. TACAS 2017, by ICE-based invariant
/// synthesis from Garg et al. CAV 2014 and POPL 2016, and Padhi et al. PLDI 2016
///
/// This module mantains a set of functions-to-synthesize and a set of term
/// enumerators. When new terms are enumerated it tries to learn new candidate
/// solutions, which are verified outside this module. If verification fails a
/// refinement lemma is generated, which this module sends to the utility that
/// learns candidates.
pub struct CegisUnif {
    base: Cegis_data,
    /// Sygus unif utility. This class implements the core algorithm (e.g. decision
    /// tree learning) that this module relies upon.
    d_sygus_unif: Rc<SygusUnifRl>,
    /// enumerator manager utility
    d_u_enum_manager: Rc<CegisUnifEnumDecisionStrategy>,
    /// the unification candidates
    d_unif_candidates: RefCell<Vec<Node>>,
    /// the non-unification candidates
    d_non_unif_candidates: RefCell<Vec<Node>>,
    /// list of strategy points per candidate
    d_cand_to_strat_pt: RefCell<BTreeMap<Node, Vec<Node>>>,
}

impl CegisUnif {
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        qim: &Weak<QuantifiersInferenceManager>,
        tds: &Rc<TermDbSygus>,
        p: &Weak<SynthConjecture>,
    ) -> Self {
        CegisUnif {
            base: Cegis_data::new(env, qs, qim, tds, p),
            d_sygus_unif: SygusUnifRl::new(env, p),
            d_u_enum_manager: CegisUnifEnumDecisionStrategy::new(env, qs, qim, tds, p),
            d_unif_candidates: RefCell::new(Vec::new()),
            d_non_unif_candidates: RefCell::new(Vec::new()),
            d_cand_to_strat_pt: RefCell::new(BTreeMap::new()),
        }
    }

    /// eikon: the members of `SygusModule`.
    fn sm(&self) -> &SygusModule_data {
        &self.base.base
    }

    /// communicate condition values to solution building utility
    ///
    /// for each unification candidate and for each strategy point associated with
    /// it, set in d_sygus_unif the condition values (unif_cvalues) for respective
    /// condition enumerators (unif_cenums)
    fn setConditions(
        &self,
        unif_cenums: &BTreeMap<Node, Vec<Node>>,
        unif_cvalues: &BTreeMap<Node, Vec<Node>>,
    ) {
        let cost_lit = self.d_u_enum_manager.getAssertedLiteral();
        let nm = self.sm().base.nodeManager();
        let d_tds = &self.sm().d_tds;
        // set the conditions
        let unif_candidates = self.d_unif_candidates.borrow().clone();
        for c in &unif_candidates {
            let strat_pts = self
                .d_cand_to_strat_pt
                .borrow_mut()
                .entry(c.clone())
                .or_default()
                .clone();
            for e in &strat_pts {
                Assert!(unif_cenums.contains_key(e));
                Assert!(unif_cvalues.contains_key(e));
                let itc = unif_cenums.get(e).expect("the condition enumerators");
                let itv = unif_cvalues.get(e).expect("the condition values");
                self.d_sygus_unif.setConditions(e, &cost_lit, itc, itv);
                // d_sygus_unif.setConditions(e, cost_lit, unif_cenums[e],
                // unif_cvalues[e]); if condition enumerator had value and it is being
                // passively generated, exclude this value
                if self.usingConditionPool() && !itc.is_empty() {
                    let eu = &itc[0];
                    Assert!(d_tds.isEnumerator(eu));
                    Assert!(!itv.is_empty());
                    if d_tds.isPassiveEnumerator(eu) {
                        let g = d_tds.getActiveGuardForEnumerator(eu);
                        let exp_exc = d_tds
                            .getExplain()
                            .getExplanationForEquality_node(eu, &itv[0], None)
                            .negate();
                        let lem = nm.mkNode(Kind::OR, (&g.negate(), &exp_exc));
                        self.sm().d_qim.get().addPendingLemma(
                            &lem,
                            InferenceId::QUANTIFIERS_SYGUS_UNIF_PI_COND_EXCLUDE,
                            None,
                            None,
                            None,
                        );
                    }
                }
            }
        }
    }

    /// set values of condition enumerators based on current enumerator assignment
    ///
    /// enums and enum_values are the enumerators registered in getTermList and
    /// their values retrieved by the parent SynthConjecture module, respectively.
    ///
    /// unif_cenums and unif_cvalues associate the conditional enumerators of each
    /// strategy point of each unification candidate with their respective model
    /// values
    ///
    /// This function also generates inter-enumerator symmetry breaking for return
    /// values, such that their model values are ordered by size
    ///
    /// returns true if no symmetry breaking lemmas were generated for the return
    /// value enumerators, false otherwise
    fn getEnumValues(
        &self,
        enums: &[Node],
        enum_values: &[Node],
        unif_cenums: &mut BTreeMap<Node, Vec<Node>>,
        unif_cvalues: &mut BTreeMap<Node, Vec<Node>>,
    ) -> bool {
        let nm = self.sm().base.nodeManager();
        let _cost_lit = self.d_u_enum_manager.getAssertedLiteral();
        // build model value map
        let mut mvMap: BTreeMap<Node, Node> = BTreeMap::new();
        for (i, ei) in enums.iter().enumerate() {
            mvMap.insert(ei.clone(), enum_values[i].clone());
        }
        let mut addedUnifEnumSymBreakLemma = false;
        // populate maps between unification enumerators and their model values
        let unif_candidates = self.d_unif_candidates.borrow().clone();
        for c in &unif_candidates {
            // for each decision tree strategy allocated for c (these are referenced
            // by strategy points in d_cand_to_strat_pt[c])
            let strat_pts = self
                .d_cand_to_strat_pt
                .borrow_mut()
                .entry(c.clone())
                .or_default()
                .clone();
            for e in &strat_pts {
                for index in 0..2u32 {
                    let mut es: Vec<Node> = Vec::new();
                    let mut vs: Vec<Node> = Vec::new();
                    // get the current unification enumerators
                    self.d_u_enum_manager
                        .getEnumeratorsForStrategyPt(e, &mut es, index);
                    // set enums for condition enumerators
                    if index == 1 {
                        if self.usingConditionPool() {
                            Assert!(es.len() == 1);
                            // whether valueus exhausted
                            if !mvMap.contains_key(&es[0]) {
                                es.clear();
                            }
                        }
                        unif_cenums.insert(e.clone(), es.clone());
                    }
                    // get the model value of each enumerator
                    for eu in &es {
                        Assert!(mvMap.contains_key(eu));
                        let m_eu = mvMap.entry(eu.clone()).or_default().clone();
                        vs.push(m_eu);
                    }
                    // set values for condition enumerators of e
                    if index == 1 {
                        unif_cvalues.insert(e.clone(), vs);
                    }
                    // inter-enumerator symmetry breaking for return values
                    else {
                        // given a pool of unification enumerators eu_1, ..., eu_n,
                        // CegisUnifEnumDecisionStrategy insists that size(eu_1) <= ... <=
                        // size(eu_n). We additionally insist that M(eu_i) < M(eu_{i+1}) when
                        // size(eu_i) = size(eu_{i+1}), where < is pointer comparison.
                        // We enforce this below by adding symmetry breaking lemmas of the
                        // form ~( eu_i = M(eu_i) ^ eu_{i+1} = M(eu_{i+1} ) )
                        // when applicable.
                        // we only do this for return value enumerators, since condition
                        // enumerators cannot be ordered (their order is based on the
                        // seperation resolution scheme during model construction).
                        for j in 1..vs.len() {
                            let prev_val = &vs[j - 1];
                            let curr_val = &vs[j];
                            // compare the node values
                            if curr_val < prev_val {
                                // must have the same size
                                let prev_size = getSygusTermSize(prev_val);
                                let curr_size = getSygusTermSize(curr_val);
                                Assert!(prev_size <= curr_size);
                                if curr_size == prev_size {
                                    let slem = nm
                                        .mkNode(
                                            Kind::AND,
                                            &[es[j - 1].eqNode(&vs[j - 1]), es[j].eqNode(&vs[j])],
                                        )
                                        .negate();
                                    self.sm().d_qim.get().lemma(
                                        &TNode::from(&slem),
                                        InferenceId::QUANTIFIERS_SYGUS_UNIF_PI_INTER_ENUM_SB,
                                        None,
                                    );
                                    addedUnifEnumSymBreakLemma = true;
                                    break;
                                }
                            }
                        }
                    }
                }
            }
        }
        !addedUnifEnumSymBreakLemma
    }

    /// Whether we are using condition pool enumeration (Section 4 of Barbosa et al
    /// FMCAD 2019). This is determined by option::sygusUnifPi().
    fn usingConditionPool(&self) -> bool {
        self.d_sygus_unif.usingConditionPool()
    }
}

impl SygusModule for CegisUnif {
    fn SygusModule_data(&self) -> &SygusModule_data {
        &self.base.base
    }

    fn initialize(&self, conj: &Node, n: &Node, candidates: &[Node]) -> bool {
        Cegis_initialize(self, conj, n, candidates)
    }

    /// Retrieves enumerators for constructing solutions
    ///
    /// Non-unification candidates have themselves as enumerators, while for
    /// unification candidates we add their conditonal enumerators to enums if
    /// their respective guards are set in the current model
    fn getTermList(&self, _candidates: &[Node], enums: &mut Vec<Node>) {
        // Non-unif candidate are themselves the enumerators
        enums.extend(self.d_non_unif_candidates.borrow().iter().cloned());
        let unif_candidates = self.d_unif_candidates.borrow().clone();
        for c in &unif_candidates {
            // Collect heads of candidates
            for hd in &self.d_sygus_unif.getEvalPointHeads(c) {
                enums.push(hd.clone());
            }
            // get unification enumerators
            let strat_pts = self
                .d_cand_to_strat_pt
                .borrow_mut()
                .entry(c.clone())
                .or_default()
                .clone();
            for e in &strat_pts {
                for index in 0..2u32 {
                    let mut uenums: Vec<Node> = Vec::new();
                    // get the current unification enumerators
                    self.d_u_enum_manager
                        .getEnumeratorsForStrategyPt(e, &mut uenums, index);
                    // get the model value of each enumerator
                    enums.extend(uenums);
                }
            }
        }
    }

    fn constructCandidates(
        &self,
        terms: &[Node],
        term_values: &[Node],
        candidates: &[Node],
        candidate_values: &mut Vec<Node>,
    ) -> bool {
        Cegis_constructCandidates(self, terms, term_values, candidates, candidate_values)
    }

    /// Communicates refinement lemma to unification utility and external modules
    ///
    /// For the lemma to be sent to the external modules it adds a guard from the
    /// parent conjecture which establishes that if the conjecture has a solution
    /// then it must satisfy this refinement lemma
    ///
    /// For the lemma to be sent to the unification utility it purifies the
    /// arguments of the function-to-synthensize such that all of its applications
    /// are over concrete values. E.g.:
    ///   f(f(f(0))) > 1
    /// becomes
    ///   f(0) != c1 v f(c1) != c2 v f(c2) > 1
    /// in which c1 and c2 are concrete integer values
    ///
    /// Note that the lemma is in the deep embedding, which means that the above
    /// example would actually correspond to
    ///   eval(d, 0) != c1 v eval(d, c1) != c2 v eval(d, c2) > 1
    /// in which d is the deep embedding of the function-to-synthesize f
    fn registerRefinementLemma(&self, _vars: &[Node], lem: &Node) {
        // Notify lemma to unification utility and get its purified form
        let mut eval_pts: BTreeMap<Node, Vec<Node>> = BTreeMap::new();
        let plem = self.d_sygus_unif.addRefLemma(lem, &mut eval_pts);
        self.base.addRefinementLemma(&plem);
        // Notify the enumeration manager if there are new evaluation points
        for (ep_first, ep_second) in &eval_pts {
            Assert!(self.d_cand_to_strat_pt.borrow().contains_key(ep_first));
            // Notify each strategy point of the respective candidate
            let strat_pts = self
                .d_cand_to_strat_pt
                .borrow_mut()
                .entry(ep_first.clone())
                .or_default()
                .clone();
            for n in &strat_pts {
                self.d_u_enum_manager.registerEvalPts(ep_second, n);
            }
        }
        // Make the refinement lemma and add it to lems. This lemma is guarded by the
        // parent's conjecture, hence this lemma states: if the parent conjecture has
        // a solution, it satisfies the specification for the given concrete point.
        let rlem = self.sm().base.nodeManager().mkNode(
            Kind::OR,
            (&self.sm().d_parent.get().getConjecture().negate(), &plem),
        );
        self.sm().d_qim.get().addPendingLemma(
            &rlem,
            InferenceId::QUANTIFIERS_SYGUS_UNIF_PI_REFINEMENT,
            None,
            None,
            None,
        );
    }

    fn usingRepairConst(&self) -> bool {
        Cegis_usingRepairConst(self)
    }
}

impl Cegis for CegisUnif {
    fn Cegis_data(&self) -> &Cegis_data {
        &self.base
    }

    /// do cegis-implementation-specific initialization for this class
    fn processInitialize(&self, _conj: &Node, _n: &Node, candidates: &[Node]) -> bool {
        // list of strategy points for unification candidates
        let mut unif_candidate_pts: Vec<Node> = Vec::new();
        // map from strategy points to their conditions
        let mut pt_to_cond: BTreeMap<Node, Node> = BTreeMap::new();
        // strategy lemmas for each strategy point
        let mut strategy_lemmas: BTreeMap<Node, Vec<Node>> = BTreeMap::new();
        // Initialize strategies for all functions-to-synthesize
        // The role of non-unification enumerators is to be either the single solution
        // or part of a solution involving multiple enumerators.
        let eroleNonUnif = if candidates.len() == 1 {
            EnumeratorRole::ROLE_ENUM_SINGLE_SOLUTION
        } else {
            EnumeratorRole::ROLE_ENUM_MULTI_SOLUTION
        };
        let d_tds = &self.sm().d_tds;
        for f in candidates {
            // Init UNIF util for this candidate
            let mut enums: Vec<Node> = self
                .d_cand_to_strat_pt
                .borrow_mut()
                .remove(f)
                .unwrap_or_default();
            self.d_sygus_unif
                .initializeCandidate(d_tds, f, &mut enums, &mut strategy_lemmas);
            self.d_cand_to_strat_pt
                .borrow_mut()
                .insert(f.clone(), enums.clone());
            if !self.d_sygus_unif.usingUnif(f) {
                d_tds.registerEnumerator(f, f, Some(&self.sm().d_parent), eroleNonUnif);
                self.d_non_unif_candidates.borrow_mut().push(f.clone());
            } else {
                self.d_unif_candidates.borrow_mut().push(f.clone());
                unif_candidate_pts.extend(enums.iter().cloned());
                // map strategy point to its condition in pt_to_cond
                for e in &enums {
                    let cond = self.d_sygus_unif.getConditionForEvaluationPoint(e);
                    Assert!(!cond.isNull());
                    pt_to_cond.insert(e.clone(), cond);
                }
            }
        }
        // initialize the enumeration manager
        self.d_u_enum_manager
            .initialize_pts(&unif_candidate_pts, &pt_to_cond, &strategy_lemmas);
        true
    }

    /// Tries to build new candidate solutions with new enumerated expressions
    ///
    /// This function relies on a data-driven unification-based approach for
    /// constructing solutions for the functions-to-synthesize. See SygusUnifRl for
    /// more details.
    ///
    /// Calls to this function are such that terms is the list of active
    /// enumerators (returned by getTermList), and term_values are their current
    /// model values. This function registers { terms -> terms_values } in
    /// the database of values that have been enumerated, which are in turn used
    /// for constructing candidate solutions when possible.
    ///
    /// This function also excludes models where (terms = terms_values) by adding
    /// blocking clauses to d_qim pending lemmas. For example, for grammar:
    ///   A -> A+A | x | 1 | 0
    /// and a call where terms = { d } and term_values = { +( x, 1 ) }, it adds:
    ///   ~G V ~is_+( d ) V ~is_x( d.1 ) V ~is_1( d.2 )
    /// to d_qim pending lemmas, where G is active guard of the enumerator d (see
    /// TermDatabaseSygus::getActiveGuardForEnumerator). This blocking clause
    /// indicates that d should not be given the model value +( x, 1 ) anymore,
    /// since { d -> +( x, 1 ) } has now been added to the database of this class.
    fn processConstructCandidates(
        &self,
        enums: &[Node],
        enum_values: &[Node],
        candidates: &[Node],
        candidate_values: &mut Vec<Node>,
        satisfiedRl: bool,
    ) -> bool {
        if self.d_unif_candidates.borrow().is_empty() {
            Assert!(self.d_non_unif_candidates.borrow().len() == candidates.len());
            return Cegis_processConstructCandidates(
                self,
                enums,
                enum_values,
                candidates,
                candidate_values,
                satisfiedRl,
            );
        }
        // the unification enumerators for conditions and their model values
        let mut unif_cenums: BTreeMap<Node, Vec<Node>> = BTreeMap::new();
        let mut unif_cvalues: BTreeMap<Node, Vec<Node>> = BTreeMap::new();
        // we only proceed to solution building if we are not introducing symmetry
        // breaking lemmas between return values and if we have not previously
        // introduced return values refinement lemmas
        if !self.getEnumValues(enums, enum_values, &mut unif_cenums, &mut unif_cvalues)
            || !satisfiedRl
        {
            // if condition values are being indepedently enumerated, they should be
            // communicated to the decision tree strategies indepedently of we
            // proceeding to attempt solution building
            if self.usingConditionPool() {
                self.setConditions(&unif_cenums, &unif_cvalues);
            }
            // if we didn't satisfy the specification, there is no way to repair
            return false;
        }
        self.setConditions(&unif_cenums, &unif_cvalues);
        // build solutions (for unif candidates a divide-and-conquer approach is used)
        let mut sols: Vec<Node> = Vec::new();
        let mut lemmas: Vec<Node> = Vec::new();
        if self.d_sygus_unif.constructSolution(&mut sols, &mut lemmas) {
            candidate_values.extend(sols);
            return true;
        }
        // TODO tie this to the lemma for getting a new condition value
        Assert!(self.usingConditionPool() || !lemmas.is_empty());
        for lem in &lemmas {
            self.sm().d_qim.get().lemma(
                &TNode::from(lem),
                InferenceId::QUANTIFIERS_SYGUS_UNIF_PI_SEPARATION,
                None,
            );
        }
        false
    }
}
