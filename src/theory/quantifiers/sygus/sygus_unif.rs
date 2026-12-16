//! Port of src/theory/quantifiers/sygus/sygus_unif.{h,cpp}.
//!
//! sygus_unif
//!
//! eikon: `SygusUnif` declares virtual methods, so it is a trait, with its
//! members in `SygusUnif_data`, which `SygusUnifIo` and `SygusUnifRl` hold as
//! `base` (docs/porting.md, "Inheritance and virtual methods"). Its versions of
//! `initializeCandidate` and `constructBestConditional`, which the derived
//! classes' overrides call, are the functions `SygusUnif_initializeCandidate`
//! and `SygusUnif_constructBestConditional` (docs/porting.md, "Conventions
//! decided by an agent"). Its methods take `&self`, with its members in
//! `RefCell`s and `Cell`s that are borrowed for no longer than a statement
//! that calls no other object. The sygus term database, which it does not
//! own, is kept by a `Weak` (docs/porting.md, "Mutual references"), set by
//! `initializeCandidate`. The debug printing (`indent` and `print_val`)
//! prints only on traces, and is not ported.
//!
//! Left out: `getExplanationForEnumeratorExclude`,
//! `useStrContainsEnumeratorExclude` and their cache
//! `d_use_str_contains_eexc`, which `SygusUnif` declares and never defines;
//! `SygusUnifIo` declares and defines its own, which hide them
//! (cvc5-changes.md, "Code that nothing reaches").
//!
//! `constructBestConditional` keeps an index of `conds` within its bounds
//! where cvc5 tests the wrong bound (cvc5-changes.md, "`SygusUnif::
//! constructBestConditional` checks its index one too high").

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::base::pointer::Pointer;
use crate::base::std_random::shuffle;
use crate::expr::node::Node;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::datatypes::sygus_datatype_utils::getSygusTermSize;
use crate::theory::quantifiers::sygus::sygus_unif_strat::{NodeRole, SygusUnifStrategy};
use crate::theory::quantifiers::sygus::term_database_sygus::TermDbSygus;
use crate::util::random::Random;

/// Sygus unification utility
///
/// This utility implements synthesis-by-unification style approaches for a
/// set of functions-to-synthesize. These approaches include a combination of:
/// (1) Decision tree learning, inspired by Alur et al TACAS 2017,
/// (2) Divide-and-conquer via string concatenation.
///
/// This class maintains, for each function-to-synthesize f:
/// (1) A "strategy tree" based on the syntactic restrictions for f that is
/// constructed during initialize (d_strategy),
///
/// Based on the above, solutions can be constructed via calls to
/// constructSolution.
pub trait SygusUnif {
    /// eikon: the members of `SygusUnif`, for the methods below.
    fn SygusUnif_data(&self) -> &SygusUnif_data;

    /// initialize candidate
    ///
    /// This initializes this class with functions-to-synthesize f. We also call
    /// this a "candidate variable". This function can be called more than once
    /// for different functions-to-synthesize in the same conjecture.
    ///
    /// This call constructs a set of enumerators for the relevant subfields of
    /// the grammar of f and adds them to enums. These enumerators are those that
    /// should be later given to calls to notifyEnumeration below.
    ///
    /// This also may result in lemmas being added to strategy_lemmas,
    /// which correspond to static symmetry breaking predicates (for example,
    /// those that exclude ITE from enumerators whose role is enum_io when the
    /// strategy is ITE_strat). The lemmas are associated with a strategy point of
    /// the respective function-to-synthesize.
    fn initializeCandidate(
        &self,
        tds: &Rc<TermDbSygus>,
        f: &Node,
        enums: &mut Vec<Node>,
        strategy_lemmas: &mut BTreeMap<Node, Vec<Node>>,
    ) {
        SygusUnif_initializeCandidate(self, tds, f, enums, strategy_lemmas)
    }
    /// Notify that the value v has been enumerated for enumerator e. This call
    /// will add lemmas L to lemmas such that L entails e^M != v for all future
    /// models M.
    fn notifyEnumeration(&self, e: &Node, v: &Node, lemmas: &mut Vec<Node>);
    /// construct solution
    ///
    /// This attempts to construct a solution for each function-to-synthesize
    /// based on the current set of enumerated values. Returns null if it cannot
    /// for some function (for example, if the set of enumerated values is
    /// insufficient, or if a non-deterministic strategy aborts).
    ///
    /// This call may add lemmas to lemmas that should be sent out on an output
    /// channel by the caller.
    fn constructSolution(&self, sols: &mut Vec<Node>, lemmas: &mut Vec<Node>) -> bool;

    //------------------------------ constructing solutions
    /// implementation-dependent initialize construct solution
    ///
    /// Called once before each attempt to construct solutions.
    fn initializeConstructSol(&self);
    /// implementation-dependent initialize construct solution
    ///
    /// Called once before each attempt to construct solution for a
    /// function-to-synthesize f.
    fn initializeConstructSolFor(&self, f: &Node);
    /// implementation-dependent function for construct solution.
    ///
    /// Construct a solution based on enumerator e for function-to-synthesize of
    /// this class with node role nrole in context x.
    ///
    /// ind is the term depth of the context (for debugging).
    fn constructSol(
        &self,
        f: &Node,
        e: &Node,
        nrole: NodeRole,
        ind: i32,
        lemmas: &mut Vec<Node>,
    ) -> Node;
    /// Heuristically choose the best solved term for enumerator e,
    /// currently return the first by default. A solved term is one that
    /// suffices to form part of the solution for the given context. For example,
    /// x is a solved term in the context "ite(x>0, _, 0)" for PBE problem
    /// with I/O pairs { 1 -> 1, 4 -> 4, -1 -> 0 }.
    fn constructBestSolvedTerm(&self, _e: &Node, solved: &[Node]) -> Node {
        Assert!(!solved.is_empty());
        if self.SygusUnif_data().d_enableMinimality.get() {
            return self.SygusUnif_data().getMinimalTerm(solved);
        }
        solved[0].clone()
    }
    /// Heuristically choose the best conditional term from conds for condition
    /// enumerator ce, random by default.
    fn constructBestConditional(&self, ce: &Node, conds: &[Node]) -> Node {
        SygusUnif_constructBestConditional(self, ce, conds)
    }
    /// Heuristically choose the best string to concatenate from strs to the
    /// solution in context x, currently random
    /// incr stores the vector of indices that are incremented by this solution in
    /// example outputs.
    /// total_inc[x] is the sum of incr[x] for each x in strs.
    fn constructBestStringToConcat(
        &self,
        strs: &[Node],
        total_inc: &BTreeMap<Node, usize>,
        _incr: &BTreeMap<Node, Vec<usize>>,
    ) -> Node {
        Assert!(!strs.is_empty());
        let mut strs_tmp: Vec<Node> = strs.to_vec();
        shuffle(&mut strs_tmp, &*Random::getRandom());
        // prefer one that has incremented by more than 0
        for ns in &strs_tmp {
            if let Some(&iti) = total_inc.get(ns)
                && iti > 0
            {
                return ns.clone();
            }
        }
        strs_tmp[0].clone()
    }
    //------------------------------ end constructing solutions
}

/// The members of `SygusUnif`.
pub struct SygusUnif_data {
    pub base: EnvObj,
    /// Pointer to the term database sygus
    pub d_tds: RefCell<Weak<TermDbSygus>>,
    /// the candidates for this class
    pub d_candidates: RefCell<Vec<Node>>,
    /// maps a function-to-synthesize to the above information
    pub d_strategy: RefCell<BTreeMap<Node, SygusUnifStrategy>>,
    /// map terms to their sygus size
    pub d_termToSize: RefCell<BTreeMap<Node, u32>>,
    /// Whether to ensure terms selected by the above methods lead to minimal
    /// solutions.
    pub d_enableMinimality: Cell<bool>,
}

impl SygusUnif_data {
    pub fn new(env: &Rc<Env>) -> Self {
        SygusUnif_data {
            base: EnvObj::new(env),
            d_tds: RefCell::new(Weak::new()),
            d_candidates: RefCell::new(Vec::new()),
            d_strategy: RefCell::new(BTreeMap::new()),
            d_termToSize: RefCell::new(BTreeMap::new()),
            d_enableMinimality: Cell::new(false),
        }
    }

    /// eikon: the term database sygus that `d_tds` points to.
    pub fn d_tds(&self) -> Rc<TermDbSygus> {
        self.d_tds.borrow().get()
    }

    /// returns the term whose sygus size is minimal among those in terms
    pub fn getMinimalTerm(&self, terms: &[Node]) -> Node {
        let mut minSize: u32 = 0;
        let mut minTerm = Node::null();
        for n in terms {
            let it = self.d_termToSize.borrow().get(n).copied();
            let ssize = match it {
                None => {
                    let ssize = getSygusTermSize(n);
                    self.d_termToSize.borrow_mut().insert(n.clone(), ssize);
                    ssize
                }
                Some(ssize) => ssize,
            };
            if minTerm.isNull() || ssize < minSize {
                minTerm = n.clone();
                minSize = ssize;
            }
        }
        minTerm
    }
}

/// `SygusUnif::initializeCandidate`
pub fn SygusUnif_initializeCandidate<T: SygusUnif + ?Sized>(
    this: &T,
    tds: &Rc<TermDbSygus>,
    f: &Node,
    enums: &mut Vec<Node>,
    _strategy_lemmas: &mut BTreeMap<Node, Vec<Node>>,
) {
    let d = this.SygusUnif_data();
    *d.d_tds.borrow_mut() = Rc::downgrade(tds);
    d.d_candidates.borrow_mut().push(f.clone());
    // initialize the strategy
    let env = d.base.env();
    let mut strategy = d.d_strategy.borrow_mut();
    strategy
        .entry(f.clone())
        .or_insert_with(|| SygusUnifStrategy::new(&env))
        .initialize(tds, f, enums);
}

/// `SygusUnif::constructBestConditional`
pub fn SygusUnif_constructBestConditional<T: SygusUnif + ?Sized>(
    _this: &T,
    _ce: &Node,
    conds: &[Node],
) -> Node {
    Assert!(!conds.is_empty());
    let r: f64 = Random::getRandom().pick::<f64>(0.0, 1.0);
    let mut cindex = (r * conds.len() as f64) as u32;
    // eikon: cvc5 tests `cindex > conds.size()`, which never holds, and
    // indexes past `conds` when the draw is 1.0 (cvc5-changes.md,
    // "`SygusUnif::constructBestConditional` checks its index one too
    // high").
    if cindex as usize >= conds.len() {
        cindex = (conds.len() - 1) as u32;
    }
    conds[cindex as usize].clone()
}
