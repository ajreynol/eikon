//! Port of src/theory/quantifiers/ematching/candidate_generator.{h,cpp}.
//!
//! Theory uf candidate generator.
//!
//! CandidateGenerator and CandidateGeneratorQE declare virtual methods, so
//! they are traits whose members are in `CandidateGenerator_data` and
//! `CandidateGeneratorQE_data` (docs/porting.md, "Inheritance and virtual
//! methods"); `CandidateGeneratorQE_data` is also the class itself. A
//! generator is owned by its match generator, and its methods that change it
//! take `&mut self`. The state and the term registry, which the quantifiers
//! theory owns, are `Weak`s. The iterator into an equivalence class holds
//! its engine (docs/porting.md, "Iterators kept as members").
//!
//! Simplified, as safe mode excludes or fixes what they test: the case of
//! higher-order logic in `setTermIterList` (safe mode refuses it), the case
//! of `--inst-max-level` in `CandidateGeneratorQEAll::getNextCandidate`
//! (expert, so -1), with the members `d_f` and `d_index` that only it reads,
//! and the case of `--cons-exp-triggers` in
//! `CandidateGeneratorConsExpand::reset` (expert, so false).

use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::base::pointer::Pointer;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::datatypes::datatypes_rewriter::DatatypesRewriter;
use crate::theory::datatypes::theory_datatypes_utils as utils;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::theory_state::TheoryState;
use crate::theory::uf::equality_engine::EqualityEngine;
use crate::theory::uf::equality_engine_iterator::{EqClassIterator, EqClassesIterator};

/// The members of CandidateGenerator.
pub struct CandidateGenerator_data {
    pub base: EnvObj,
    /// Reference to the quantifiers state
    pub d_qs: Weak<QuantifiersState>,
    /// Reference to the term registry
    pub d_treg: Weak<TermRegistry>,
}

impl CandidateGenerator_data {
    pub fn new(env: &Rc<Env>, qs: &Weak<QuantifiersState>, tr: &Weak<TermRegistry>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_qs: qs.clone(),
            d_treg: tr.clone(),
        }
    }
}

/// Candidate generator
///
/// This is the base class for generating a stream of candidate terms for
/// E-matching. Depending on the kind of trigger we are processing and its
/// overall context, we are interested in several different criteria for
/// terms. This includes:
/// - Generating a stream of all ground terms with a given operator,
/// - Generating a stream of all ground terms with a given operator in a
/// particular equivalence class,
/// - Generating a stream of all terms of a particular type,
/// - Generating all terms that are disequal from a fixed ground term,
/// and so on.
///
/// A typical use case of an instance cg of this class is the following. Given
/// an equivalence class representative eqc:
///
///  cg->reset( eqc );
///  do{
///    Node cand = cg->getNextCandidate();
///    ; ...if non-null, cand is a candidate...
///  }while( !cand.isNull() );
pub trait CandidateGenerator {
    fn CandidateGenerator_data(&self) -> &CandidateGenerator_data;

    /// reset instantiation round
    ///
    /// This is called at the beginning of each instantiation round.
    fn resetInstantiationRound(&mut self) {}
    /// reset for equivalence class eqc
    ///
    /// This indicates that this class should generate a stream of candidate terms
    /// based on its criteria that occur in the equivalence class of eqc, or
    /// any equivalence class if eqc is null.
    fn reset(&mut self, eqc: &Node);
    /// get the next candidate
    fn getNextCandidate(&mut self) -> Node;
    /// is n a legal candidate?
    fn isLegalCandidate(&self, n: &Node) -> bool {
        // Note that all terms with instantiation constants should be marked inactive,
        // so we do only a single check here.
        self.CandidateGenerator_data()
            .d_treg
            .get()
            .getTermDatabase()
            .isTermActive(n)
    }
    /// Identify this generator (for debugging, etc..)
    fn identify(&self) -> String;
}

/// candidate generation modes
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CandidateGeneratorQEMode {
    cand_term_db,
    cand_term_ident,
    cand_term_eqc,
    cand_term_none,
}
use CandidateGeneratorQEMode::*;

/// The members of CandidateGeneratorQE, and the class itself.
pub struct CandidateGeneratorQE_data {
    pub base: CandidateGenerator_data,
    /// the pattern
    pub d_pat: Node,
    /// operator you are looking for
    pub d_op: Node,
    /// the equality class iterator (for cand_term_eqc)
    pub d_eqc_iter: Option<EqClassIterator<'static, Rc<EqualityEngine>>>,
    /// the index of the current ground term in d_termIterList
    pub d_termIter: usize,
    /// the ground terms to consider (for cand_term_db)
    pub d_termIterList: Vec<Node>,
    /// the current equivalence class
    pub d_eqc: Node,
    /// the current mode of this candidate generator
    pub d_mode: CandidateGeneratorQEMode,
    /// the equivalence classes that we have excluded from candidate generation
    pub d_exclude_eqc: BTreeMap<Node, bool>,
}

impl CandidateGeneratorQE_data {
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        tr: &Weak<TermRegistry>,
        pat: &Node,
    ) -> Self {
        let base = CandidateGenerator_data::new(env, qs, tr);
        let d_op = base
            .d_treg
            .get()
            .getTermDatabase()
            .getMatchOperator(&TNode::from(pat));
        Assert!(!d_op.isNull());
        Self {
            base,
            d_pat: pat.clone(),
            d_op,
            d_eqc_iter: None,
            d_termIter: 0,
            d_termIterList: Vec::new(),
            d_eqc: Node::null(),
            d_mode: cand_term_none,
            d_exclude_eqc: BTreeMap::new(),
        }
    }
}

/// the default candidate generator class
///
/// This class may generate candidates for E-matching based on several modes:
/// (1) cand_term_db: iterate over all ground terms for the given operator,
/// (2) cand_term_ident: generate the given input term as a candidate,
/// (3) cand_term_eqc: iterate over all terms in an equivalence class, returning
/// those with the proper operator as candidates.
pub trait CandidateGeneratorQE: CandidateGenerator {
    fn CandidateGeneratorQE_data(&self) -> &CandidateGeneratorQE_data;
    fn CandidateGeneratorQE_data_mut(&mut self) -> &mut CandidateGeneratorQE_data;

    /// tell this class to exclude candidates from equivalence class r
    fn excludeEqc(&mut self, r: &Node) {
        self.CandidateGeneratorQE_data_mut()
            .d_exclude_eqc
            .insert(r.clone(), true);
    }
    /// is r an excluded equivalence class?
    fn isExcludedEqc(&self, r: &Node) -> bool {
        self.CandidateGeneratorQE_data()
            .d_exclude_eqc
            .contains_key(r)
    }

    /// reset this class for matching operator op in equivalence class eqc
    fn resetForOperator(&mut self, eqc: &Node, op: &Node) {
        let d = self.CandidateGeneratorQE_data_mut();
        d.d_termIter = 0;
        d.d_eqc = eqc.clone();
        d.d_op = op.clone();
        if eqc.isNull() {
            let mode = if self.setTermIterList() {
                cand_term_db
            } else {
                cand_term_none
            };
            self.CandidateGeneratorQE_data_mut().d_mode = mode;
        } else if self.isExcludedEqc(eqc) {
            self.CandidateGeneratorQE_data_mut().d_mode = cand_term_none;
        } else {
            let d = self.CandidateGeneratorQE_data_mut();
            let ee = d
                .base
                .d_qs
                .get()
                .getEqualityEngine()
                .expect("an equality engine");
            let eqcT = TNode::from(eqc);
            if ee.hasTerm(&eqcT) {
                let tat = d
                    .base
                    .d_treg
                    .get()
                    .getTermDatabase()
                    .getTermArgTrie_eqc(eqc, op);
                if tat.is_some() {
                    // create an equivalence class iterator in eq class eqc
                    let rep = ee.getRepresentative(&eqcT);
                    d.d_eqc_iter = Some(EqClassIterator::new_rc(&rep, &ee));
                    d.d_mode = cand_term_eqc;
                } else {
                    d.d_mode = cand_term_none;
                }
            } else {
                // the only match is this term itself
                d.d_mode = cand_term_ident;
            }
        }
    }

    /// the default implementation of getNextCandidate.
    fn getNextCandidateInternal(&mut self) -> Node {
        let mode = self.CandidateGeneratorQE_data().d_mode;
        if mode == cand_term_db {
            // get next candidate term in the uf term database
            let tlLimit = self.CandidateGeneratorQE_data().d_termIterList.len();
            while self.CandidateGeneratorQE_data().d_termIter < tlLimit {
                let d = self.CandidateGeneratorQE_data_mut();
                let n = d.d_termIterList[d.d_termIter].clone();
                d.d_termIter += 1;
                let tdb = d.base.d_treg.get().getTermDatabase();
                if !self.isLegalCandidate(&n) || !tdb.hasTermCurrent(&n, None) {
                    continue;
                }
                let d = self.CandidateGeneratorQE_data();
                if d.d_exclude_eqc.is_empty() {
                    return n;
                }
                let r = Node::from(&d.base.d_qs.get().getRepresentative(&TNode::from(&n)));
                if !d.d_exclude_eqc.contains_key(&r) {
                    return n;
                }
            }
        } else if mode == cand_term_eqc {
            loop {
                let next = self
                    .CandidateGeneratorQE_data_mut()
                    .d_eqc_iter
                    .as_mut()
                    .and_then(Iterator::next);
                let Some(n) = next else {
                    break;
                };
                if self.isLegalOpCandidate(&n) {
                    return n;
                }
            }
        } else if mode == cand_term_ident {
            let d = self.CandidateGeneratorQE_data_mut();
            if !d.d_eqc.isNull() {
                let n = std::mem::replace(&mut d.d_eqc, Node::null());
                if self.isLegalOpCandidate(&n) {
                    return n;
                }
            }
        }
        Node::null()
    }

    /// Set d_termIterList to the ground terms to consider for d_op. In the
    /// higher-order case, these are the leaves of the term index of d_op, which
    /// includes the ground terms of all operators equal to d_op. Otherwise, these
    /// are the ground terms whose operator is d_op. Returns true if
    /// d_termIterList is non-empty.
    fn setTermIterList(&mut self) -> bool {
        let d = self.CandidateGeneratorQE_data_mut();
        d.d_termIterList.clear();
        let tdb = d.base.d_treg.get().getTermDatabase();
        // eikon: the higher-order case is left out (see the header).
        if let Some(dbl) = tdb.getGroundTermList(&TNode::from(&d.d_op)) {
            let n = dbl.d_list.size();
            d.d_termIterList
                .extend((0..n).map(|i| dbl.d_list.index(i).clone()));
        }
        !d.d_termIterList.is_empty()
    }

    /// is n a legal candidate of the required operator?
    fn isLegalOpCandidate(&self, n: &Node) -> bool {
        let d = self.CandidateGeneratorQE_data();
        let opm = d
            .base
            .d_treg
            .get()
            .getTermDatabase()
            .getMatchOperator(&TNode::from(n));
        if opm == d.d_op {
            return self.isLegalCandidate(n);
        }
        false
    }
}

impl CandidateGenerator for CandidateGeneratorQE_data {
    fn CandidateGenerator_data(&self) -> &CandidateGenerator_data {
        &self.base
    }

    /// reset
    fn reset(&mut self, eqc: &Node) {
        let op = self.d_op.clone();
        self.resetForOperator(eqc, &op);
    }

    /// get next candidate
    fn getNextCandidate(&mut self) -> Node {
        self.getNextCandidateInternal()
    }

    /// Identify this generator (for debugging, etc..)
    fn identify(&self) -> String {
        "CandidateGeneratorQE".to_string()
    }
}

impl CandidateGeneratorQE for CandidateGeneratorQE_data {
    fn CandidateGeneratorQE_data(&self) -> &CandidateGeneratorQE_data {
        self
    }
    fn CandidateGeneratorQE_data_mut(&mut self) -> &mut CandidateGeneratorQE_data {
        self
    }
}

/// Generate terms based on a disequality, that is, we match (= t[x] s[x])
/// with equalities (= g1 g2) in the equivalence class of false.
pub struct CandidateGeneratorQELitDeq {
    base: CandidateGenerator_data,
    /// the equality class iterator for false
    d_eqc_false: Option<EqClassIterator<'static, Rc<EqualityEngine>>>,
    /// equality you are trying to match against ground equalities that are
    /// assigned to false
    d_match_pattern: Node,
    /// type of the terms we are generating
    d_match_pattern_type: TypeNode,
}

impl CandidateGeneratorQELitDeq {
    /// mpat is an equality that we are matching to equalities in the equivalence
    /// class of false
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        tr: &Weak<TermRegistry>,
        mpat: &Node,
    ) -> Self {
        Assert!(mpat.getKind() == Kind::EQUAL);
        Self {
            base: CandidateGenerator_data::new(env, qs, tr),
            d_eqc_false: None,
            d_match_pattern: mpat.clone(),
            d_match_pattern_type: mpat[0].getType(None),
        }
    }
}

impl CandidateGenerator for CandidateGeneratorQELitDeq {
    fn CandidateGenerator_data(&self) -> &CandidateGenerator_data {
        &self.base
    }

    /// reset
    fn reset(&mut self, _eqc: &Node) {
        let ee = self
            .base
            .d_qs
            .get()
            .getEqualityEngine()
            .expect("an equality engine");
        let falset = self.base.base.nodeManager().mkConst(&false);
        self.d_eqc_false = Some(EqClassIterator::new_rc(&TNode::from(&falset), &ee));
    }

    /// get next candidate
    fn getNextCandidate(&mut self) -> Node {
        // get next candidate term in equivalence class
        while let Some(n) = self.d_eqc_false.as_mut().and_then(Iterator::next) {
            if n.getKind() == self.d_match_pattern.getKind()
                && n[0].getType(None) == self.d_match_pattern_type
                && self.isLegalCandidate(&n)
            {
                // found an iff or equality, try to match it
                // DO_THIS: cache to avoid redundancies?
                // DO_THIS: do we need to try the symmetric equality for n?  or will it
                // also exist in the eq class of false?
                return n;
            }
        }
        Node::null()
    }

    /// Identify this generator (for debugging, etc..)
    fn identify(&self) -> String {
        "CandidateGeneratorQELitDeq".to_string()
    }
}

/// Generate all terms of the proper sort that occur in the current context.
pub struct CandidateGeneratorQEAll {
    base: CandidateGenerator_data,
    // the equality classes iterator
    d_eq: Option<EqClassesIterator<'static, Rc<EqualityEngine>>>,
    // equality you are trying to match equalities for
    #[allow(dead_code)]
    d_match_pattern: Node,
    d_match_pattern_type: TypeNode,
    // first time
    d_firstTime: bool,
}

impl CandidateGeneratorQEAll {
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        tr: &Weak<TermRegistry>,
        mpat: &Node,
    ) -> Self {
        Assert!(mpat.getKind() == Kind::INST_CONSTANT);
        Self {
            base: CandidateGenerator_data::new(env, qs, tr),
            d_eq: None,
            d_match_pattern: mpat.clone(),
            d_match_pattern_type: mpat.getType(None),
            d_firstTime: false,
        }
    }
}

impl CandidateGenerator for CandidateGeneratorQEAll {
    fn CandidateGenerator_data(&self) -> &CandidateGenerator_data {
        &self.base
    }

    /// reset
    fn reset(&mut self, _eqc: &Node) {
        let ee = self
            .base
            .d_qs
            .get()
            .getEqualityEngine()
            .expect("an equality engine");
        self.d_eq = Some(EqClassesIterator::new_rc(&ee));
        self.d_firstTime = true;
    }

    /// get next candidate
    fn getNextCandidate(&mut self) -> Node {
        let tdb = self.base.d_treg.get().getTermDatabase();
        while let Some(n) = self.d_eq.as_mut().and_then(Iterator::next) {
            if n.getType(None) == self.d_match_pattern_type {
                let nh = tdb.getEligibleTermInEqc(&TNode::from(&n));
                // eikon: the case of --inst-max-level is left out (see the
                // header).
                if !nh.isNull() {
                    self.d_firstTime = false;
                    // an equivalence class with the same type as the pattern, return it
                    return nh;
                }
            }
        }
        if self.d_firstTime {
            // must return something
            self.d_firstTime = false;
            return self
                .base
                .d_treg
                .get()
                .getTermForType(&self.d_match_pattern_type);
        }
        Node::null()
    }

    /// Identify this generator (for debugging, etc..)
    fn identify(&self) -> String {
        "CandidateGeneratorQEAll".to_string()
    }
}

/// candidate generation constructor expand
///
/// This modifies the candidates t1, ..., tn generated by CandidateGeneratorQE
/// so that they are "expansions" of a fixed datatype constructor C. Assuming
/// C has arity m, we instead return the stream:
///   C(sel_1( t1 ), ..., sel_m( t1 )) ... C(sel_1( tn ), ..., C( sel_m( tn ))
/// where sel_1 ... sel_m are the selectors of C.
pub struct CandidateGeneratorConsExpand {
    base: CandidateGeneratorQE_data,
    /// the (datatype) type of the input match pattern
    d_mpat_type: TypeNode,
}

impl CandidateGeneratorConsExpand {
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        tr: &Weak<TermRegistry>,
        mpat: &Node,
    ) -> Self {
        let base = CandidateGeneratorQE_data::new(env, qs, tr, mpat);
        Assert!(mpat.getKind() == Kind::APPLY_CONSTRUCTOR);
        Self {
            base,
            d_mpat_type: mpat.getType(None),
        }
    }
}

impl CandidateGenerator for CandidateGeneratorConsExpand {
    fn CandidateGenerator_data(&self) -> &CandidateGenerator_data {
        &self.base.base
    }

    /// reset
    fn reset(&mut self, eqc: &Node) {
        self.base.d_termIter = 0;
        if eqc.isNull() {
            // generates too many instantiations at top-level when eqc is null, thus
            // set mode to none unless option is set.
            //
            // eikon: --cons-exp-triggers is false (see the header).
            self.base.d_mode = cand_term_none;
        } else {
            self.base.d_eqc = eqc.clone();
            self.base.d_mode = cand_term_ident;
            Assert!(self.base.d_eqc.getType(None) == self.d_mpat_type);
        }
    }

    /// get next candidate
    fn getNextCandidate(&mut self) -> Node {
        // get the next term from the base class
        let curr = self.getNextCandidateInternal();
        if curr.isNull() || (curr.hasOperator() && curr.getOperator() == self.base.d_op) {
            return curr;
        }
        // expand it
        let dt = self.d_mpat_type.getDType();
        Assert!(dt.getNumConstructors() == 1);
        let sharedSel = self
            .base
            .base
            .base
            .options()
            .borrow()
            .datatypes()
            .dtSharedSelectors;
        utils::getInstCons(&curr, &dt, 0, sharedSel)
    }

    /// Identify this generator (for debugging, etc..)
    fn identify(&self) -> String {
        "CandidateGeneratorConsExpand".to_string()
    }
}

impl CandidateGeneratorQE for CandidateGeneratorConsExpand {
    fn CandidateGeneratorQE_data(&self) -> &CandidateGeneratorQE_data {
        &self.base
    }
    fn CandidateGeneratorQE_data_mut(&mut self) -> &mut CandidateGeneratorQE_data {
        &mut self.base
    }

    /// we don't care about the operator of n
    fn isLegalOpCandidate(&self, n: &Node) -> bool {
        self.isLegalCandidate(n)
    }
}

/// Candidate generator for selector applications, which considers both
/// internal terms corresponding to correctly and incorrectly applied selectors.
pub struct CandidateGeneratorSelector {
    base: CandidateGeneratorQE_data,
    /// the selector operator
    d_selOp: Node,
}

impl CandidateGeneratorSelector {
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        tr: &Weak<TermRegistry>,
        mpat: &Node,
    ) -> Self {
        let base = CandidateGeneratorQE_data::new(env, qs, tr, mpat);
        Assert!(mpat.getKind() == Kind::APPLY_SELECTOR);
        // Get the expanded form of the selector, meaning that we will match on
        // the shared selector if shared selectors are enabled.
        let sharedSel = base
            .base
            .base
            .options()
            .borrow()
            .datatypes()
            .dtSharedSelectors;
        let mpatExp = DatatypesRewriter::expandApplySelector(mpat, sharedSel);
        Assert!(mpatExp.getKind() == Kind::APPLY_SELECTOR);
        let d_selOp = base
            .base
            .d_treg
            .get()
            .getTermDatabase()
            .getMatchOperator(&TNode::from(&mpatExp));
        Self { base, d_selOp }
    }
}

impl CandidateGenerator for CandidateGeneratorSelector {
    fn CandidateGenerator_data(&self) -> &CandidateGenerator_data {
        &self.base.base
    }

    /// reset
    fn reset(&mut self, eqc: &Node) {
        // start with d_selOp, if it exists
        let selOp = self.d_selOp.clone();
        self.resetForOperator(eqc, &selOp);
    }

    /// Get next candidate, returns matching candidates that are ground terms
    /// of the selector operator, followed by those that are applications of the
    /// UF corresponding to an invocation of applying this selector to an
    /// application of the wrong constructor.
    fn getNextCandidate(&mut self) -> Node {
        let nextc = self.getNextCandidateInternal();
        if !nextc.isNull() {
            return nextc;
        }
        // no more candidates
        Node::null()
    }

    /// Identify this generator (for debugging, etc..)
    fn identify(&self) -> String {
        "CandidateGeneratorSelector".to_string()
    }
}

impl CandidateGeneratorQE for CandidateGeneratorSelector {
    fn CandidateGeneratorQE_data(&self) -> &CandidateGeneratorQE_data {
        &self.base
    }
    fn CandidateGeneratorQE_data_mut(&mut self) -> &mut CandidateGeneratorQE_data {
        &mut self.base
    }
}
