//! Port of src/theory/quantifiers/ieval/state.{h,cpp}.
//!
//! State for instantiation evaluator.
//!
//! The infos of quantified formulas and pattern terms are in `Rc`s in their
//! maps, so that one can be used while the maps change. The term evaluator
//! is an `Rc` that is lent out for each call. The context, which the parent
//! inst evaluator owns, is given to the methods that make context-dependent
//! objects. The quantifiers state and term database are `Weak`s.
//!
//! Left out: the free variable infos and the `assignedQuants` and
//! `trackAssignedQuant` parameters of assignVar, which no evaluator uses
//! (inst_evaluator.rs); and toString, toStringSearch and
//! toStringDebugSearch, which only tracing calls.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::context::cdhashset::CDHashSet;
use crate::context::cdo::CDO;
use crate::context::context::Context;
use crate::expr::internal_skolem_id::InternalSkolemId;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm::{hasBoundVar, hasFreeVar};
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::quantifiers::ieval::pattern_term_info::PatTermInfo;
use crate::theory::quantifiers::ieval::quant_info::QuantInfo;
use crate::theory::quantifiers::ieval::term_evaluator::{
    TermEvaluator, TermEvaluatorEntailed, TermEvaluatorMode,
};
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::term_database::TermDb;

pub struct State {
    base: EnvObj,
    /// Reference to quantifiers state
    d_qstate: Weak<QuantifiersState>,
    /// Reference to term database
    d_tdb: Weak<TermDb>,
    /// The term evaluator mode
    d_tevMode: RefCell<TermEvaluatorMode>,
    /// The term evaluator callback we are using
    d_tec: RefCell<Option<Rc<dyn TermEvaluator>>>,
    /// Map quantified formulas to their info
    d_quantInfo: RefCell<BTreeMap<Node, Rc<QuantInfo>>>,
    /// Pattern term info
    d_pInfo: RefCell<BTreeMap<Node, Rc<PatTermInfo>>>,
    /// The none node
    d_none: Node,
    /// The some node
    d_some: Node,
    /// The terms we have set up notifications for
    d_registeredTerms: CDHashSet<Node>,
    /// The terms we have set up notifications for that have no notifying
    /// children. These terms must be evaluated at the very beginning.
    d_registeredBaseTerms: CDHashSet<Node>,
    /// Has the state been initialized?
    d_initialized: CDO<bool>,
    /// total number of alive quantified formulas
    d_numActiveQuant: CDO<usize>,
}

impl State {
    pub fn new(
        env: &Rc<Env>,
        c: &Context,
        qs: &Weak<QuantifiersState>,
        tdb: &Weak<TermDb>,
    ) -> Self {
        let base = EnvObj::new(env);
        let nm = base.nodeManager();
        let sm = nm.getSkolemManager();
        let btype = nm.booleanType();
        let d_none = sm.mkInternalSkolemFunction(InternalSkolemId::IEVAL_NONE, &btype, None);
        let d_some = sm.mkInternalSkolemFunction(InternalSkolemId::IEVAL_SOME, &btype, None);
        Self {
            base,
            d_qstate: qs.clone(),
            d_tdb: tdb.clone(),
            d_tevMode: RefCell::new(TermEvaluatorMode::NONE),
            d_tec: RefCell::new(None),
            d_quantInfo: RefCell::new(BTreeMap::new()),
            d_pInfo: RefCell::new(BTreeMap::new()),
            d_none,
            d_some,
            d_registeredTerms: CDHashSet::new(c),
            d_registeredBaseTerms: CDHashSet::new(c),
            d_initialized: CDO::new(c, Some(&false)),
            d_numActiveQuant: CDO::new(c, Some(&0)),
        }
    }

    fn tec(&self) -> Rc<dyn TermEvaluator> {
        self.d_tec
            .borrow()
            .clone()
            .expect("the evaluator mode sets a term evaluator")
    }

    /// has initialized
    pub fn hasInitialized(&self) -> bool {
        *self.d_initialized.get()
    }

    /// initialize, return false if we are finished
    pub fn initialize(&self) -> bool {
        Assert!(!*self.d_initialized.get());
        // should have set a valid evaluator mode
        let tec = self.tec();
        self.d_initialized.set(&true);
        let baseTerms: Vec<Node> = self.d_registeredBaseTerms.begin().keys().cloned().collect();
        for b in &baseTerms {
            let bev = tec.evaluateBase(self, b);
            Assert!(!bev.isNull());
            self.notifyPatternEqGround(b, &bev);
            if self.isFinished() {
                return false;
            }
        }
        true
    }

    /// Set evaluator mode
    pub fn setEvaluatorMode(&self, tev: TermEvaluatorMode) {
        *self.d_tevMode.borrow_mut() = tev;
        // initialize the term evaluator, which is freshly allocated
        if tev == TermEvaluatorMode::CONFLICT
            || tev == TermEvaluatorMode::PROP
            || tev == TermEvaluatorMode::NO_ENTAIL
        {
            // finding conflict, propagating, or non-entailed instances all
            // involve the entailment term evaluator
            *self.d_tec.borrow_mut() = Some(Rc::new(TermEvaluatorEntailed::new(
                &self.base.env(),
                tev,
                &self.d_qstate,
                &self.d_tdb,
            )));
        }
    }

    /// Watch quantified formula with the given variables and body. This
    /// impacts whether the state is finished (isFinished), in particular,
    /// that method returns false if at least one watched quantified formula
    /// is active.
    pub fn watch(&self, c: &Context, q: &Node, vars: &[Node], body: &Node) {
        // Note this method does not rely on d_tec, since evaluation may be
        // context dependent.
        if self.d_quantInfo.borrow().contains_key(q) {
            // already initialized
            return;
        }
        let mut qi = QuantInfo::new(c);
        // initialize the quantifier info, which stores basic constraint
        // information
        qi.initialize(q, body);
        let qi = Rc::new(qi);
        self.d_quantInfo.borrow_mut().insert(q.clone(), qi.clone());
        // initialize pattern terms
        let mut visit: Vec<TNode> = Vec::new();
        // we traverse its constraint terms to set up the parent notification
        // lists
        for cterm in qi.getConstraints().keys() {
            // we will notify the quantified formula when the pattern becomes
            // set
            let pi = self.getOrMkPatTermInfo(c, cterm);
            // when the constraint term is assigned, we notify q
            pi.d_parentNotify.push_back(q);
            // we visit the constraint term below
            visit.push(cterm.clone());
        }
        while let Some(cur) = visit.pop() {
            let curn = Node::from(&cur);
            if self.d_registeredTerms.contains(&curn) {
                continue;
            }
            self.d_registeredTerms.insert(&curn);
            if cur.getKind() == Kind::BOUND_VARIABLE {
                // should be one of the free variables of the quantified
                // formula
                Assert!(vars.contains(&curn));
                continue;
            }
            let mut nchild: usize = 0;
            if QuantInfo::isTraverseTerm(&cur) {
                // get the unique children
                // we don't traverse into operators here
                let children: BTreeSet<TNode> = (&cur).into_iter().cloned().collect();
                for cc in children {
                    // skip constants
                    if cc.isConst() {
                        continue;
                    }
                    nchild += 1;
                    // require notifications to parent
                    let pic = self.getOrMkPatTermInfo(c, &cc);
                    pic.d_parentNotify.push_back(&curn);
                    visit.push(cc);
                }
            }
            if nchild > 0 {
                // set the number of watched children
                let pi = self.getPatTermInfo(&cur);
                pi.d_numUnassigned.set(&nchild);
            } else {
                Assert!(self.d_pInfo.borrow().contains_key(&curn));
                // no notifying children, this term will be initialized
                // immediately
                self.d_registeredBaseTerms.insert(&curn);
            }
        }
        // increment the count of quantified formulas
        let n = *self.d_numActiveQuant.get();
        self.d_numActiveQuant.set(&(n + 1));
    }

    /// Assign variable, return false if we are finished
    pub fn assignVar(&self, v: &TNode, r: &TNode) -> bool {
        // notify that the variable is equal to the ground term
        Assert!(*self.d_initialized.get());
        // note that we allow setting patterns to terms that evaluate to
        // "none", e.g. for conflict-based instantiation where a variable is
        // entailed equal to a term in the body of the quantified formula that
        // is not registered to the term database.
        Assert!(self.isNone(&self.getValue(r)) || self.getValue(r) == *r);
        self.notifyPatternEqGround(v, r);
        // might the inactive now
        !self.isFinished()
    }

    /// Get failure explanation for q, add all terms that were the reason for
    /// q failing to processed.
    pub fn getFailureExp(&self, q: &Node, processed: &mut HashSet<Node>) {
        let qi = self.getQuantInfo(q);
        let failConstraint = qi.getFailureConstraint();
        Assert!(!failConstraint.isNull());
        let mut visit: Vec<Node> = vec![failConstraint];
        while let Some(cur) = visit.pop() {
            if processed.insert(cur.clone()) {
                // as an optimization, only visit children of terms that have
                // bound variables
                if !hasBoundVar(&cur) || !QuantInfo::isTraverseTerm(&cur) {
                    continue;
                }
                Assert!(self.d_pInfo.borrow().contains_key(&cur));
                let pi = self.getPatTermInfo(&cur);
                let pcexp = pi.d_evalExpChild.get().clone();
                if !pcexp.isNull() {
                    // partial evaluation was forced by single child
                    visit.push(pcexp);
                } else {
                    // used all children to evaluate, add all to visit list
                    visit.extend((&*cur).into_iter().map(Node::from));
                }
            }
        }
    }

    /// Is finished
    pub fn isFinished(&self) -> bool {
        *self.d_numActiveQuant.get() == 0
    }

    /// Evaluate ground term n
    pub fn evaluate(&self, n: &TNode) -> Node {
        if n.isConst() {
            return Node::from(n);
        }
        // all pattern terms should have been assigned pattern term info
        Assert!(!hasFreeVar(n));
        self.tec().evaluateBase(self, n)
    }

    /// Get value for pattern or ground term p.
    pub fn getValue(&self, p: &TNode) -> Node {
        if p.isConst() {
            return Node::from(p);
        }
        let pi = self.d_pInfo.borrow().get(&Node::from(p)).cloned();
        if let Some(pi) = pi {
            return pi.d_eq.get().clone();
        }
        // all pattern terms should have been assigned pattern term info
        Assert!(!hasFreeVar(p));
        self.tec().evaluateBase(self, p)
    }

    /// Get none node
    pub fn getNone(&self) -> TNode {
        TNode::from(&self.d_none)
    }

    /// Is none
    pub fn isNone(&self, n: &TNode) -> bool {
        *n == *self.d_none
    }

    /// Get some node
    pub fn getSome(&self) -> TNode {
        TNode::from(&self.d_some)
    }

    /// Is some
    pub fn isSome(&self, n: &TNode) -> bool {
        *n == *self.d_some
    }

    /// Invoke the rewriter for term n
    pub fn doRewrite(&self, n: &Node) -> Node {
        self.base.rewrite(n)
    }

    /// Is quantifier active?
    pub fn isQuantActive(&self, q: &TNode) -> bool {
        let qi = self.d_quantInfo.borrow().get(&Node::from(q)).cloned();
        Assert!(qi.is_some());
        qi.is_some_and(|qi| qi.isActive())
    }

    /// Set quantified formula inactive
    pub fn setQuantInactive(&self, qi: &QuantInfo) {
        if qi.isActive() {
            qi.setActive(false);
            let n = *self.d_numActiveQuant.get();
            Assert!(n > 0);
            self.d_numActiveQuant.set(&(n - 1));
        }
    }

    //---------------quantifiers info
    /// Get quantifiers info
    fn getQuantInfo(&self, q: &TNode) -> Rc<QuantInfo> {
        self.d_quantInfo
            .borrow()
            .get(&Node::from(q))
            .cloned()
            .expect("a watched quantified formula")
    }

    //---------------pattern term info
    /// Get pattern term info
    fn getOrMkPatTermInfo(&self, c: &Context, p: &TNode) -> Rc<PatTermInfo> {
        let pn = Node::from(p);
        if let Some(pi) = self.d_pInfo.borrow().get(&pn) {
            return pi.clone();
        }
        let mut pi = PatTermInfo::new(c);
        // initialize the pattern
        pi.initialize(p);
        let pi = Rc::new(pi);
        self.d_pInfo.borrow_mut().insert(pn, pi.clone());
        pi
    }

    fn getPatTermInfo(&self, p: &TNode) -> Rc<PatTermInfo> {
        self.d_pInfo
            .borrow()
            .get(&Node::from(p))
            .cloned()
            .expect("a registered pattern term")
    }

    //---------------queries
    /// Called when it is determined what pattern p is equal to.
    /// If g is none, then we have determined that p will *never*
    /// evaluate to a ground equivalence class in this context.
    /// If g is some, then we know that p evaluates to some ground equivalence
    /// class. This is the case when p meets the criteria of the term evaluator
    /// for evaluation but it is not entailed to be equal to value currently.
    /// Otherwise, g is the (ground) equivalence class that pattern p
    /// is equal to.
    fn notifyPatternEqGround(&self, p: &TNode, g: &TNode) {
        Assert!(!g.isNull());
        Assert!(!hasFreeVar(g));
        let tec = self.tec();
        // note that we allow setting patterns to terms that evaluate to
        // "none", e.g. for conflict-based instantiation where a variable is
        // entailed equal to a term in the body of the quantified formula that
        // is not registered to the term database.
        Assert!(self.isNone(&tec.evaluateBase(self, g)) || tec.evaluateBase(self, g) == *g);
        let Some(it) = self.d_pInfo.borrow().get(&Node::from(p)).cloned() else {
            // in rare cases, we may be considering a quantified formula not
            // containing one of its bound variables, e.g. if the variable is
            // in an annotation (pattern) only, or if only in nested
            // quantification.
            return;
        };
        if !it.isActive() {
            // already assigned
            return;
        }
        it.d_eq.set(&Node::from(g));
        // run notifications until fixed point
        let mut tnIndex = 0;
        let mut toNotify: Vec<Rc<PatTermInfo>> = vec![it];
        while tnIndex < toNotify.len() {
            let it = toNotify[tnIndex].clone();
            tnIndex += 1;
            let p = it.d_pattern.clone();
            let g = it.d_eq.get().clone();
            Assert!(!g.isNull());
            let notifyList: Vec<Node> = it.d_parentNotify.begin().map(|n| n.clone()).collect();
            for pp in &notifyList {
                if pp.getKind() == Kind::FORALL {
                    // if we have a quantified formula as a parent, notify is a
                    // special method, which will test the constraints
                    self.notifyQuant(pp, &p, &g);
                    // could be finished now
                    if self.isFinished() {
                        break;
                    }
                    continue;
                }
                // otherwise, notify the parent pattern
                let itp = self.getPatTermInfo(pp);
                // returns true if we have evaluated
                if itp.notifyChild(self, &p, &g, &tec) {
                    toNotify.push(itp);
                }
            }
        }
    }

    /// Notify quantified formula.
    /// Called when a constraint term p of quantified formula q has been
    /// assigned the value val.
    fn notifyQuant(&self, q: &TNode, p: &TNode, val: &TNode) {
        Assert!(q.getKind() == Kind::FORALL);
        let qi = self.getQuantInfo(q);
        if !qi.isActive() {
            // quantified formula is already inactive
            return;
        }
        Assert!(!val.isNull());
        Assert!(val.getType(None).isBoolean());
        let mut val = val.clone();
        if !val.isConst() && val != *self.d_none {
            // in the rare case that we evaluate to non-constant, we treat this
            // as "some" here instead. This can happen if a term is congruent to
            // an (unassigned) Boolean term.
            val = self.getSome();
        }
        Assert!(*self.d_numActiveQuant.get() > 0);
        // check whether we should set inactive
        let mut setInactive = false;
        let tevMode = *self.d_tevMode.borrow();
        if self.isNone(&val) {
            // a top-level constraint is "none", i.e. this instantiation will
            // generate a predicate over new terms.
            if tevMode == TermEvaluatorMode::CONFLICT || tevMode == TermEvaluatorMode::PROP {
                // if we are looking for conflicts and propagations only, we
                // are now inactive
                setInactive = true;
            } else {
                qi.setNoConflict();
            }
        } else if self.isSome(&val) {
            // it has the "some" value, and we have any constraint, we remain
            // active but are not strictly a conflict
            if tevMode == TermEvaluatorMode::CONFLICT {
                // if we require conflicts, we are inactive now
                setInactive = true;
            } else {
                qi.setNoConflict();
            }
        } else {
            Assert!(val.isConst());
            let req = qi.getConstraints().get(p).copied();
            Assert!(req.is_some());
            if req.is_some_and(|r| *val.getConst::<bool>() != r) {
                setInactive = true;
            }
        }
        // if we should set inactive, update qi and decrement d_numActiveQuant
        if setInactive {
            qi.setFailureConstraint(p);
            self.setQuantInactive(&qi);
        }
        // otherwise, we could have an instantiation, but we do not check for
        // this here; instead this is handled based on watching the number of
        // free variables assigned.
    }
}
