//! Port of src/theory/quantifiers/relevant_domain.{h,cpp}.
//!
//! Implementation of relevant domain class.
//!
//! eikon: the relevant domains (`RDomain`), which cvc5 allocates and links by
//! pointers into a union find, are owned by one vector of the class
//! (`d_rdoms`), and a pointer to one is its index in it (docs/porting.md,
//! "Conventions decided by an agent": a graph that one vector owns). So
//! `getRDomain` returns an index, and `RDomain::merge` and
//! `RDomain::getParent`, which follow the links, take the vector and the
//! index of `this`. The quantifiers state, registry and term registry are
//! `Weak`s; the maps, which cvc5 changes in non-`const` methods, are behind
//! `RefCell`s. The traces, and the computation of the instantiation constant
//! body that only a trace of `compute` prints, are left out (the body is
//! computed again by `computeRelevantDomain`).

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, HashSet};
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::kind::Kind;
use crate::expr::node::Node;
use crate::expr::term_context::PolarityTermContext;
use crate::expr::term_context_stack::TCtxStack;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::arith::arith_msum::ArithMSum;
use crate::theory::quantifiers::quant_util::QuantifiersUtil;
use crate::theory::quantifiers::quantifiers_registry::QuantifiersRegistry;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::quantifiers::term_util::{InstVarNumAttribute, TermUtil};
use crate::theory::theory::Effort;
use crate::theory::theory_state::TheoryState;
use crate::util::rational::Rational;
use crate::{Assert, AssertEqual, CVC5_EQUAL, DebugUnhandled};

/// Relevant domain representation.
///
/// This data structure is inspired by the paper
/// "Complete Instantiation for Quantified Formulas in SMT" by
/// Ge et al., CAV 2009.
/// Notice that relevant domains may be equated to one another,
/// for example, if the quantified formula forall x. P( x, x )
/// exists in the current context, then the relevant domain of
/// arguments 1 and 2 of P are equated.
#[derive(Default)]
pub struct RDomain {
    /// the set of terms in this relevant domain
    pub d_terms: Vec<Node>,
    /// the parent of this relevant domain
    d_parent: Option<usize>,
}

impl RDomain {
    pub fn new() -> Self {
        Self {
            d_terms: Vec::new(),
            d_parent: None,
        }
    }

    /// reset this object
    pub fn reset(&mut self) {
        self.d_parent = None;
        self.d_terms.clear();
    }

    /// merge this with r
    /// This sets d_parent of this to r and
    /// copies the terms of this to r.
    pub fn merge(doms: &mut [RDomain], this: usize, r: usize) {
        Assert!(doms[this].d_parent.is_none());
        Assert!(doms[r].d_parent.is_none());
        doms[this].d_parent = Some(r);
        let terms = std::mem::take(&mut doms[this].d_terms);
        for t in terms {
            doms[r].addTerm(t);
        }
    }

    /// add term to the relevant domain
    pub fn addTerm(&mut self, t: Node) {
        if !self.d_terms.contains(&t) {
            self.d_terms.push(t);
        }
    }

    /// get the parent of this
    pub fn getParent(doms: &mut [RDomain], this: usize) -> usize {
        match doms[this].d_parent {
            None => this,
            Some(parent) => {
                let p = Self::getParent(doms, parent);
                doms[this].d_parent = Some(p);
                p
            }
        }
    }

    /// remove redundant terms for d_terms, removes
    /// duplicates modulo equality.
    pub fn removeRedundantTerms(&mut self, qs: &QuantifiersState) {
        let mut rterms: BTreeMap<Node, Node> = BTreeMap::new();
        for t in &self.d_terms {
            let mut r = t.clone();
            if !TermUtil::hasInstConstAttr(t) {
                r = Node::from(&qs.getRepresentative(t));
            }
            rterms.entry(r).or_insert_with(|| t.clone());
        }
        self.d_terms.clear();
        for (_, t) in rterms {
            self.d_terms.push(t);
        }
    }

    /// is n in this relevant domain?
    pub fn hasTerm(&self, n: &Node) -> bool {
        self.d_terms.contains(n)
    }
}

/// relevant domain literal
/// Caches the effect of literals on the relevant domain.
#[derive(Default)]
struct RDomainLit {
    /// whether this literal forces the merge of two relevant domains
    d_merge: bool,
    /// the relevant domains that are merged as a result
    /// of this literal
    d_rd: [Option<usize>; 2],
    /// the terms that are added to
    /// the relevant domain as a result of this literal
    d_val: Vec<Node>,
}

/// Relevant Domain
///
/// This class computes the relevant domain of
/// functions and quantified formulas based on
/// techniques from "Complete Instantiation for Quantified
/// Formulas in SMT" by Ge et al., CAV 2009.
///
/// Calling compute() will compute a representation
/// of relevant domain information, which be accessed
/// by getRDomain(...) calls. It is intended to be called
/// at full effort check, after we have initialized
/// the term database.
pub struct RelevantDomain {
    base: EnvObj,
    /// the relevant domains for each quantified formula and function,
    /// for each variable # and argument #.
    d_rel_doms: RefCell<BTreeMap<Node, BTreeMap<usize, usize>>>,
    /// eikon: the relevant domains that d_rel_doms points to (see the header)
    d_rdoms: RefCell<Vec<RDomain>>,
    /// Reference to the quantifiers state object
    d_qs: Weak<QuantifiersState>,
    /// Reference to the quantifiers registry
    d_qreg: Weak<QuantifiersRegistry>,
    /// Reference to the term registry
    d_treg: Weak<TermRegistry>,
    /// have we computed the relevant domain on this full effort check?
    d_is_computed: Cell<bool>,
    /// Cache of the effect of literals on the relevant domain
    d_rel_dom_lit: RefCell<BTreeMap<bool, BTreeMap<bool, BTreeMap<Node, RDomainLit>>>>,
}

impl RelevantDomain {
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        qr: &Weak<QuantifiersRegistry>,
        tr: &Weak<TermRegistry>,
    ) -> Self {
        Self {
            base: EnvObj::new(env),
            d_rel_doms: RefCell::new(BTreeMap::new()),
            d_rdoms: RefCell::new(Vec::new()),
            d_qs: qs.clone(),
            d_qreg: qr.clone(),
            d_treg: tr.clone(),
            d_is_computed: Cell::new(false),
            d_rel_dom_lit: RefCell::new(BTreeMap::new()),
        }
    }

    /// get the relevant domain
    ///
    /// Gets object representing the relevant domain of the i^th argument of n.
    ///
    /// If getParent is true, we return the representative
    /// of the equivalence class of relevant domain objects,
    /// which is computed as a union find (see RDomain::d_parent).
    ///
    /// eikon: the object is returned as its index in the vector that
    /// `getRDomainTerms` reads (see the header).
    pub fn getRDomain(&self, n: &Node, i: usize, getParent: bool) -> usize {
        let mut rel_doms = self.d_rel_doms.borrow_mut();
        let mut rdoms = self.d_rdoms.borrow_mut();
        let r = *rel_doms
            .entry(n.clone())
            .or_default()
            .entry(i)
            .or_insert_with(|| {
                rdoms.push(RDomain::new());
                rdoms.len() - 1
            });
        if getParent {
            RDomain::getParent(&mut rdoms, r)
        } else {
            r
        }
    }

    /// eikon: the terms of the relevant domain that `getRDomain` returned,
    /// as cvc5 reads `getRDomain(...)->d_terms`.
    pub fn getRDomainTerms(&self, r: usize) -> std::cell::Ref<'_, Vec<Node>> {
        std::cell::Ref::map(self.d_rdoms.borrow(), |rdoms| &rdoms[r].d_terms)
    }

    /// Compute the relevant domain
    pub fn compute(&self) {
        if !self.d_is_computed.get() {
            self.d_is_computed.set(true);
            {
                let rel_doms = self.d_rel_doms.borrow();
                let mut rdoms = self.d_rdoms.borrow_mut();
                for r in rel_doms.values() {
                    for rr in r.values() {
                        rdoms[*rr].reset();
                    }
                }
            }
            let treg = self.d_treg.get();
            let fm = treg.getModel();
            for i in 0..fm.getNumAssertedQuantifiers() {
                let q = fm.getAssertedQuantifier(i, None);
                self.computeRelevantDomain(&q);
            }

            let db = treg.getTermDatabase();
            let mut k = 0;
            while k < db.getNumOperators() {
                let op = db.getOperator(k);
                let sz = db.getNumGroundTerms(&op);
                for i in 0..sz {
                    let n = db.getGroundTerm(&op, i);
                    // if it is a non-redundant term
                    if db.isTermActive(&n) {
                        for j in 0..n.getNumChildren() {
                            let rf = self.getRDomain(&op, j, true);
                            self.d_rdoms.borrow_mut()[rf].addTerm(Node::from(&n[j]));
                        }
                    }
                }
                k += 1;
            }
            // print debug and verify types are correct
            let nm = self.base.nodeManager();
            let qs = self.d_qs.get();
            let rel_doms = self.d_rel_doms.borrow();
            let mut rdoms = self.d_rdoms.borrow_mut();
            for (dfirst, dsecond) in rel_doms.iter() {
                for (ddfirst, r) in dsecond.iter() {
                    let r = *r;
                    let rp = RDomain::getParent(&mut rdoms, r);
                    if r == rp {
                        rdoms[r].removeRedundantTerms(&qs);
                    }
                    if dfirst.getKind() == Kind::FORALL {
                        let expectedType = dfirst[0][*ddfirst].getType(None);
                        for t in rdoms[r].d_terms.iter_mut() {
                            let tt = t.getType(None);
                            if tt != expectedType {
                                // Computation may merge Int with Real due to inequalities. We
                                // correct this here.
                                if tt.isInteger() && expectedType.isReal() {
                                    *t = nm.mkNode(Kind::TO_REAL, &*t);
                                } else {
                                    DebugUnhandled!(
                                        "Relevant domain: bad type {}, expected {}",
                                        t.getType(None).toString(),
                                        expectedType.toString()
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    /// Compute the relevant domain for quantified formula q.
    fn computeRelevantDomain(&self, q: &Node) {
        Assert!(q.getKind() == Kind::FORALL);
        let n = self.d_qreg.get().getInstConstantBody(q);
        // we care about polarity in the traversal, so we use a polarity term context
        let tc = PolarityTermContext::new();
        let mut ctx = TCtxStack::new(&tc);
        ctx.pushInitial(&n);
        let mut visited: HashSet<(Node, u32)> = HashSet::new();
        let mut hasPol = false;
        let mut pol = false;
        while !ctx.empty() {
            let curr = ctx.getCurrent();
            ctx.pop();
            if !visited.contains(&curr) {
                visited.insert(curr.clone());
                let node = curr.0;
                // if not a quantified formula
                if !node.isClosure() {
                    let nodeVal = curr.1;
                    // get the polarity of the current term and process it
                    PolarityTermContext::getFlags(nodeVal, &mut hasPol, &mut pol);
                    self.computeRelevantDomainNode(q, &node, hasPol, pol);
                    // traverse the children
                    ctx.pushChildren(&node, nodeVal);
                }
            }
        }
    }

    /// Compute the relevant domain for a subformula n of q,
    /// whose polarity is given by hasPol/pol.
    fn computeRelevantDomainNode(&self, q: &Node, n: &Node, hasPol: bool, pol: bool) {
        let op = self.d_treg.get().getTermDatabase().getMatchOperator(n);
        // Relevant domain only makes sense for non-parametric operators, thus we
        // check op==n.getOperator() here. This otherwise would lead to bad types
        // for terms in the relevant domain.
        if !op.isNull() && op == n.getOperator() {
            for i in 0..n.getNumChildren() {
                let rf = self.getRDomain(&op, i, true);
                if n[i].getKind() == Kind::ITE {
                    for j in 1..=2 {
                        self.computeRelevantDomainOpCh(rf, &Node::from(&n[i][j]));
                    }
                } else {
                    self.computeRelevantDomainOpCh(rf, &Node::from(&n[i]));
                }
            }
        }

        if ((n.getKind() == Kind::EQUAL && !n[0].getType(None).isBoolean())
            || n.getKind() == Kind::GEQ)
            && TermUtil::hasInstConstAttr(n)
        {
            // compute the information for what this literal does
            self.computeRelevantDomainLit(q, hasPol, pol, n);
            let rel_dom_lit = self.d_rel_dom_lit.borrow();
            let rdl = &rel_dom_lit[&hasPol][&pol][n];
            let mut rdoms = self.d_rdoms.borrow_mut();
            if rdl.d_merge {
                Assert!(rdl.d_rd[0].is_some() && rdl.d_rd[1].is_some());
                let rd1 = RDomain::getParent(&mut rdoms, rdl.d_rd[0].unwrap());
                let rd2 = RDomain::getParent(&mut rdoms, rdl.d_rd[1].unwrap());
                if rd1 != rd2 {
                    RDomain::merge(&mut rdoms, rd1, rd2);
                }
            } else if let Some(rd0) = rdl.d_rd[0] {
                let rd = RDomain::getParent(&mut rdoms, rd0);
                for v in &rdl.d_val {
                    rdoms[rd].addTerm(v.clone());
                }
            }
        }
    }

    /// Compute the relevant domain when the term n
    /// is in a position to be included in relevant domain rf.
    fn computeRelevantDomainOpCh(&self, rf: usize, n: &Node) {
        if n.getKind() == Kind::INST_CONSTANT {
            let q = TermUtil::getInstConstAttr(n);
            // merge the RDomains
            let id = n.getAttribute(InstVarNumAttribute) as usize;
            AssertEqual!(q[0][id].getType(None), n.getType(None));
            let rq = self.getRDomain(&q, id, true);
            if rf != rq {
                RDomain::merge(&mut self.d_rdoms.borrow_mut(), rq, rf);
            }
        } else if !TermUtil::hasInstConstAttr(n) {
            // term to add
            self.d_rdoms.borrow_mut()[rf].addTerm(n.clone());
        }
    }

    /// compute relevant domain for literal.
    ///
    /// Updates the relevant domains based on a literal n in quantified
    /// formula q whose polarity is given by hasPol/pol.
    ///
    /// eikon: the cache entry is computed before it is inserted, where cvc5
    /// inserts it first and fills it in; nothing reads the cache meanwhile.
    fn computeRelevantDomainLit(&self, q: &Node, hasPol: bool, pol: bool, n: &Node) {
        if self
            .d_rel_dom_lit
            .borrow()
            .get(&hasPol)
            .and_then(|m| m.get(&pol))
            .is_some_and(|m| m.contains_key(n))
        {
            return;
        }
        let rdl = self.computeRelevantDomainLitInternal(q, hasPol, pol, n);
        self.d_rel_dom_lit
            .borrow_mut()
            .entry(hasPol)
            .or_default()
            .entry(pol)
            .or_default()
            .insert(n.clone(), rdl);
    }

    /// eikon: the body of computeRelevantDomainLit, which returns the cache
    /// entry.
    fn computeRelevantDomainLitInternal(
        &self,
        q: &Node,
        hasPol: bool,
        pol: bool,
        n: &Node,
    ) -> RDomainLit {
        let nm = self.base.nodeManager();
        let mut rdl = RDomainLit {
            d_merge: false,
            ..Default::default()
        };
        let mut varCount: usize = 0;
        let mut varCh: usize = 0;
        Assert!(n.getNumChildren() == 2);
        for i in 0..2 {
            if n[i].getKind() == Kind::INST_CONSTANT {
                // must get the quantified formula this belongs to, which may be
                // different from q
                let ni = Node::from(&n[i]);
                let qi = TermUtil::getInstConstAttr(&ni);
                let id = ni.getAttribute(InstVarNumAttribute) as usize;
                rdl.d_rd[i] = Some(self.getRDomain(&qi, id, false));
                varCount += 1;
                varCh = i;
            } else {
                rdl.d_rd[i] = None;
            }
        }

        let mut rAdd = Node::null();
        let mut rVar = Node::null();
        let mut varLhs = true;
        if varCount == 2 {
            // don't merge Int and Real
            rdl.d_merge = CVC5_EQUAL!(n[0].getType(None), n[1].getType(None));
        } else if varCount == 1 {
            rVar = Node::from(&n[varCh]);
            rAdd = Node::from(&n[1 - varCh]);
            varLhs = varCh == 0;
            rdl.d_rd[0] = rdl.d_rd[varCh];
            rdl.d_rd[1] = None;
        } else if n[0].getType(None).isRealOrInt() {
            // solve the inequality for one/two variables, if possible
            let mut msum: BTreeMap<Node, Node> = BTreeMap::new();
            if ArithMSum::getMonomialSumLit(n, &mut msum) {
                let mut var = Node::null();
                let mut var2 = Node::null();
                let mut hasNonVar = false;
                for m in msum.keys() {
                    if !m.isNull()
                        && m.getKind() == Kind::INST_CONSTANT
                        && TermUtil::getInstConstAttr(m) == *q
                    {
                        if var.isNull() {
                            var = m.clone();
                        } else if var2.isNull() {
                            var2 = m.clone();
                        } else {
                            hasNonVar = true;
                        }
                    } else {
                        hasNonVar = true;
                    }
                }
                if !var.isNull() {
                    Assert!(var.hasAttribute(InstVarNumAttribute));
                    if var2.isNull() {
                        // single variable solve
                        let mut veq_c = Node::null();
                        let mut val = Node::null();
                        let ires =
                            ArithMSum::isolate(&var, &msum, &mut veq_c, &mut val, n.getKind());
                        if ires != 0 && veq_c.isNull() {
                            rVar = var.clone();
                            rAdd = val;
                            varLhs = ires == 1;
                            rdl.d_rd[0] = Some(self.getRDomain(
                                q,
                                var.getAttribute(InstVarNumAttribute) as usize,
                                false,
                            ));
                            rdl.d_rd[1] = None;
                        }
                    } else if !hasNonVar && CVC5_EQUAL!(var.getType(None), var2.getType(None)) {
                        Assert!(var2.hasAttribute(InstVarNumAttribute));
                        // merge the domains
                        rdl.d_rd[0] = Some(self.getRDomain(
                            q,
                            var.getAttribute(InstVarNumAttribute) as usize,
                            false,
                        ));
                        rdl.d_rd[1] = Some(self.getRDomain(
                            q,
                            var2.getAttribute(InstVarNumAttribute) as usize,
                            false,
                        ));
                        rdl.d_merge = true;
                    }
                }
            }
        }
        if rdl.d_merge {
            // do not merge if constant negative polarity
            if hasPol && !pol {
                rdl.d_merge = false;
            }
            return rdl;
        }
        if !rAdd.isNull() {
            // Ensure that rAdd has the same type as the variable. This is necessary
            // since GEQ may mix Int and Real, as well as the equality solving above
            // may introduce mixed Int and Real.
            rAdd = TermUtil::ensureType(&rAdd, &rVar.getType(None));
        }
        if !rAdd.isNull() && !TermUtil::hasInstConstAttr(&rAdd) {
            // the negative occurrence adds the term to the domain
            if !hasPol || !pol {
                rdl.d_val.push(rAdd.clone());
            }
            // the positive occurrence adds other terms
            if (!hasPol || pol) && n[0].getType(None).isInteger() {
                if n.getKind() == Kind::EQUAL {
                    for i in 0..2 {
                        let roff = nm.mkNode(
                            Kind::ADD,
                            (
                                &rAdd,
                                &nm.mkConstInt(&Rational::from(if i == 0 { 1 } else { -1 })),
                            ),
                        );
                        rdl.d_val.push(roff);
                    }
                } else if n.getKind() == Kind::GEQ {
                    let roff = nm.mkNode(
                        Kind::ADD,
                        (
                            &rAdd,
                            &nm.mkConstInt(&Rational::from(if varLhs { 1 } else { -1 })),
                        ),
                    );
                    rdl.d_val.push(roff);
                }
            }
        } else {
            rdl.d_rd[0] = None;
            rdl.d_rd[1] = None;
        }
        rdl
    }
}

impl QuantifiersUtil for RelevantDomain {
    /// Reset.
    fn reset(&self, _e: Effort) -> bool {
        self.d_is_computed.set(false);
        true
    }

    /// Register the quantified formula q
    fn registerQuantifier(&self, _q: &Node) {}

    /// identify
    fn identify(&self) -> String {
        "RelevantDomain".to_string()
    }
}
