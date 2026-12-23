//! Port of src/theory/quantifiers/term_pools.{h,cpp}.
//!
//! Utilities for term pools.
//!
//! The quantifiers state (`d_qs`), owned by the quantifiers theory, is a
//! `Weak`. The maps, which cvc5 keeps in `std::map`s and changes in
//! non-`const` methods, are `BTreeMap`s behind `RefCell`s.

use std::cell::RefCell;
use std::collections::{BTreeMap, HashSet};
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::kind::Kind;
use crate::expr::node::Node;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::quantifiers::quant_util::QuantifiersUtil;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::theory::Effort;
use crate::theory::theory_state::TheoryState;
use crate::{Assert, AssertEqual};

/// Information concerning a pool variable.
#[derive(Default)]
pub struct TermPoolDomain {
    /// The list of terms on this round. This is cleared at the beginning of
    /// an instantiation round. The members are unique modulo equality.
    pub d_currTerms: Vec<Node>,
    /// The list in this pool
    d_terms: Vec<Node>,
}

impl TermPoolDomain {
    /// initialize, which clears the data below
    pub fn initialize(&mut self) {
        self.d_terms.clear();
    }

    /// add node to this pool
    pub fn add(&mut self, n: Node) {
        if !self.d_terms.contains(&n) {
            self.d_terms.push(n);
        }
    }

    /// Get the terms in this pool
    pub fn getTerms(&mut self) -> &mut Vec<Node> {
        &mut self.d_terms
    }
}

/// Contains all annotations that pertain to pools for a given quantified
/// formula.
#[derive(Default)]
pub struct TermPoolQuantInfo {
    /// Annotations of kind INST_ADD_TO_POOL
    pub d_instAddToPool: Vec<Node>,
    /// Annotations of kind SKOLEM_ADD_TO_POOL
    pub d_skolemAddToPool: Vec<Node>,
}

impl TermPoolQuantInfo {
    /// initialize, which clears the data below
    pub fn initialize(&mut self) {
        self.d_instAddToPool.clear();
        self.d_skolemAddToPool.clear();
    }
}

/// Term pools, which tracks the values of "pools", which are used for
/// pool-based instantiation.
pub struct TermPools {
    // eikon: QuantifiersUtil's base, which no method of this class reads.
    #[allow(dead_code)]
    base: EnvObj,
    /// reference to the quantifiers state
    d_qs: Weak<QuantifiersState>,
    /// Maps pools to a domain
    d_pools: RefCell<BTreeMap<Node, TermPoolDomain>>,
    /// Maps quantifiers to info
    d_qinfo: RefCell<BTreeMap<Node, TermPoolQuantInfo>>,
}

impl TermPools {
    pub fn new(env: &Rc<Env>, qs: &Weak<QuantifiersState>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_qs: qs.clone(),
            d_pools: RefCell::new(BTreeMap::new()),
            d_qinfo: RefCell::new(BTreeMap::new()),
        }
    }

    /// Register pool p with initial value initValue.
    pub fn registerPool(&self, p: &Node, initValue: &[Node]) {
        // eikon: cvc5 marks p with PoolAttribute, which is left out, as only
        // `declare-pool` reaches this, which safe mode refuses
        // (src/theory/quantifiers/quantifiers_attributes.rs).
        let mut pools = self.d_pools.borrow_mut();
        let d = pools.entry(p.clone()).or_default();
        d.initialize();
        for i in initValue {
            AssertEqual!(i.getType(None), p.getType(None).getSetElementType());
            d.add(i.clone());
        }
    }

    /// Get terms for pool p, adds them to the vector terms.
    pub fn getTermsForPool(&self, p: &Node, terms: &mut Vec<Node>) {
        // for now, we assume p is a variable
        Assert!(p.isVar());
        let mut pools = self.d_pools.borrow_mut();
        let dom = pools.entry(p.clone()).or_default();
        if dom.getTerms().is_empty() {
            return;
        }
        // if we have yet to compute terms on this round
        if dom.d_currTerms.is_empty() {
            let qs = self.d_qs.get();
            let mut reps: HashSet<Node> = HashSet::new();
            // eliminate modulo equality
            for t in dom.d_terms.clone() {
                let r = Node::from(qs.getRepresentative(&t));
                if reps.insert(r) {
                    dom.d_currTerms.push(t);
                }
            }
        }
        terms.extend(dom.d_currTerms.iter().cloned());
    }

    /// Process instantiation, called at the moment we successfully instantiate
    /// q with terms. This adds terms to pools based on INST_ADD_TO_POOL
    /// annotations.
    pub fn processInstantiation(&self, q: &Node, terms: &[Node]) {
        // success is ignored, meaning that inst-add-to-pool annotates
        self.processInternal(q, terms, true);
    }

    /// Same as above, for SKOLEM_ADD_TO_POOL.
    pub fn processSkolemization(&self, q: &Node, skolems: &[Node]) {
        self.processInternal(q, skolems, false);
    }

    fn processInternal(&self, q: &Node, ts: &[Node], isInst: bool) {
        Assert!(q.getKind() == Kind::FORALL);
        let qinfo = self.d_qinfo.borrow();
        let Some(info) = qinfo.get(q) else {
            // does not impact
            return;
        };
        let vars: Vec<Node> = (&q[0]).into_iter().map(Node::from).collect();
        Assert!(vars.len() == ts.len());
        let cmds = if isInst {
            &info.d_instAddToPool
        } else {
            &info.d_skolemAddToPool
        };
        for c in cmds {
            Assert!(c.getNumChildren() == 2);
            let t = Node::from(&c[0]);
            // substitute the term
            let st = t.substitute_iter(&vars, ts, None);
            // add to pool
            let mut pools = self.d_pools.borrow_mut();
            let dom = pools.entry(Node::from(&c[1])).or_default();
            dom.add(st);
        }
    }
}

impl QuantifiersUtil for TermPools {
    /// reset, which resets the current values of pools
    fn reset(&self, _e: Effort) -> bool {
        for p in self.d_pools.borrow_mut().values_mut() {
            p.d_currTerms.clear();
        }
        true
    }

    /// Called for new quantifiers, which computes TermPoolQuantInfo above
    fn registerQuantifier(&self, q: &Node) {
        if q.getNumChildren() < 3 {
            return;
        }
        let mut qinfo = self.d_qinfo.borrow_mut();
        let qi = qinfo.entry(q.clone()).or_default();
        qi.initialize();
        for p in &q[2] {
            let pk = p.getKind();
            if pk == Kind::INST_ADD_TO_POOL {
                qi.d_instAddToPool.push(Node::from(p));
            } else if pk == Kind::SKOLEM_ADD_TO_POOL {
                qi.d_skolemAddToPool.push(Node::from(p));
            }
        }
        if qi.d_instAddToPool.is_empty() && qi.d_skolemAddToPool.is_empty() {
            qinfo.remove(q);
        }
    }

    /// Identify this module (for debugging, dynamic configuration, etc..)
    fn identify(&self) -> String {
        "TermPools".to_string()
    }
}
