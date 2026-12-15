//! Port of src/theory/quantifiers/inst_strategy_pool.{h,cpp}.
//!
//! Pool-based instantiation strategy
//!
//! eikon: the strategy passes itself to the quantifiers registry as the owner
//! of a quantified formula, so `new` makes it with `Rc::new_cyclic`, and it
//! keeps a `Weak` to itself (docs/porting.md, "Mutual references").
//!
//! Simplified, as safe mode fixes the option: `--user-pool` is expert, so it
//! is `trust`. `registerQuantifier` does not test for `ignore`, and
//! `checkOwnership` does not test for `trust`.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::Warning;
use crate::expr::kind::Kind;
use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::theory::inference_id::InferenceId;
use crate::theory::quantifiers::quant_module::{
    QEffort, QuantifiersModule, QuantifiersModule_data,
};
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_registry::QuantifiersRegistry;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::quantifiers::term_tuple_enumerator::{
    TermTupleEnumeratorEnv, mkTermTupleEnumeratorPool,
};
use crate::theory::theory::Effort;
use crate::theory::theory_state::TheoryState;

/// Pool-based instantiation. This implements a strategy for instantiating
/// quantifiers based on user-provided pool annotations.
///
/// When check is invoked, this strategy considers each
/// INST_POOL annotation on quantified formulas. For each annotation, it
/// instantiates the associated quantified formula with the Cartesian
/// product of terms currently in the pool, using efficient techniques for
/// enumerating over tuples of terms, as implemented in the term tuple
/// enumerator utilities (see quantifiers/term_tuple_enumerator.h).
pub struct InstStrategyPool {
    base: QuantifiersModule_data,
    /// eikon: this strategy, as cvc5's `this`
    d_this: Weak<InstStrategyPool>,
    /// Map from quantified formulas to user pools
    d_userPools: RefCell<BTreeMap<Node, Vec<Node>>>,
}

impl InstStrategyPool {
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        qim: &Weak<QuantifiersInferenceManager>,
        qr: &Weak<QuantifiersRegistry>,
        tr: &Weak<TermRegistry>,
    ) -> Rc<Self> {
        Rc::new_cyclic(|this| Self {
            base: QuantifiersModule_data::new(env, qs, qim, qr, tr),
            d_this: this.clone(),
            d_userPools: RefCell::new(BTreeMap::new()),
        })
    }

    /// Has standard product semantics. A pool has product semantics for a
    /// quantified formula forall x : S. F if it specifies a list of sets whose
    /// element types are S.
    pub fn hasProductSemantics(q: &Node, p: &Node) -> bool {
        Assert!(q.getKind() == Kind::EXISTS || q.getKind() == Kind::FORALL);
        Assert!(p.getKind() == Kind::INST_POOL);
        let nchild = p.getNumChildren();
        if nchild != q[0].getNumChildren() {
            return false;
        }
        for i in 0..nchild {
            Assert!(p[i].getType(None).isSet());
            let tn = p[i].getType(None).getSetElementType();
            if tn != q[0][i].getType(None) {
                // the i^th pool in the annotation does not match the i^th variable
                return false;
            }
        }
        true
    }

    /// Has tuple semantics. A pool has tuple semantics for a quantified formula
    /// forall x : S. F if it specifies a set whose elements are (Tuple S).
    pub fn hasTupleSemantics(q: &Node, p: &Node) -> bool {
        Assert!(q.getKind() == Kind::EXISTS || q.getKind() == Kind::FORALL);
        Assert!(p.getKind() == Kind::INST_POOL);
        if p.getNumChildren() != 1 {
            return false;
        }
        Assert!(p[0].getType(None).isSet());
        let ptn = p[0].getType(None).getSetElementType();
        if !ptn.isTuple() {
            return false;
        }
        let targs: Vec<TypeNode> = ptn.getTupleTypes();
        let nchild = targs.len();
        if nchild != q[0].getNumChildren() {
            return false;
        }
        for i in 0..nchild {
            if targs[i] != q[0][i].getType(None) {
                // the i^th component type of the pool in the annotation does not
                // match the i^th variable
                return false;
            }
        }
        true
    }

    /// Process quantified formula with user pool, return true if we are in
    /// conflict
    fn process(&self, q: &Node, p: &Node, addedLemmas: &mut u64) -> bool {
        Assert!(q.getKind() == Kind::FORALL && p.getKind() == Kind::INST_POOL);
        // maybe has tuple semantics?
        if Self::hasTupleSemantics(q, p) {
            return self.processTuple(q, p, addedLemmas);
        }
        Assert!(Self::hasProductSemantics(q, p));
        // otherwise, process standard
        let ie = self.getInferenceManager().getInstantiate();
        let ttec = TermTupleEnumeratorEnv {
            d_fullEffort: true,
            d_increaseSum: self.base.base.options().borrow().quantifiers().enumInstSum,
            d_tr: self.base.d_treg.clone(),
        };
        let mut enumerator = mkTermTupleEnumeratorPool(q, &ttec, p);
        let mut terms: Vec<Node> = Vec::new();
        let mut failMask: Vec<bool> = Vec::new();
        // we instantiate exhaustively
        enumerator.init();
        while enumerator.hasNext() {
            if self.getState().isInConflict() {
                // could be conflicting for an internal reason
                return true;
            }
            enumerator.next(&mut terms);
            // try instantiation
            failMask.clear();
            if ie.addInstantiationExpFail(
                q,
                &mut terms,
                &mut failMask,
                InferenceId::QUANTIFIERS_INST_POOL,
                None,
                None,
                None,
            ) {
                *addedLemmas += 1;
            } else {
                // notify the enumerator of the failure
                enumerator.failureReason(&failMask);
            }
        }
        false
    }

    /// Process quantified formula with user pool with tuple semantics, return
    /// true if we are in conflict
    fn processTuple(&self, q: &Node, p: &Node, addedLemmas: &mut u64) -> bool {
        let ie = self.getInferenceManager().getInstantiate();
        let tp = self.getTermRegistry().getTermPools();
        // get the terms
        let mut terms: Vec<Node> = Vec::new();
        tp.getTermsForPool(&Node::from(&p[0]), &mut terms);
        // instantiation for each term in pool
        for t in &terms {
            if self.getState().isInConflict() {
                return true;
            }
            if t.getKind() != Kind::APPLY_CONSTRUCTOR {
                // a symbolic tuple is in the pool, we ignore it.
                continue;
            }
            let mut inst: Vec<Node> = t.begin().map(Node::from).collect();
            Assert!(inst.len() == q[0].getNumChildren());
            if ie.addInstantiation(
                q,
                &mut inst,
                InferenceId::QUANTIFIERS_INST_POOL_TUPLE,
                None,
                None,
            ) {
                *addedLemmas += 1;
            }
        }
        false
    }
}

impl QuantifiersModule for InstStrategyPool {
    fn QuantifiersModule_data(&self) -> &QuantifiersModule_data {
        &self.base
    }

    /// Presolve
    fn presolve(&self) {}

    /// Needs check.
    fn needsCheck(&self, e: Effort) -> bool {
        self.getState().getInstWhenNeedsCheck(e)
    }

    /// Reset round.
    fn reset_round(&self, _e: Effort) {}

    /// Register quantified formula q
    fn registerQuantifier(&self, q: &Node) {
        // take into account user pools
        if q.getNumChildren() == 3 {
            let subsPat = self
                .getQuantifiersRegistry()
                .substituteBoundVariablesToInstConstants(&Node::from(&q[2]), q);
            // add patterns
            for p in subsPat.begin() {
                let p = Node::from(p);
                if p.getKind() == Kind::INST_POOL {
                    if Self::hasTupleSemantics(q, &p) || Self::hasProductSemantics(q, &p) {
                        self.d_userPools
                            .borrow_mut()
                            .entry(q.clone())
                            .or_default()
                            .push(p.clone());
                    } else {
                        Warning!(
                            "Cannot find semantics of pool ",
                            p.toString(),
                            " in ",
                            q.toString(),
                            "\n"
                        );
                    }
                }
            }
        }
    }

    /// Check ownership for q
    fn checkOwnership(&self, q: &Node) {
        if q.getNumChildren() == 3 {
            // if only using pools for instantiation, take ownership of this quantified
            // formula
            for p in q[2].begin() {
                if p.getKind() == Kind::INST_POOL {
                    let this: Weak<dyn QuantifiersModule> = self.d_this.clone();
                    self.getQuantifiersRegistry().setOwner(q, &this, Some(1));
                    return;
                }
            }
        }
    }

    /// Check.
    /// Adds instantiations for all currently asserted
    /// quantified formulas via calls to process(...)
    fn check(&self, _e: Effort, _quant_e: QEffort) {
        if self.d_userPools.borrow().is_empty() {
            return;
        }
        self.beginCallDebug();
        let fm = self.getTermRegistry().getModel();
        let mut inConflict = false;
        let mut addedLemmas: u64 = 0;
        let nquant = fm.getNumAssertedQuantifiers();
        for i in 0..nquant {
            let q = fm.getAssertedQuantifier(i, Some(true));
            let Some(pools) = self.d_userPools.borrow().get(&q).cloned() else {
                // no user pools for this
                continue;
            };
            if !self.getQuantifiersRegistry().hasOwnership(&q, self) {
                // quantified formula is not owned by this
                continue;
            }
            // process with each user pool
            for p in &pools {
                inConflict = self.process(&q, p, &mut addedLemmas);
                if inConflict {
                    break;
                }
            }
            if inConflict {
                break;
            }
        }
        self.endCallDebug();
    }

    /// Identify.
    fn identify(&self) -> String {
        "pool-inst".to_string()
    }
}
