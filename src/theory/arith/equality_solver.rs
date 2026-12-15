//! Port of src/theory/arith/equality_solver.{h,cpp}.
//!
//! Arithmetic equality solver.
//!
//! The nested class `EqualitySolver::EqualitySolverNotify` is
//! `EqualitySolverNotify`, beside it. The congruence manager, which the
//! linear solver owns, is held by a `Weak`.
//!
//! eikon adds to the equality engine only the function kinds that it has:
//! `EXPONENTIAL`, `SINE`, `IAND` and `PIAND` are kinds that safe mode
//! excludes (docs/porting.md, "Safe mode decides the scope").

use std::cell::RefCell;
use std::rc::{Rc, Weak};

use crate::Kind;
use crate::base::pointer::Pointer;
use crate::context::cdhashset::CDHashSet;
use crate::expr::node::{Node, TNode};
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::arith::inference_manager::InferenceManager;
use crate::theory::arith::linear::congruence_manager::ArithCongruenceManager;
use crate::theory::ee_setup_info::EeSetupInfo;
use crate::theory::theory_id::TheoryId;
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::theory::theory_state::TheoryState;
use crate::theory::uf::equality_engine::EqualityEngine;
use crate::theory::uf::equality_engine_notify::EqualityEngineNotify;

type NodeSet = CDHashSet<Node>;

/// The arithmetic equality solver. This class manages arithmetic
/// equalities in the default way via an equality engine, or defers to the
/// congruence manager of linear arithmetic if setCongruenceManager is called
/// on a non-null congruence manager.
///
/// Arithmetic equalities (from the perspective of this class) originate
/// from both the theory of arithmetic and other theories, e.g. strings.
pub struct EqualitySolver {
    #[allow(dead_code)]
    base: EnvObj,
    /// reference to the state
    d_astate: Weak<dyn TheoryState>,
    /// reference to parent
    d_aim: Weak<InferenceManager>,
    /// Equality solver notify
    d_notify: Rc<EqualitySolverNotify>,
    /// Pointer to the equality engine
    d_ee: RefCell<Option<Rc<EqualityEngine>>>,
    /// The literals we have propagated
    d_propLits: NodeSet,
    /// Pointer to the congruence manager, for notifications of propagations
    d_acm: RefCell<Option<Weak<ArithCongruenceManager>>>,
}

impl EqualitySolver {
    pub fn new(
        env: &Rc<Env>,
        astate: &Weak<dyn TheoryState>,
        aim: &Weak<InferenceManager>,
    ) -> Rc<Self> {
        Rc::new_cyclic(|this: &Weak<EqualitySolver>| {
            let base = EnvObj::new(env);
            let d_propLits = NodeSet::new(&base.context());
            Self {
                base,
                d_astate: astate.clone(),
                d_aim: aim.clone(),
                d_notify: Rc::new(EqualitySolverNotify::new(this)),
                d_ee: RefCell::new(None),
                d_propLits,
                d_acm: RefCell::new(None),
            }
        })
    }

    /// Returns true if we need an equality engine, see
    /// Theory::needsEqualityEngine.
    pub fn needsEqualityEngine(&self, esi: &mut EeSetupInfo) -> bool {
        esi.d_notify = Some(self.d_notify.clone());
        esi.d_name = String::from("arith::ee");
        true
    }

    /// Finish initialize
    pub fn finishInit(&self) {
        *self.d_ee.borrow_mut() = self.d_astate.get().getEqualityEngine();
        let ee = self
            .d_ee
            .borrow()
            .clone()
            .expect("an equality engine for arithmetic");
        // add the function kinds
        ee.addFunctionKind(Kind::NONLINEAR_MULT, false, false);
        ee.addFunctionKind(Kind::POW2, false, false);
    }

    /// Pre-notify fact, return true if we are finished processing, false if
    /// we wish to assert the fact to the equality engine of this class.
    pub fn preNotifyFact(
        &self,
        atom: &TNode,
        _pol: bool,
        _fact: &TNode,
        _isPrereg: bool,
        _isInternal: bool,
    ) -> bool {
        if atom.getKind() != Kind::EQUAL {
            // finished processing, since not beneficial to add non-equality
            // facts
            return true;
        }
        // we will process
        false
    }

    /// Return an explanation for the literal lit (which was previously
    /// propagated by this solver).
    pub fn explain(&self, lit: &TNode) -> TrustNode {
        if let Some(acm) = self.acm() {
            // if we are using the congruence manager, consult whether it can
            // explain
            if acm.canExplain(lit) {
                return acm.explain(lit);
            }
            // otherwise, don't explain
            return TrustNode::null();
        }
        // check if we propagated it?
        if !self.d_propLits.contains(&Node::from(lit)) {
            return TrustNode::null();
        }
        // if we did, explain with the arithmetic inference manager
        self.d_aim.get().explainLit(lit)
    }

    /// Set the congruence manager, which will be notified of propagations
    pub fn setCongruenceManager(&self, acm: Option<&Rc<ArithCongruenceManager>>) {
        *self.d_acm.borrow_mut() = acm.map(Rc::downgrade);
    }

    /// eikon: the congruence manager, if it is set.
    fn acm(&self) -> Option<Rc<ArithCongruenceManager>> {
        self.d_acm.borrow().as_ref().map(Pointer::get)
    }

    /// Propagate literal
    fn propagateLit(&self, lit: &Node) -> bool {
        if let Some(acm) = self.acm() {
            // if we are using the congruence manager, notify it
            return acm.propagate(&TNode::from(lit));
        }
        let aim = self.d_aim.get();
        // if we've already propagated, ignore
        if aim.hasPropagated(&TNode::from(lit)) {
            return true;
        }
        // notice this is only used when ee-mode=distributed
        // remember that this was a literal we propagated
        self.d_propLits.insert(lit);
        aim.propagateLit(&TNode::from(lit))
    }

    /// Conflict when two constants merge
    fn conflictEqConstantMerge(&self, a: &TNode, b: &TNode) {
        if let Some(acm) = self.acm() {
            // if we are using the congruence manager, notify it
            let eq = a.eqNode(b);
            acm.propagate(&TNode::from(&eq));
            return;
        }
        self.d_aim.get().conflictEqConstantMerge(a, b);
    }
}

/// Notification class from the equality engine
pub struct EqualitySolverNotify {
    /// reference to parent
    d_es: Weak<EqualitySolver>,
}

impl EqualitySolverNotify {
    pub fn new(es: &Weak<EqualitySolver>) -> Self {
        Self { d_es: es.clone() }
    }
}

impl EqualityEngineNotify for EqualitySolverNotify {
    fn eqNotifyTriggerPredicate(&self, predicate: &TNode, value: bool) -> bool {
        if value {
            return self.d_es.get().propagateLit(&Node::from(predicate));
        }
        self.d_es.get().propagateLit(&predicate.notNode())
    }

    fn eqNotifyTriggerTermEquality(
        &self,
        _tag: TheoryId,
        t1: &TNode,
        t2: &TNode,
        value: bool,
    ) -> bool {
        if value {
            return self.d_es.get().propagateLit(&t1.eqNode(t2));
        }
        self.d_es.get().propagateLit(&t1.eqNode(t2).notNode())
    }

    fn eqNotifyConstantTermMerge(&self, t1: &TNode, t2: &TNode) {
        self.d_es.get().conflictEqConstantMerge(t1, t2);
    }

    fn eqNotifyNewClass(&self, _t: &TNode) {}

    fn eqNotifyMerge(&self, _t1: &TNode, _t2: &TNode) {}

    fn eqNotifyDisequal(&self, _t1: &TNode, _t2: &TNode, _reason: &TNode) {}
}
