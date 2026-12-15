//! Port of src/theory/arith/linear/linear_solver.{h,cpp}.
//!
//! The solver it wraps, TheoryArithPrivate, points back to it (`Weak`), so
//! it is built with `Rc::new_cyclic`; the inference manager is TheoryArith's
//! and followed through a `Weak` (docs/porting.md, "Mutual references").

use std::collections::{BTreeMap, BTreeSet};
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::arith::branch_and_bound::BranchAndBound;
use crate::theory::arith::inference_manager::InferenceManager;
use crate::theory::arith::linear::congruence_manager::ArithCongruenceManager;
use crate::theory::arith::linear::theory_arith_private::TheoryArithPrivate;
use crate::theory::inference_id::InferenceId;
use crate::theory::theory::Effort;
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::theory::theory_state::TheoryState;
use crate::theory::trust_substitutions::TrustSubstitutionMap;
use crate::theory::uf::equality_engine::EqualityEngine;
use crate::theory::valuation::EqualityStatus;
use crate::util::resource_manager::Resource;
use crate::{Node, TNode};

/// A wrapper of the linear arithmetic solver.
pub struct LinearSolver {
    #[allow(dead_code)]
    base: EnvObj,
    /// The inference manager
    d_im: Weak<InferenceManager>,
    /// The solver
    d_internal: Rc<TheoryArithPrivate>,
}

impl LinearSolver {
    pub fn new(
        env: &Rc<Env>,
        ts: &Weak<dyn TheoryState>,
        im: &Weak<InferenceManager>,
        bab: &Weak<BranchAndBound>,
    ) -> Rc<LinearSolver> {
        Rc::new_cyclic(|this: &Weak<LinearSolver>| LinearSolver {
            base: EnvObj::new(env),
            d_im: im.clone(),
            d_internal: TheoryArithPrivate::new(env, this, ts, bab),
        })
    }

    /// finish initialize
    pub fn finishInit(&self, ee: Option<&Rc<EqualityEngine>>) {
        self.d_internal.finishInit(ee);
    }

    /// Does non-context dependent setup for a node connected to a theory.
    pub fn preRegisterTerm(&self, n: &TNode) {
        self.d_internal.preRegisterTerm(n);
    }

    /// Propagate
    pub fn propagate(&self) {
        self.d_internal.propagate();
    }

    /// Explain propagated literal n
    pub fn explain(&self, n: &TNode) -> TrustNode {
        self.d_internal.explain(n)
    }

    /// Collect model values. This is the main method for extracting
    /// information about how to construct the model. This method relies on
    /// the caller for processing the map, which is done so that other
    /// modules (e.g. the non-linear extension) can modify arithModel before
    /// it is sent to the model.
    ///
    /// @param termSet The set of relevant terms
    /// @param arithModel Mapping from terms (of int/real type) to their
    /// values. The caller should assert equalities to the model for each
    /// entry in this map.
    /// @param arithModelIllTyped Mapping from terms (of int type) to real
    /// values. This is used for catching cases where this solver mistakenly
    /// set an integer variable to a real.
    pub fn collectModelValues(
        &self,
        termSet: &BTreeSet<Node>,
        arithModel: &mut BTreeMap<Node, Node>,
        arithModelIllTyped: &mut BTreeMap<Node, Node>,
    ) {
        self.d_internal
            .collectModelValues(termSet, arithModel, arithModelIllTyped);
    }

    /// Presolve
    pub fn presolve(&self) {
        self.d_internal.presolve();
    }

    /// Notify restart
    pub fn notifyRestart(&self) {
        self.d_internal.notifyRestart();
    }

    /// Preprocess assert
    pub fn ppAssert(&self, tin: &TrustNode, outSubstitutions: &TrustSubstitutionMap) -> bool {
        self.d_internal.ppAssert(tin, outSubstitutions)
    }

    /// Preprocess static learn
    pub fn ppStaticLearn(&self, in_: &TNode, learned: &mut Vec<TrustNode>) {
        self.d_internal.ppStaticLearn(in_, learned);
    }

    pub fn getEqualityStatus(&self, a: &TNode, b: &TNode) -> EqualityStatus {
        self.d_internal.getEqualityStatus(a, b)
    }

    /// Called when n is notified as being a shared term with TheoryArith.
    pub fn notifySharedTerm(&self, n: &TNode) {
        self.d_internal.notifySharedTerm(n);
    }

    /// Get candidate model value
    pub fn getCandidateModelValue(&self, var: &TNode) -> Node {
        self.d_internal.getCandidateModelValue(var)
    }

    /// Do entailment check
    pub fn entailmentCheck(&self, lit: &TNode) -> (bool, Node) {
        self.d_internal.entailmentCheck(lit)
    }

    //--------------------------------- standard check
    /// Pre-check, called before the fact queue of the theory is processed.
    pub fn preCheck(&self, newFacts: bool) -> bool {
        self.d_internal.preCheck(newFacts)
    }

    /// Pre-notify fact.
    pub fn preNotifyFact(&self, fact: &TNode) {
        self.d_internal.preNotifyFact(fact);
    }

    /// Post-check, called after the fact queue of the theory is processed.
    /// Returns true if a conflict or lemma was emitted.
    pub fn postCheck(&self, level: Effort) -> bool {
        self.d_internal.postCheck(level)
    }
    //--------------------------------- end standard check

    /// Found non-linear? This returns true if this solver ever encountered
    /// any non-linear terms that were unhandled. Note that this class is not
    /// responsible for handling non-linear arithmetic. If the owner of this
    /// class does not handle non-linear arithmetic in another way, then
    /// setModelUnsound should be called on the output channel of
    /// TheoryArith.
    pub fn foundNonlinear(&self) -> bool {
        self.d_internal.foundNonlinear()
    }

    /// get the congruence manager, if we are using one
    pub fn getCongruenceManager(&self) -> Option<Rc<ArithCongruenceManager>> {
        self.d_internal.getCongruenceManager()
    }

    //======================
    pub fn outputTrustedLemma(&self, lemma: &TrustNode, id: InferenceId) -> bool {
        self.d_im.get().trustedLemma(lemma, id, None)
    }

    pub fn outputTrustedConflict(&self, conf: &TrustNode, id: InferenceId) {
        self.d_im.get().trustedConflict(conf, id);
    }

    pub fn outputPropagate(&self, lit: &TNode) {
        self.d_im.get().propagateLit(lit);
    }

    pub fn spendResource(&self, r: Resource) {
        self.d_im.get().spendResource(r);
    }
}
