//! Port of src/theory/bv/bv_solver.h.
//!
//! Bit-vector solver interface.
//!
//! Describes the interface for the internal bit-vector solver of TheoryBV.
//! The class is the trait `BVSolver`, its members are `BVSolver_data`
//! (docs/porting.md, "Inheritance and virtual methods"). Its only solver in
//! safe mode is `BVSolverBitblastInternal`: `BVSolverBitblast` is left out,
//! as safe mode always sets `--bv-solver=bitblast-internal` and refuses the
//! option (theory/bv/theory_bv).

use std::collections::BTreeSet;
use std::rc::{Rc, Weak};

use crate::Unimplemented;
use crate::expr::node::{Node, TNode};
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::ee_setup_info::EeSetupInfo;
use crate::theory::theory::Effort;
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::theory::theory_model::TheoryModel;
use crate::theory::theory_state::TheoryState;
use crate::theory::valuation::EqualityStatus;

/// The data members of `BVSolver`.
pub struct BVSolver_data {
    pub base: EnvObj,
    pub d_state: Weak<dyn TheoryState>,
    pub d_im: Weak<dyn TheoryInferenceManager>,
}

impl BVSolver_data {
    pub fn new(
        env: &Rc<Env>,
        state: &Weak<dyn TheoryState>,
        inferMgr: &Weak<dyn TheoryInferenceManager>,
    ) -> Self {
        Self {
            base: EnvObj::new(env),
            d_state: state.clone(),
            d_im: inferMgr.clone(),
        }
    }
}

pub trait BVSolver {
    fn BVSolver_data(&self) -> &BVSolver_data;

    /// Returns true if we need an equality engine. If so, we initialize the
    /// information regarding how it should be setup. For details, see the
    /// documentation in Theory::needsEqualityEngine.
    fn needsEqualityEngine(&self, _esi: &mut EeSetupInfo) -> bool {
        false
    }

    fn finishInit(&self) {}

    fn preRegisterTerm(&self, n: &TNode);

    /// Forwarded from TheoryBV::preCheck().
    fn preCheck(&self, _level: Effort) -> bool {
        false
    }

    /// Forwarded from TheoryBV::postCheck().
    fn postCheck(&self, _level: Effort) {}

    /// Forwarded from TheoryBV:preNotifyFact().
    fn preNotifyFact(
        &self,
        _atom: &TNode,
        _pol: bool,
        _fact: &TNode,
        _isPrereg: bool,
        _isInternal: bool,
    ) -> bool {
        false
    }

    /// Forwarded from TheoryBV::notifyFact().
    fn notifyFact(&self, _atom: &TNode, _pol: bool, _fact: &TNode, _isInternal: bool) {}

    fn needsCheckLastEffort(&self) -> bool {
        false
    }

    fn propagate(&self, _e: Effort) {}

    fn explain(&self, _n: &TNode) -> TrustNode {
        Unimplemented!(
            "BVSolver propagated a node but doesn't implement the BVSolver::explain() interface!"
        );
    }

    /// Additionally collect terms relevant for collecting model values.
    fn computeRelevantTerms(&self, _termSet: &mut BTreeSet<Node>) {}

    /// Collect model values in m based on the relevant terms given by
    /// termSet
    fn collectModelValues(&self, m: &dyn TheoryModel, termSet: &BTreeSet<Node>) -> bool;

    fn identify(&self) -> String;

    fn ppRewrite(&self, _t: &TNode) -> TrustNode {
        TrustNode::null()
    }

    fn ppStaticLearn(&self, _in: &TNode, _learned: &mut Vec<TrustNode>) {}

    fn presolve(&self) {}

    fn notifySharedTerm(&self, _t: &TNode) {}

    fn getEqualityStatus(&self, _a: &TNode, _b: &TNode) -> EqualityStatus {
        EqualityStatus::EQUALITY_UNKNOWN
    }

    /// Get the current value of `node`.
    ///
    /// The `initialize` flag indicates whether bits should be
    /// zero-initialized if they don't have a value yet.
    fn getValue(&self, _node: &TNode, _initialize: bool) -> Node {
        Node::null()
    }

    /// @return True if current model is consistent.
    /// @note Can only ever be inconsistent in the case of abstraction.
    fn isModelConsistent(&self) -> bool {
        true
    }
}
