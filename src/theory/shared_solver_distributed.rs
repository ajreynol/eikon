//! Port of src/theory/shared_solver_distributed.{h,cpp}.

use std::rc::Rc;

use crate::expr::kind::Kind;
use crate::expr::node::TNode;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::theory::ee_setup_info::EeSetupInfo;
use crate::theory::shared_solver::{SharedSolver, SharedSolver_data};
use crate::theory::theory::Theory;
use crate::theory::theory_engine::TheoryEngine;
use crate::theory::theory_id::{THEORY_BUILTIN, TheoryId};
use crate::theory::uf::equality_engine::EqualityEngine;
use crate::theory::valuation::EqualityStatus;

/// The shared solver in the distributed architecture. This class uses the
/// SharedTermsDatabase for implementing the core methods of a shared solver.
pub struct SharedSolverDistributed {
    base: SharedSolver_data,
}

impl SharedSolverDistributed {
    pub fn new(env: &Rc<Env>, te: &Rc<dyn TheoryEngine>) -> Self {
        Self {
            base: SharedSolver_data::new(env, te),
        }
    }
}

impl SharedSolver for SharedSolverDistributed {
    fn SharedSolver_data(&self) -> &SharedSolver_data {
        &self.base
    }

    //------------------------------------- initialization
    /// Returns true if we need an equality engine, this has the same contract
    /// as Theory::needsEqualityEngine.
    fn needsEqualityEngine(&self, esi: &mut EeSetupInfo) -> bool {
        self.base.d_sharedTerms.needsEqualityEngine(esi)
    }

    /// Set equality engine in the shared terms database
    fn setEqualityEngine(&self, ee: &Rc<EqualityEngine>) {
        self.base.d_sharedTerms.setEqualityEngine(ee);
    }
    //------------------------------------- end initialization

    /// If t is an equality, add it as one that may be propagated
    fn preRegisterSharedInternal(&self, t: &TNode) {
        if t.getKind() == Kind::EQUAL {
            // When sharing is enabled, we propagate from the shared terms manager also
            self.base.d_sharedTerms.addEqualityToPropagate(t);
        }
    }

    /// Get equality status based on the equality engine of shared terms database
    fn getEqualityStatus(&self, a: &TNode, b: &TNode) -> EqualityStatus {
        let sharedTerms = &self.base.d_sharedTerms;
        // if we're using a shared terms database, ask its status if a and b are
        // shared.
        if sharedTerms.isShared(a) && sharedTerms.isShared(b) {
            if sharedTerms.areEqual(a, b) {
                return EqualityStatus::EQUALITY_TRUE_AND_PROPAGATED;
            } else if sharedTerms.areDisequal(a, b) {
                return EqualityStatus::EQUALITY_FALSE_AND_PROPAGATED;
            }
        }
        // otherwise, ask the theory, which may depend on the uninterpreted sort owner
        let tid = <dyn Theory>::theoryOf(
            &a.getType(None),
            Some(self.base.base.env().getUninterpretedSortOwner()),
        );
        self.base
            .te()
            .theoryOf_id(tid)
            .expect("a theory of the engine")
            .getEqualityStatus(a, b)
    }

    /// Explain literal that was propagated by a theory or using shared terms
    /// database
    fn explain(&self, literal: &TNode, id: TheoryId) -> TrustNode {
        if id == THEORY_BUILTIN {
            // explanation using the shared terms database
            self.base.d_sharedTerms.explain(literal)
        } else {
            // By default, we ask the individual theory for the explanation.
            // It is possible that a centralized approach could preempt this.
            self.base
                .te()
                .theoryOf_id(id)
                .expect("a theory of the engine")
                .explain(literal)
        }
    }

    /// Assert n to the shared terms database.
    fn assertShared(&self, n: &TNode, polarity: bool, reason: &TNode) {
        self.base.d_sharedTerms.assertShared(n, polarity, reason);
    }
}
