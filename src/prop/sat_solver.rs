//! Port of src/prop/sat_solver.h.
//!
//! eikon: `getDecisions` and `getOrderHeap` are left out. Only
//! `PropEngine::getPropDecisions` and `getPropOrderHeap` call them, which only
//! the partition generator calls, and its option (`--compute-partitions`) is
//! expert. The overloads of `solve` are told apart by a suffix
//! (docs/porting.md, "Where Rust forces a difference"), and so is
//! CDCLTSatSolver's `initialize`. The private methods that only the
//! SatSolverFactory calls are public, as a trait's are.

use std::rc::Rc;

use crate::proof::clause_id::ClauseId;
use crate::proof::proof_node::Pf;
use crate::prop::prop_proof_manager::PropPfManager;
use crate::prop::sat_solver_types::{SatClause, SatLiteral, SatValue, SatVariable};
use crate::prop::theory_proxy::TheoryProxy;

pub trait SatSolver {
    /// Add clause to SAT solver.
    /// @param clause    The clause to add.
    /// @param removable True to indicate that this clause is not irredundant.
    fn addClause(&self, clause: &SatClause, removable: bool) -> ClauseId;

    /// Create a new boolean variable in the solver.
    /// @param isTheoryAtom is this a theory atom that needs to be asserted to
    /// theory
    /// @param canErase whether the sat solver can safely eliminate this
    /// variable
    fn newVar(&self, isTheoryAtom: bool, canErase: bool) -> SatVariable;

    /// Create a new (or return an existing) boolean variable representing the
    /// constant `true`.
    /// @return The variable representing true.
    fn trueVar(&self) -> SatVariable;

    /// Create a new (or return an existing) boolean variable representing the
    /// constant false.
    /// @return The variable representing false.
    fn falseVar(&self) -> SatVariable;

    /// Check the satisfiability of the added clauses
    fn solve(&self) -> SatValue;

    /// Check the satisfiability of the added clauses
    fn solve_resource(&self, resource: &mut u64) -> SatValue;

    /// Check satisfiability under assumptions
    fn solve_assumptions(&self, assumptions: &[SatLiteral]) -> SatValue;

    /// Tell SAT solver to only do propagation on next solve().
    ///
    /// @return true if feature is supported, otherwise false.
    fn setPropagateOnly(&self) -> bool {
        false
    }

    /// Interrupt the solver
    fn interrupt(&self);

    /// Call value() during the search.
    fn value(&self, l: SatLiteral) -> SatValue;

    /// Call modelValue() when the search is done.
    fn modelValue(&self, l: SatLiteral) -> SatValue;

    /// Check if the solver is in an inconsistent state
    fn ok(&self) -> bool;

    /// Get list of unsatisfiable assumptions.
    ///
    /// The returned assumptions are a subset of the assumptions provided to
    /// the solve method.
    /// Can only be called if satisfiability check under assumptions was used
    /// and if it returned SAT_VALUE_FALSE.
    fn getUnsatAssumptions(&self, unsat_assumptions: &mut Vec<SatLiteral>);

    /// Is called by the SatSolverFactory right after construction.
    fn initialize(&self);
}

pub trait CDCLTSatSolver: SatSolver {
    fn attachProofManager(&self, ppm: &Rc<PropPfManager>);

    /// Get the current assertion level
    fn getAssertionLevel(&self) -> u32;

    fn push(&self);

    fn pop(&self);

    /// Reset the decisions in the DPLL(T) SAT solver at the current assertion
    /// level.
    fn resetTrail(&self);

    /// Configure the preferred phase for a decision literal.
    ///
    /// @note This phase is always enforced when the SAT solver decides to
    ///       make a decision on this variable on its own. If a decision is
    ///       injected into the SAT solver via
    ///       TheoryProxy::getNextDecisionRequest(), the preferred phase will
    ///       only be considered if the decision was derived by the decision
    ///       engine. It will be ignored if the decision was derived from a
    ///       theory (the phase enforced by the theory overrides the preferred
    ///       phase).
    ///
    /// @param lit The literal.
    fn preferPhase(&self, lit: SatLiteral);

    fn isDecision(&self, decn: SatVariable) -> bool;

    /// Return whether variable has a fixed assignment.
    fn isFixed(&self, var: SatVariable) -> bool;

    /// Get proof, which is used if option prop-proof-mode is PROOF.
    /// @return a complete proof computed by this SAT solver.
    fn getProof(&self) -> Option<Pf>;

    /// Used instead of initialize() to initializes the solver to act as
    /// CDCLT solver. To be called by SatSolverFactory.
    fn initialize_proxy(&self, theoryProxy: &Rc<TheoryProxy>);
}
