//! Partial port of src/prop/minisat/minisat.{h,cpp}. The adapter exposes
//! Boolean search, assumptions, models and propagated values. The SimpSolver
//! preprocessing pass and CDCL(T) await their ports.

use std::cell::RefCell;

use crate::proof::clause_id::{ClauseId, ClauseIdError, ClauseIdUndef};
use crate::prop::minisat::core::solver::Solver;
use crate::prop::minisat::core::solver_types::{Lit, Var, l_True, l_Undef, lbool, mkLit};
use crate::prop::sat_solver::SatSolver;
use crate::prop::sat_solver_types::{
    SAT_VALUE_FALSE, SAT_VALUE_TRUE, SAT_VALUE_UNKNOWN, SatClause, SatLiteral, SatValue,
    SatVariable,
};

#[derive(Default)]
pub struct MinisatSatSolver {
    d_minisat: RefCell<Solver>,
}

impl MinisatSatSolver {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn newIncremental() -> Self {
        Self {
            d_minisat: RefCell::new(Solver::withIncremental(true)),
        }
    }

    pub fn getAssertionLevel(&self) -> u32 {
        self.d_minisat.borrow().getAssertionLevel() as u32
    }

    /// Push the SAT assertion scope. The caller also pushes the user context
    /// used by its CNF stream.
    pub fn push(&self) {
        self.d_minisat.borrow_mut().push();
    }

    /// Pop the SAT assertion scope before the caller pops the CNF user context.
    pub fn pop(&self) {
        self.d_minisat.borrow_mut().pop();
    }

    fn toMinisatLit(lit: SatLiteral) -> Lit {
        let var =
            Var::try_from(lit.getSatVariable()).expect("MiniSat requires an allocated variable");
        assert!(var <= Var::MAX / 2, "MiniSat literal space exhausted");
        mkLit(var, lit.isNegated())
    }

    pub fn ok(&self) -> bool {
        self.d_minisat.borrow().ok()
    }

    pub fn value(&self, lit: SatLiteral) -> SatValue {
        Self::toSatLiteralValue(self.d_minisat.borrow().value(Self::toMinisatLit(lit)))
    }

    /// Check the Boolean database. Results stay at the SAT backend boundary.
    pub fn solve(&self) -> SatValue {
        Self::toSatLiteralValue(self.d_minisat.borrow_mut().solve(&[]))
    }

    pub fn solveWithAssumptions(&self, assumptions: &[SatLiteral]) -> SatValue {
        let lits: Vec<_> = assumptions
            .iter()
            .copied()
            .map(Self::toMinisatLit)
            .collect();
        Self::toSatLiteralValue(self.d_minisat.borrow_mut().solve(&lits))
    }

    pub fn getUnsatAssumptions(&self) -> Vec<SatLiteral> {
        self.d_minisat
            .borrow()
            .assumptionConflict()
            .iter()
            .map(|&p| {
                let assumption = !p;
                SatLiteral::new(assumption.var() as SatVariable, assumption.sign())
            })
            .collect()
    }

    pub fn modelValue(&self, lit: SatLiteral) -> SatValue {
        Self::toSatLiteralValue(self.d_minisat.borrow().modelValue(Self::toMinisatLit(lit)))
    }

    fn toSatLiteralValue(value: lbool) -> SatValue {
        if value == l_True {
            SAT_VALUE_TRUE
        } else if value == l_Undef {
            SAT_VALUE_UNKNOWN
        } else {
            SAT_VALUE_FALSE
        }
    }
}

impl SatSolver for MinisatSatSolver {
    fn addClause(&self, clause: &SatClause, removable: bool) -> ClauseId {
        let mut solver = self.d_minisat.borrow_mut();
        if !solver.ok() {
            return ClauseIdUndef;
        }
        let mut lits: Vec<_> = clause.iter().copied().map(Self::toMinisatLit).collect();
        // The pinned MiniSat leaves its initial clause ID in place except
        // for no-op insertions.
        let mut id = ClauseIdError;
        solver.addClause_(&mut lits, removable, &mut id);
        id
    }

    fn newVar(&self, isTheoryAtom: bool, _canErase: bool) -> SatVariable {
        assert!(
            !isTheoryAtom,
            "theory atoms require the MiniSat theory proxy"
        );
        self.d_minisat.borrow_mut().newVar() as SatVariable
    }

    fn trueVar(&self) -> SatVariable {
        self.d_minisat.borrow().trueVar() as SatVariable
    }

    fn falseVar(&self) -> SatVariable {
        self.d_minisat.borrow().falseVar() as SatVariable
    }
}
