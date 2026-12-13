//! Partial port of src/prop/minisat/minisat.{h,cpp}. The Boolean adapter
//! supports clauses, variables and propagated values at the root. Search,
//! simplification and CDCL(T) require the rest of MiniSat and TheoryProxy.

use std::cell::RefCell;

use crate::proof::clause_id::{ClauseId, ClauseIdError, ClauseIdUndef};
use crate::prop::minisat::core::solver::Solver;
use crate::prop::minisat::core::solver_types::{Lit, Var, l_True, l_Undef, mkLit};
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
        let value = self.d_minisat.borrow().value(Self::toMinisatLit(lit));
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
    fn addClause(&self, clause: &SatClause, _removable: bool) -> ClauseId {
        let mut solver = self.d_minisat.borrow_mut();
        if !solver.ok() {
            return ClauseIdUndef;
        }
        let mut lits: Vec<_> = clause.iter().copied().map(Self::toMinisatLit).collect();
        // At the root, accepted clauses are persistent. The pinned MiniSat
        // leaves its initial clause ID in place except for no-op insertions.
        let mut id = ClauseIdError;
        solver.addClause_(&mut lits, &mut id);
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
