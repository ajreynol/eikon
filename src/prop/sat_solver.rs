//! Port of src/prop/sat_solver.h. The clause and variable operations of
//! SatSolver are used by CnfStream. Search and CDCL(T) wait for the solvers.

use crate::proof::clause_id::ClauseId;
use crate::prop::sat_solver_types::{SatClause, SatVariable};

pub trait SatSolver {
    /// Add a clause. A removable clause need not be kept permanently.
    fn addClause(&self, clause: &SatClause, removable: bool) -> ClauseId;

    /// Allocate a Boolean variable, recording its theory and elimination flags.
    fn newVar(&self, isTheoryAtom: bool, canErase: bool) -> SatVariable;

    /// Create or return the variable representing true.
    fn trueVar(&self) -> SatVariable;

    /// Create or return the variable representing false.
    fn falseVar(&self) -> SatVariable;
}
