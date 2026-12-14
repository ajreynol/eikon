//! Port of src/prop/minisat. The core searches Boolean clauses with user
//! scopes and theory callbacks, and sat_proof_manager tracks its proofs.

pub mod core;
pub mod minisat;
pub mod mtl;
pub mod sat_proof_manager;
pub mod simp;
