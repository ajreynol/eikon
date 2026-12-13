//! Port of src/prop/minisat. The core implements Boolean propagation and the
//! decision trail. Conflict analysis, theory callbacks and search are pending.

pub mod core;
pub mod minisat;
pub mod mtl;
