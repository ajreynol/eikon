//! Port of src/prop/minisat. The core implements Boolean propagation, decision
//! selection and conflict learning. Theory callbacks and the search loop are pending.

pub mod core;
pub mod minisat;
pub mod mtl;
