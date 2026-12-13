//! Port of src/prop/registrar.h.

use crate::Node;

/// Preregister terms when their SAT literals are allocated.
pub trait Registrar {
    fn notifySatLiteral(&self, n: &Node);
}

pub struct NullRegistrar;

impl Registrar for NullRegistrar {
    fn notifySatLiteral(&self, _n: &Node) {}
}
