//! Port of src/theory/type_enumerator.h.
//!
//! Enumerators for types.
//!
//! Not yet ported: the enumerators. `TypeEnumeratorInterface` is an abstract
//! class with virtual methods, `TypeEnumeratorBase<T>` a template over its
//! subclasses, and each theory's enumerator (theory/*/type_enumerator.h) a
//! subclass; they wait for the decision on inheritance and virtual methods
//! (docs/porting.md, "Not yet decided"). Until then, `TypeEnumerator` has
//! only the constructor and `operator*` that expr/type_properties and
//! `NodeManager::mkGroundValue` call, and its constructor stops with
//! `Unimplemented!`.

use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;
use crate::{Unimplemented, Unreachable};

/// Type enumerator class.
/// Enumerates values for a type. Uses a pimpl to hide the actual
/// implementation of the type enumerator.
pub struct TypeEnumerator {
    /// eikon: cvc5's `std::unique_ptr<TypeEnumeratorInterface> d_te`, which
    /// waits (above).
    _d_te: (),
}

impl TypeEnumerator {
    pub fn new(r#type: &TypeNode) -> TypeEnumerator {
        let _ = r#type;
        Unimplemented!(
            "TypeEnumerator waits for the decision on inheritance and virtual methods (docs/porting.md)"
        )
    }

    pub fn star(&self) -> Node {
        Unreachable!()
    }
}
