//! cvc5's `src/theory/`, and its namespace `cvc5::internal::theory`.

pub mod builtin;
pub mod datatypes;
pub mod theory_id;

pub use self::theory_id::*;

// Declared in expr/kind.h, in namespace theory.
pub use crate::expr::kind::{kindToTheoryId, typeConstantToTheoryId};
