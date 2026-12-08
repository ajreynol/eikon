//! cvc5's `src/theory/builtin/`, and its namespace
//! `cvc5::internal::theory::builtin`.

pub mod abstract_type;
pub mod generic_op;
pub mod theory_builtin_type_rules;

pub use self::theory_builtin_type_rules::*;
