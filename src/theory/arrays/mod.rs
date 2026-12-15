//! cvc5's `src/theory/arrays/`, and its namespace
//! `cvc5::internal::theory::arrays`.

pub mod array_info;
pub mod inference_manager;
pub mod proof_checker;
pub mod skolem_cache;
pub mod theory_arrays;
pub mod theory_arrays_rewriter;
pub mod theory_arrays_type_rules;
pub mod type_enumerator;

pub use self::theory_arrays_rewriter::*;
pub use self::theory_arrays_type_rules::*;
pub use self::type_enumerator::*;
