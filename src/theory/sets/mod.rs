//! cvc5's `src/theory/sets/`, and its namespace
//! `cvc5::internal::theory::sets`.

pub mod infer_proof_cons;
pub mod inference_manager;
pub mod normal_form;
pub mod proof_checker;
pub mod set_reduction;
pub mod skolem_cache;
pub mod solver_state;
pub mod strategy;
pub mod term_registry;
pub mod theory_sets;
pub mod theory_sets_private;
pub mod theory_sets_rewriter;
pub mod theory_sets_type_enumerator;
pub mod theory_sets_type_rules;

pub use self::normal_form::*;
pub use self::theory_sets_type_enumerator::*;
pub use self::theory_sets_type_rules::*;
