//! src/smt.

pub mod assertions;
pub mod env;
pub mod env_obj;
pub mod expand_definitions;
pub mod illegal_checker;
pub mod logic_exception;
pub mod model;
pub mod preprocess_proof_generator;
pub mod preprocessor;
pub mod print_benchmark;
pub mod process_assertions;
pub mod set_defaults;
pub mod smt_mode;
pub mod solver_engine_stats;
pub mod term_formula_removal;
pub mod witness_form;
