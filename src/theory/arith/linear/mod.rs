//! cvc5's `src/theory/arith/linear/`, and its namespace
//! `cvc5::internal::theory::arith::linear`.
//!
//! The port is under way: callbacks, congruence_manager, constraint,
//! constraint_forward, dual_simplex, error_set, linear_equality,
//! partial_model and simplex are written, but depend on
//! theory_arith_private, through the callbacks, and join the build with it.

pub mod arith_static_learner;
pub mod arithvar;
pub mod arithvar_node_map;
pub mod bound_counts;
pub mod dio_solver;
pub mod matrix;
pub mod normal_form;
pub mod tableau;
