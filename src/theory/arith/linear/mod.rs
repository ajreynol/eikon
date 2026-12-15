//! cvc5's `src/theory/arith/linear/`, and its namespace
//! `cvc5::internal::theory::arith::linear`.
//!
//! Not ported, as safe mode never runs them (docs/porting.md, "Safe mode
//! decides the scope"): `fc_simplex`, `soi_simplex`,
//! `attempt_solution_simplex`, `approx_simplex`, `simplex_update` and
//! `tableau_sizes`.

pub mod arith_static_learner;
pub mod arithvar;
pub mod arithvar_node_map;
pub mod bound_counts;
pub mod callbacks;
pub mod congruence_manager;
pub mod constraint;
pub mod constraint_forward;
pub mod dio_solver;
pub mod dual_simplex;
pub mod error_set;
pub mod infer_bounds;
pub mod linear_equality;
pub mod linear_solver;
pub mod matrix;
pub mod normal_form;
pub mod partial_model;
pub mod simplex;
pub mod tableau;
pub mod theory_arith_private;
