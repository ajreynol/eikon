//! cvc5's `src/theory/arith/nl/ext/`, and its namespace
//! `cvc5::internal::theory::arith::nl`: the checks of the nonlinear
//! extension's incremental linearization.
//!
//! Not ported: `split_zero_check`, which only the expert
//! `--nl-ext-split-zero` runs (theory/arith/nl/mod.rs).

pub mod arith_nl_compare_proof_gen;
pub mod constraint;
pub mod ext_state;
pub mod factoring_check;
pub mod flatten_monomial_check;
pub mod monomial;
pub mod monomial_bounds_check;
pub mod monomial_check;
pub mod proof_checker;
pub mod tangent_plane_check;
