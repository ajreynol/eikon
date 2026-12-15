//! cvc5's `src/theory/arith/nl/`, and its namespace
//! `cvc5::internal::theory::arith::nl`: the nonlinear extension of
//! arithmetic.
//!
//! Not ported, as safe mode never runs them (docs/porting.md, "Safe mode
//! decides the scope"): the coverings solver (`coverings/`,
//! `coverings_solver`, `poly_conversion`, and `equality_substitution`, which
//! only it uses; `--nl-cov` is off in safe mode and needs libpoly), the
//! split-zero check (`ext/split_zero_check`; `--nl-ext-split-zero` is expert
//! and off), the interval constraint propagation (`icp/`; `--nl-icp` is
//! expert and off), the transcendental solver (`transcendental/`), and the
//! solvers of `iand`, `piand` and `int.pow2` (`iand_solver`, `iand_utils`,
//! `piand_solver`, `pow2_solver`, `pow2_proof_checker`): safe mode excludes
//! transcendental functions and `iand`, and turns `--arith-exp` off, so no
//! term of their kinds reaches arithmetic (`int.pow2` is refused when it is
//! registered, theory_arith.rs).

pub mod ext;
pub mod ext_theory_callback;
pub mod nl_lemma_utils;
pub mod nl_model;
pub mod nonlinear_extension;
pub mod stats;
pub mod strategy;
