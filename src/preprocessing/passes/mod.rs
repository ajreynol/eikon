//! cvc5's `src/preprocessing/passes/`, and its namespace
//! `cvc5::internal::preprocessing::passes`.

pub mod ackermann;
pub mod apply_substs;
pub mod bv_eager_atoms;
pub mod non_clausal_simp;
pub mod normalize;
pub mod quantifiers_preprocess;
pub mod real_to_int;
pub mod rewrite;
pub mod static_learning;
pub mod static_rewrite;
pub mod synth_rew_rules;
pub mod theory_preprocess;
pub mod unconstrained_simplifier;
