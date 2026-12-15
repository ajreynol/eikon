//! cvc5's `src/theory/quantifiers/ieval/`.
//!
//! free_var_info.{h,cpp} is left out: its list of quantified formulas is
//! read only when an evaluator tracks the quantified formulas that are fully
//! assigned, which no evaluator does (inst_evaluator.rs).

pub mod inst_evaluator;
pub mod inst_evaluator_manager;
pub mod pattern_term_info;
pub mod quant_info;
pub mod state;
pub mod term_evaluator;
