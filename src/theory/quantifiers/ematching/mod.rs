//! cvc5's `src/theory/quantifiers/ematching/`, and its namespace
//! `cvc5::internal::theory::quantifiers::inst`.
//!
//! eikon: `ho_trigger` (higher-order triggers) is not ported, since safe mode
//! refuses higher-order logic, nor is `var_match_generator`, which only
//! triggers purified by `--purify-triggers` (an expert option, false in safe
//! mode) make, nor `relational_match_generator`, which only relational
//! triggers make, which only `--relational-triggers` (expert) selects.

pub mod candidate_generator;
pub mod im_generator;
pub mod inst_match_generator;
pub mod inst_match_generator_multi;
pub mod inst_match_generator_multi_linear;
pub mod inst_match_generator_simple;
pub mod inst_strategy;
pub mod inst_strategy_e_matching;
pub mod inst_strategy_e_matching_user;
pub mod instantiation_engine;
pub mod pattern_term_selector;
pub mod trigger;
pub mod trigger_database;
pub mod trigger_term_info;
pub mod trigger_trie;
