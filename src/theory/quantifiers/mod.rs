//! cvc5's `src/theory/quantifiers/`, and its namespace
//! `cvc5::internal::theory::quantifiers`.

pub mod fmf;
pub mod inst_strategy_pool;
pub mod theory_quantifiers_type_rules;

pub use self::inst_strategy_pool::*;
pub use self::theory_quantifiers_type_rules::*;
