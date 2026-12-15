//! cvc5's `src/theory/bv/bitblast/`.
//!
//! The node bit-blaster that `--bv-solver=bitblast-internal`, the only BV
//! solver safe mode allows, uses, with its proof wrapper and proof
//! generator: all of cvc5's directory.

pub mod bitblast_proof_generator;
pub mod bitblast_strategies_template;
pub mod bitblast_utils;
pub mod bitblaster;
pub mod node_bitblaster;
pub mod proof_bitblaster;
