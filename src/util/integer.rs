//! Port of src/util/integer.h.in, which chooses the implementation of
//! `Integer`. cvc5's safe build uses GMP's ([`super::integer_gmp_imp`]), the one
//! eikon has.

pub use super::integer_gmp_imp::*;
