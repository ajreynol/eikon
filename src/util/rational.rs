//! Port of src/util/rational.h.in, which chooses the implementation of
//! `Rational`. cvc5's safe build uses GMP's ([`super::rational_gmp_imp`]), the
//! one eikon has.

pub use super::rational_gmp_imp::*;
