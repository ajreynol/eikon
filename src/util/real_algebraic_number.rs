//! Port of src/util/real_algebraic_number.h.in, which defines `CVC5_POLY_IMP`
//! when cvc5 is built with libpoly. cvc5's safe build is built without it, and
//! so is eikon: the implementation is [`super::real_algebraic_number_poly_imp`]
//! as compiled without `CVC5_POLY_IMP`.

pub use super::real_algebraic_number_poly_imp::*;
