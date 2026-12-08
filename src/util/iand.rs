//! Port of src/util/iand.h.
//!
//! The integer AND operator.

use std::fmt;

/// `struct IntAnd`
///
/// cvc5 defines no `operator==` for it, so `==` compares the values of
/// `operator uint32_t()`, which is the derived `PartialEq`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct IntAnd {
    pub d_size: u32,
}

impl IntAnd {
    pub fn new(size: u32) -> Self {
        IntAnd { d_size: size }
    }
}

impl From<IntAnd> for u32 {
    /// `operator uint32_t() const`
    fn from(x: IntAnd) -> u32 {
        x.d_size
    }
}

/* -----------------------------------------------------------------------
 * Output stream
 * ----------------------------------------------------------------------- */

impl fmt::Display for IntAnd {
    /// `std::ostream& operator<<(std::ostream& os, const IntAnd& ia)`
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "(_ iand {})", self.d_size)
    }
}
