//! Port of src/util/divisible.{h,cpp}.
//!
//! Divisibility-by-k predicate.

use std::fmt;

use crate::Assert;
use crate::util::integer::Integer;

/// The structure representing the divisibility-by-k predicate.
///
/// `operator==` and `operator!=` compare `k`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Divisible {
    /// `const Integer k`; Rust has no `const` fields.
    pub k: Integer,
}

impl Divisible {
    /// `Divisible(const Integer& n)`
    pub fn new(n: &Integer) -> Self {
        Assert!(
            *n > 0,
            "Divisible predicate must be constructed over positive N"
        );
        Divisible { k: n.clone() }
    }
}

/// Hash function for the Divisible objects.
pub struct DivisibleHashFunction;

impl DivisibleHashFunction {
    pub fn hash(d: &Divisible) -> usize {
        d.k.hash()
    }
}

impl fmt::Display for Divisible {
    /// `std::ostream& operator<<(std::ostream& os, const Divisible& d)`
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "divisible-by-{}", self.k)
    }
}
