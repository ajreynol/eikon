//! Port of src/util/indexed_root_predicate.h.
//!
//! Utils for indexed root predicates.

use std::fmt;

/// The structure representing the index of a root predicate.
/// An indexed root predicate has the form
///   IRP_k(x ~ 0, p)
/// where k is a positive integer (d_index), x is a real variable,
/// ~ an arithmetic relation symbol and p a (possibly multivariate polynomial).
/// The evaluation of the predicate is obtained by comparing the k'th root of p
/// (as polynomial in x) to the value of x according to the relation symbol ~.
/// Note that p may be multivariate: in this case we can only evaluate with
/// respect to a (partial) variable assignment, that (at least) contains values
/// for all variables from p except x.
///
/// Some examples:
///  IRP_1(x > 0, x)  <=>  x > 0
///  IRP_1(x < 0, x*x-1)  <=>  x < -1
///  IRP_2(x < 0, x*x-1)  <=>  x < 1
///  IRP_1(x = 0, x*x-2)  <=>  x = -sqrt(2)
///  IRP_1(x = 0, x*x-y), y=3  <=>  x = -sqrt(3)
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct IndexedRootPredicate {
    /// The index of the root
    pub d_index: u64,
}

impl IndexedRootPredicate {
    /// `IndexedRootPredicate(unsigned index)`
    pub fn new(index: u32) -> Self {
        IndexedRootPredicate {
            d_index: index as u64,
        }
    }
}

impl fmt::Display for IndexedRootPredicate {
    /// `std::ostream& operator<<(std::ostream& os, const IndexedRootPredicate& irp)`
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "k={}", self.d_index)
    }
}

/// `struct IndexedRootPredicateHashFunction`
pub struct IndexedRootPredicateHashFunction;

impl IndexedRootPredicateHashFunction {
    pub fn hash(irp: &IndexedRootPredicate) -> usize {
        irp.d_index as usize
    }
}
