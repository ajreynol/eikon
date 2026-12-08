//! Port of src/util/bool.h.
//!
//! A hash function for Boolean.

/// `struct BoolHashFunction`
pub struct BoolHashFunction;

impl BoolHashFunction {
    /// It takes its argument by reference, as every hash function in eikon
    /// does; C++ takes it by value.
    pub fn hash(b: &bool) -> usize {
        *b as usize
    }
}
