//! Port of src/api/cpp/cvc5_skolem_id.cpp.
//!
//! The functions that include/cvc5/cvc5_skolem_id.h declares for C++.
//!
//! eikon: `std::to_string(id)` is `id.to_string()`, which Rust derives from
//! `Display`; `operator<<` writes `toString(id)` (printer/enum_to_string),
//! which is what cvc5's `std::to_string` returns.

use std::fmt;

use crate::include::cvc5::cvc5_skolem_id::{SkolemId, SkolemIdHashFunction};

impl fmt::Display for SkolemId {
    /// `std::ostream& operator<<(std::ostream& out, SkolemId id)`
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(self.toString())
    }
}

impl SkolemIdHashFunction {
    /// Hashes a SkolemId to a size_t.
    pub fn hash(id: &SkolemId) -> usize {
        *id as usize
    }
}
