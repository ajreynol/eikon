//! Port of src/util/floatingpoint.{h,cpp}, so far only the printing of
//! `FloatingPointSize` (util/floatingpoint_size.h), which the payload of
//! `FLOATINGPOINT_TYPE` needs.
//!
//! Not ported yet: `FloatingPoint`, `FloatingPointConvertSort` and the other
//! payloads of the floating-point kinds, which rest on symfpu.

use std::fmt;

use crate::util::floatingpoint_size::FloatingPointSize;

impl fmt::Display for FloatingPointSize {
    /// Output stream operator overloading for floating-point formats.
    ///
    /// `std::ostream& operator<<(std::ostream& os, const FloatingPointSize& fps)`
    fn fmt(&self, os: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            os,
            "(_ FloatingPoint {} {})",
            self.exponentWidth(),
            self.significandWidth()
        )
    }
}
