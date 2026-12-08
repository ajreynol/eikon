//! Port of src/util/regexp.{h,cpp}.
//!
//! Data structures for regular expression operators.

use std::fmt;

/// `struct RegExpRepeat`
///
/// `operator==` compares the amounts.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RegExpRepeat {
    /// The amount of repetitions of the regular expression
    pub d_repeatAmount: u32,
}

impl RegExpRepeat {
    pub fn new(repeatAmount: u32) -> Self {
        RegExpRepeat {
            d_repeatAmount: repeatAmount,
        }
    }
}

/// `struct RegExpLoop`
///
/// `operator==` compares both bounds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RegExpLoop {
    /// The minimum number of repetitions of the regular expression
    pub d_loopMinOcc: u32,
    /// The maximum number of repetitions of the regular expression
    pub d_loopMaxOcc: u32,
}

impl RegExpLoop {
    pub fn new(l: u32, h: u32) -> Self {
        RegExpLoop {
            d_loopMinOcc: l,
            d_loopMaxOcc: h,
        }
    }
}

/* -----------------------------------------------------------------------
 * Hash Function structs
 * ----------------------------------------------------------------------- */

/// Hash function for the RegExpRepeat constants.
pub struct RegExpRepeatHashFunction;

impl RegExpRepeatHashFunction {
    pub fn hash(r: &RegExpRepeat) -> usize {
        r.d_repeatAmount as usize
    }
}

/// Hash function for the RegExpLoop objects.
pub struct RegExpLoopHashFunction;

impl RegExpLoopHashFunction {
    pub fn hash(r: &RegExpLoop) -> usize {
        // A sum of two 32-bit unsigned integers, which wraps before it is
        // widened to size_t.
        r.d_loopMinOcc.wrapping_add(r.d_loopMaxOcc) as usize
    }
}

/* -----------------------------------------------------------------------
 * Output stream
 * ----------------------------------------------------------------------- */

impl fmt::Display for RegExpRepeat {
    /// `std::ostream& operator<<(std::ostream& os, const RegExpRepeat& bv)`
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.d_repeatAmount)
    }
}

impl fmt::Display for RegExpLoop {
    /// `std::ostream& operator<<(std::ostream& os, const RegExpLoop& bv)`
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}..{}]", self.d_loopMinOcc, self.d_loopMaxOcc)
    }
}
