//! Port of src/theory/theory_id.{h,cpp}.
//!
//! `TheoryId` is an unscoped C++ enum that cvc5 also uses as an integer (bit
//! sets, table indices, and `THEORY_NONE + n` for the modules of the theory
//! engine), so it is a newtype over that integer with its values as
//! module-level constants, rather than a Rust enum.

use std::fmt;

use crate::Assert;

/// IMPORTANT: The order of the theories is important. For example, strings
///            depends on arith, quantifiers needs to come as the very last.
///            Do not change this order.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct TheoryId(pub u32);

pub const THEORY_BUILTIN: TheoryId = TheoryId(0);
pub const THEORY_BOOL: TheoryId = TheoryId(1);
pub const THEORY_UF: TheoryId = TheoryId(2);
pub const THEORY_ARITH: TheoryId = TheoryId(3);
pub const THEORY_BV: TheoryId = TheoryId(4);
pub const THEORY_FF: TheoryId = TheoryId(5);
pub const THEORY_FP: TheoryId = TheoryId(6);
pub const THEORY_ARRAYS: TheoryId = TheoryId(7);
pub const THEORY_DATATYPES: TheoryId = TheoryId(8);
pub const THEORY_SEP: TheoryId = TheoryId(9);
pub const THEORY_SETS: TheoryId = TheoryId(10);
pub const THEORY_BAGS: TheoryId = TheoryId(11);
pub const THEORY_STRINGS: TheoryId = TheoryId(12);
pub const THEORY_QUANTIFIERS: TheoryId = TheoryId(13);
pub const THEORY_LAST: TheoryId = TheoryId(14);
// Note theory engine modules use theory identifiers THEORY_NONE + n for n>0
// for the purposes of identifying the source of lemmas.
pub const THEORY_NONE: TheoryId = TheoryId(15);

pub const THEORY_FIRST: TheoryId = TheoryId(0);
pub const THEORY_SAT_SOLVER: TheoryId = THEORY_LAST;

impl TheoryId {
    /// `TheoryId& operator++(TheoryId& id)`
    pub fn inc(&mut self) -> TheoryId {
        self.0 += 1;
        *self
    }
}

pub fn toString(theoryId: TheoryId) -> &'static str {
    match theoryId {
        THEORY_BUILTIN => "THEORY_BUILTIN",
        THEORY_BOOL => "THEORY_BOOL",
        THEORY_UF => "THEORY_UF",
        THEORY_ARITH => "THEORY_ARITH",
        THEORY_BV => "THEORY_BV",
        THEORY_FF => "THEORY_FF",
        THEORY_FP => "THEORY_FP",
        THEORY_ARRAYS => "THEORY_ARRAYS",
        THEORY_DATATYPES => "THEORY_DATATYPES",
        THEORY_SAT_SOLVER => "THEORY_SAT_SOLVER",
        THEORY_SEP => "THEORY_SEP",
        THEORY_SETS => "THEORY_SETS",
        THEORY_BAGS => "THEORY_BAGS",
        THEORY_STRINGS => "THEORY_STRINGS",
        THEORY_QUANTIFIERS => "THEORY_QUANTIFIERS",
        _ => "UNKNOWN_THEORY",
    }
}

impl fmt::Display for TheoryId {
    /// `std::ostream& operator<<(std::ostream& out, TheoryId theoryId)`
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(toString(*self))
    }
}

pub fn getStatsPrefix(theoryId: TheoryId) -> String {
    match theoryId {
        THEORY_BUILTIN => "theory::builtin::",
        THEORY_BOOL => "theory::bool::",
        THEORY_UF => "theory::uf::",
        THEORY_ARITH => "theory::arith::",
        THEORY_BV => "theory::bv::",
        THEORY_FF => "theory::ff::",
        THEORY_FP => "theory::fp::",
        THEORY_ARRAYS => "theory::arrays::",
        THEORY_DATATYPES => "theory::datatypes::",
        THEORY_SEP => "theory::sep::",
        THEORY_SETS => "theory::sets::",
        THEORY_BAGS => "theory::bags::",
        THEORY_STRINGS => "theory::strings::",
        THEORY_QUANTIFIERS => "theory::quantifiers::",
        _ => "unknown::",
    }
    .to_string()
}

/// A set of theories. Utilities for TheoryIdSet can be found below.
pub type TheoryIdSet = u32;

pub struct TheoryIdSetUtil;

impl TheoryIdSetUtil {
    /// A set of all theories
    pub const AllTheories: TheoryIdSet = (1 << THEORY_LAST.0) - 1;

    /// Pops a first theory off the set
    pub fn setPop(set: &mut TheoryIdSet) -> TheoryId {
        // Find First Set (bit), as ffs() does: 1 + the index of the least
        // significant set bit, or 0 if there is none.
        let i = if *set == 0 {
            0
        } else {
            set.trailing_zeros() + 1
        };
        if i == 0 {
            return THEORY_LAST;
        }
        let id = TheoryId(i - 1);
        *set = Self::setRemove(id, *set);
        id
    }

    /// Returns the size of a set of theories
    pub fn setSize(mut set: TheoryIdSet) -> usize {
        let mut count = 0;
        while Self::setPop(&mut set) != THEORY_LAST {
            count += 1;
        }
        count
    }

    /// Returns the index size of a set of theories
    pub fn setIndex(id: TheoryId, mut set: TheoryIdSet) -> usize {
        Assert!(Self::setContains(id, set));
        let mut count = 0;
        while Self::setPop(&mut set) != id {
            count += 1;
        }
        count
    }

    /// Add the theory to the set. If no set specified, just returns a
    /// singleton set (`set` defaults to 0 in cvc5).
    pub fn setInsert(theory: TheoryId, set: TheoryIdSet) -> TheoryIdSet {
        set | (1 << theory.0)
    }

    /// Remove the theory from the set (`set` defaults to 0 in cvc5).
    pub fn setRemove(theory: TheoryId, set: TheoryIdSet) -> TheoryIdSet {
        Self::setDifference(set, Self::setInsert(theory, 0))
    }

    /// Check if the set contains the theory
    pub fn setContains(theory: TheoryId, set: TheoryIdSet) -> bool {
        set & (1 << theory.0) != 0
    }

    /// Set complement of a
    pub fn setComplement(a: TheoryIdSet) -> TheoryIdSet {
        (!a) & Self::AllTheories
    }

    /// Set intersection of a and b
    pub fn setIntersection(a: TheoryIdSet, b: TheoryIdSet) -> TheoryIdSet {
        a & b
    }

    /// Set union of a and b
    pub fn setUnion(a: TheoryIdSet, b: TheoryIdSet) -> TheoryIdSet {
        a | b
    }

    /// Set difference of a and b
    pub fn setDifference(a: TheoryIdSet, b: TheoryIdSet) -> TheoryIdSet {
        (!b) & a
    }

    /// Convert theorySet to string (for debugging)
    pub fn setToString(theorySet: TheoryIdSet) -> String {
        let mut ss = String::from("[");
        for theoryId in 0..THEORY_LAST.0 {
            let tid = TheoryId(theoryId);
            if Self::setContains(tid, theorySet) {
                ss.push_str(&format!("{tid} "));
            }
        }
        ss.push(']');
        ss
    }
}
