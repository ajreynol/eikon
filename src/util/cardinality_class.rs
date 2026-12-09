//! Port of src/util/cardinality_class.{h,cpp}.
//!
//! Utilities for cardinality classes.

use std::fmt;

/// Cardinality classes. A type has exactly one cardinality class. The
/// cardinality class of a type is independent of the state of solver.
///
/// The purposes of these classifications is solely to determine whether or not
/// a type should be considered finite. This includes use cases for when
/// finite model finding is enabled or disabled.
///
/// Note that the order of this enum is important for the implementation of
/// minCardinalityClass and maxCardinalityClass below.
#[repr(u64)]
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum CardinalityClass {
    /// the type has cardinality one in all interpretations
    ///
    /// Examples: unit datatypes, arrays with unit datatype elements
    ONE,
    /// the type has cardinality one under the assumption that uninterpreted
    /// sorts have cardinality one
    ///
    /// Examples: uninterpreted sorts, arrays with uninterpreted sort elements
    INTERPRETED_ONE,
    /// the type is finite in all interpretations, and does not fit any of the
    /// above classifications
    ///
    /// Examples: Booleans, bitvectors, floating points, sets of Bools
    FINITE,
    /// the type is finite under the assumption that uninterpreted sorts have
    /// cardinality one, and does not fit any of the above classifications
    ///
    /// Examples: sets of uninterpreted sorts, arrays whose index types are
    /// uninterpreted sorts and element sorts are finite
    INTERPRETED_FINITE,
    /// the type is infinite in all interpretations
    ///
    /// Examples: integers, reals, strings, sequences, bags
    INFINITE,
    /// the cardinality is unknown
    UNKNOWN,
}

impl CardinalityClass {
    /// Converts a cardinality class to a string.
    ///
    /// @param c The proof rule
    /// @return The name of the proof rule
    pub fn toString(self) -> &'static str {
        match self {
            CardinalityClass::ONE => "ONE",
            CardinalityClass::INTERPRETED_ONE => "INTERPRETED_ONE",
            CardinalityClass::FINITE => "FINITE",
            CardinalityClass::INTERPRETED_FINITE => "INTERPRETED_FINITE",
            CardinalityClass::INFINITE => "INFINITE",
            CardinalityClass::UNKNOWN => "UNKNOWN",
            // eikon: cvc5's `default: return "?CardinalityClass?";` is not
            // reachable from an enum class value, and Rust's match is
            // exhaustive without it.
        }
    }

    /// eikon: the value of a cardinality class as cvc5 stores it in
    /// `TypeCardinalityClassAttr` (`static_cast<uint64_t>(c)`).
    pub(crate) fn from_u64(c: u64) -> CardinalityClass {
        match c {
            0 => CardinalityClass::ONE,
            1 => CardinalityClass::INTERPRETED_ONE,
            2 => CardinalityClass::FINITE,
            3 => CardinalityClass::INTERPRETED_FINITE,
            4 => CardinalityClass::INFINITE,
            _ => CardinalityClass::UNKNOWN,
        }
    }
}

/// Writes a cardinality class name to a stream.
///
/// @param out The stream to write to
/// @param c The cardinality class to write to the stream
/// @return The stream
impl fmt::Display for CardinalityClass {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(self.toString())
    }
}

/// Take the max class of c1 and c2
pub fn maxCardinalityClass(c1: CardinalityClass, c2: CardinalityClass) -> CardinalityClass {
    // If one of the classes is interpreted one and the other finite, then the
    // result should be interpreted finite: the type is finite under the
    // assumption that uninterpreted sorts have cardinality one, but infinite
    // otherwise.
    if (c1 == CardinalityClass::INTERPRETED_ONE && c2 == CardinalityClass::FINITE)
        || (c1 == CardinalityClass::FINITE && c2 == CardinalityClass::INTERPRETED_ONE)
    {
        return CardinalityClass::INTERPRETED_FINITE;
    }
    if c1 > c2 { c1 } else { c2 }
}

/// Is a type with the given cardinality class finite?
///
/// If fmfEnabled is true, then this method assumes that uninterpreted sorts
/// have cardinality one. If fmfEnabled is false, then this method assumes that
/// uninterpreted sorts have infinite cardinality.
pub fn isCardinalityClassFinite(c: CardinalityClass, fmfEnabled: bool) -> bool {
    if c == CardinalityClass::ONE || c == CardinalityClass::FINITE {
        return true;
    }
    if fmfEnabled {
        // if finite model finding is enabled, interpreted one/finite are also
        // considered finite.
        return c == CardinalityClass::INTERPRETED_ONE || c == CardinalityClass::INTERPRETED_FINITE;
    }
    false
}
