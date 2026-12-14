//! Port of src/parser/parser_utils.{h,cpp}.
//!
//! A collection of state for use by parser implementations.

use std::fmt;

/// Types of checks for the symbols
#[allow(non_camel_case_types)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DeclarationCheck {
    /// Enforce that the symbol has been declared
    CHECK_DECLARED,
    /// Enforce that the symbol has not been declared
    CHECK_UNDECLARED,
    /// Don't check anything
    CHECK_NONE,
}

pub use DeclarationCheck::*;

impl fmt::Display for DeclarationCheck {
    /// Returns a string representation of the given object (for
    /// debugging).
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(match self {
            CHECK_NONE => "CHECK_NONE",
            CHECK_DECLARED => "CHECK_DECLARED",
            CHECK_UNDECLARED => "CHECK_UNDECLARED",
        })
    }
}

/// Types of symbols. Used to define namespaces.
#[allow(non_camel_case_types)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SymbolType {
    /// Variables
    SYM_VARIABLE,
    /// Sorts
    SYM_SORT,
    /// Symbols that should be preserved verbatim
    SYM_VERBATIM,
}

pub use SymbolType::*;

impl fmt::Display for SymbolType {
    /// Returns a string representation of the given object (for
    /// debugging).
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(match self {
            SYM_VARIABLE => "SYM_VARIABLE",
            SYM_SORT => "SYM_SORT",
            SYM_VERBATIM => "SYM_VERBATIM",
        })
    }
}
