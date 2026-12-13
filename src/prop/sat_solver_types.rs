//! Port of src/prop/sat_solver_types.{h,cpp}. Clause order comes from Vec.
//! The unused clause-set hasher is omitted (docs/cvc5-changes.md).

use std::cmp::Ordering;
use std::fmt;
use std::ops::{Deref, DerefMut, Not};

/// The three truth values used internally by the SAT solver.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(u8)]
pub enum SatValue {
    #[default]
    SAT_VALUE_UNKNOWN,
    SAT_VALUE_TRUE,
    SAT_VALUE_FALSE,
}

pub use SatValue::{SAT_VALUE_FALSE, SAT_VALUE_TRUE, SAT_VALUE_UNKNOWN};

pub const fn invertValue(v: SatValue) -> SatValue {
    match v {
        SAT_VALUE_UNKNOWN => SAT_VALUE_UNKNOWN,
        SAT_VALUE_TRUE => SAT_VALUE_FALSE,
        SAT_VALUE_FALSE => SAT_VALUE_TRUE,
    }
}

impl Not for SatValue {
    type Output = Self;

    fn not(self) -> Self {
        invertValue(self)
    }
}

pub type SatVariable = u64;

pub const undefSatVariable: SatVariable = SatVariable::MAX;

/// A SAT variable with its polarity in the low bit.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SatLiteral {
    d_value: u64,
}

impl SatLiteral {
    pub const fn new(var: SatVariable, negated: bool) -> Self {
        Self {
            d_value: var.wrapping_mul(2) | negated as u64,
        }
    }

    pub const fn getSatVariable(self) -> SatVariable {
        // Sign extension recovers undefSatVariable from either polarity.
        ((self.d_value as i64) >> 1) as SatVariable
    }

    pub const fn isNegated(self) -> bool {
        self.d_value & 1 != 0
    }

    pub fn toString(self) -> String {
        self.to_string()
    }

    pub const fn hash(self) -> usize {
        self.d_value as usize
    }

    pub const fn toInt(self) -> u64 {
        self.d_value
    }

    pub const fn isNull(self) -> bool {
        self.getSatVariable() == undefSatVariable
    }
}

impl Default for SatLiteral {
    fn default() -> Self {
        undefSatLiteral
    }
}

impl Not for SatLiteral {
    type Output = Self;

    fn not(self) -> Self {
        Self::new(self.getSatVariable(), !self.isNegated())
    }
}

impl PartialOrd for SatLiteral {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for SatLiteral {
    fn cmp(&self, other: &Self) -> Ordering {
        (self.getSatVariable(), self.isNegated()).cmp(&(other.getSatVariable(), other.isNegated()))
    }
}

pub const undefSatLiteral: SatLiteral = SatLiteral::new(undefSatVariable, false);

pub struct SatLiteralHashFunction;

impl SatLiteralHashFunction {
    pub const fn hash(literal: &SatLiteral) -> usize {
        literal.hash()
    }
}

/// A printable vector of SAT literals with lexicographic order.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct SatClause(pub Vec<SatLiteral>);

impl Deref for SatClause {
    type Target = Vec<SatLiteral>;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl DerefMut for SatClause {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl fmt::Display for SatLiteral {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.isNegated() {
            out.write_str("~")?;
        }
        write!(out, "{}", self.getSatVariable())
    }
}

impl fmt::Display for SatClause {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str("clause:")?;
        for literal in &self.0 {
            write!(out, " {literal}")?;
        }
        out.write_str(";")
    }
}

impl fmt::Display for SatValue {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(match self {
            SAT_VALUE_UNKNOWN => "_",
            SAT_VALUE_TRUE => "1",
            SAT_VALUE_FALSE => "0",
        })
    }
}
