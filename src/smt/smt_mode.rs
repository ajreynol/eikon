//! Port of src/smt/smt_mode.{h,cpp}.
//!
//! Enumeration type for the mode of an SmtEngine.
//!
//! eikon: cvc5's `default: out << "SmtMode!Unknown";`, which no mode
//! reaches, is left out.

use std::fmt;

/// The mode of the solver, which is an extension of Figure 4.1 on
/// page 52 of the SMT-LIB version 2.6 standard
/// http://smt-lib.org/papers/smt-lib-reference-v2.6-r2017-07-18.pdf
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum SmtMode {
    /// the initial state of the solver
    START,
    /// normal state of the solver, after assert/push/pop/declare/define
    ASSERT,
    /// immediately after a check-sat returning "sat"
    SAT,
    /// immediately after a check-sat returning "unknown"
    SAT_UNKNOWN,
    /// immediately after a check-sat returning "unsat"
    UNSAT,
    /// immediately after a successful call to get-abduct
    ABDUCT,
    /// immediately after a successful call to get-interpolant
    INTERPOL,
    /// immediately after a successful call to check-synth or check-synth-next
    SYNTH,
    /// immediately after a successful call to find-synth or find-synth-next
    FIND_SYNTH,
}

impl fmt::Display for SmtMode {
    /// Writes a SmtMode to a stream.
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SmtMode::START => out.write_str("START"),
            SmtMode::ASSERT => out.write_str("ASSERT"),
            SmtMode::SAT => out.write_str("SAT"),
            SmtMode::SAT_UNKNOWN => out.write_str("UNKNOWN"),
            SmtMode::UNSAT => out.write_str("UNSAT"),
            SmtMode::ABDUCT => out.write_str("ABDUCT"),
            SmtMode::INTERPOL => out.write_str("INTERPOL"),
            SmtMode::SYNTH => out.write_str("SYNTH"),
            SmtMode::FIND_SYNTH => out.write_str("FIND_SYNTH"),
        }
    }
}
