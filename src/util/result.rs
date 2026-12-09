//! Port of src/util/result.h and src/util/result.cpp.
//!
//! Encapsulation of the result of a query.
//!
//! eikon: `Result` is not re-exported at the crate root, where it would
//! shadow Rust's `Result` in the modules that import the root's names
//! (`use crate::*`); code names it `util::result::Result`. The nested
//! `Result::Status` is `Status`, beside it (docs/porting.md). `operator<<`
//! reads the stream's output language, so `Result` implements `StreamOut`
//! and has no `Display`.

use crate::base::ostream::{StreamOut, ostream, stringstream};
use crate::include::cvc5::cvc5_types::UnknownExplanation;
use crate::options::io_utils;
use crate::options::language::{Language, language};
use crate::{Assert, IllegalArgument, stream};

/// `enum Result::Status`
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum Status {
    /// the status has not been set
    NONE,
    /// the status is "unsat"
    UNSAT,
    /// the status is "sat"
    SAT,
    /// the status is "unknown"
    UNKNOWN,
}

/// Three-valued SMT result, with optional explanation.
#[derive(Clone, Debug)]
pub struct Result {
    /// The result
    d_status: Status,
    /// The unknown explanation
    d_unknownExplanation: UnknownExplanation,
    /// The input name
    d_inputName: String,
}

impl Default for Result {
    fn default() -> Result {
        Result {
            d_status: Status::NONE,
            d_unknownExplanation: UnknownExplanation::UNKNOWN_REASON,
            d_inputName: String::new(),
        }
    }
}

impl Result {
    /// `Result(Status s, std::string inputName = "")`
    pub fn new(s: Status, inputName: Option<String>) -> Result {
        Assert!(
            s != Status::UNKNOWN,
            "Must provide a reason for satisfiability being unknown"
        );
        Result {
            d_status: s,
            d_unknownExplanation: UnknownExplanation::UNKNOWN_REASON,
            d_inputName: inputName.unwrap_or_default(),
        }
    }

    /// `Result(Status s, enum UnknownExplanation unknownExplanation,
    /// std::string inputName = "")`
    pub fn new_unknown(
        s: Status,
        unknownExplanation: UnknownExplanation,
        inputName: Option<String>,
    ) -> Result {
        Assert!(
            s == Status::UNKNOWN,
            "improper use of unknown-result constructor"
        );
        Result {
            d_status: s,
            d_unknownExplanation: unknownExplanation,
            d_inputName: inputName.unwrap_or_default(),
        }
    }

    /// `Result(const std::string& s, std::string inputName = "")`
    pub fn new_str(instr: &str, inputName: Option<String>) -> Result {
        let mut r = Result {
            d_status: Status::NONE,
            d_unknownExplanation: UnknownExplanation::UNKNOWN_REASON,
            d_inputName: inputName.unwrap_or_default(),
        };
        // `::tolower` in the "C" locale changes only ASCII letters.
        let s = instr.to_ascii_lowercase();
        if s == "sat" || s == "satisfiable" {
            r.d_status = Status::SAT;
        } else if s == "unsat" || s == "unsatisfiable" {
            r.d_status = Status::UNSAT;
        } else if s == "incomplete" {
            r.d_status = Status::UNKNOWN;
            r.d_unknownExplanation = UnknownExplanation::INCOMPLETE;
        } else if s == "timeout" {
            r.d_status = Status::UNKNOWN;
            r.d_unknownExplanation = UnknownExplanation::TIMEOUT;
        } else if s == "resourceout" {
            r.d_status = Status::UNKNOWN;
            r.d_unknownExplanation = UnknownExplanation::RESOURCEOUT;
        } else if s == "memout" {
            r.d_status = Status::UNKNOWN;
            r.d_unknownExplanation = UnknownExplanation::MEMOUT;
        } else if s == "interrupted" {
            r.d_status = Status::UNKNOWN;
            r.d_unknownExplanation = UnknownExplanation::INTERRUPTED;
        } else if s.starts_with("unknown") {
            r.d_status = Status::UNKNOWN;
        } else {
            IllegalArgument!(
                s,
                "expected satisfiability/entailment result, instead got `{}'",
                s
            );
        }
        r
    }

    /// `Result(const Result& r, std::string inputName)`
    pub fn new_named(r: &Result, inputName: String) -> Result {
        let mut this = r.clone();
        this.d_inputName = inputName;
        this
    }

    pub fn getStatus(&self) -> Status {
        self.d_status
    }

    pub fn isNull(&self) -> bool {
        self.d_status == Status::NONE
    }
    pub fn isUnknown(&self) -> bool {
        self.d_status == Status::UNKNOWN
    }

    pub fn getUnknownExplanation(&self) -> UnknownExplanation {
        Assert!(
            self.isUnknown(),
            "This result is not unknown, so the reason for being unknown cannot be inquired of it"
        );
        self.d_unknownExplanation
    }

    pub fn toString(&self) -> String {
        let mut ss = stringstream::new();
        stream!(&mut ss, self);
        ss.str()
    }

    pub fn getInputName(&self) -> String {
        self.d_inputName.clone()
    }

    /// This is mostly the same the default
    /// If getType() == Result::TYPE_SAT && getStatus() == Result::UNKNOWN,
    pub fn toStreamSmt2(&self, out: &mut dyn ostream) {
        if self.d_status == Status::UNKNOWN {
            // to avoid printing the reason
            stream!(out, "unknown");
            return;
        }
        self.toStreamDefault(out);
    }

    /// Write a Result out to a stream.
    ///
    /// The default implementation writes a reasonable string in lowercase
    /// for sat, unsat, entailed, not entailed, or unknown results.  This
    /// behavior is overridable by each Printer, since sometimes an output
    /// language has a particular preference for how results should appear.
    ///
    /// eikon: cvc5's `default` branch, which no status reaches, is left out.
    pub fn toStreamDefault(&self, out: &mut dyn ostream) {
        match self.d_status {
            Status::NONE => stream!(out, "none"),
            Status::UNSAT => stream!(out, "unsat"),
            Status::SAT => stream!(out, "sat"),
            Status::UNKNOWN => {
                stream!(out, "unknown");
                if self.getUnknownExplanation() != UnknownExplanation::UNKNOWN_REASON {
                    stream!(out, " (", self.getUnknownExplanation(), ")");
                }
            }
        }
    }
}

impl PartialEq for Result {
    /// Operator overloading for equality of two results.
    /// @param r The result to compare to for equality.
    /// @return True if the results are equal.
    fn eq(&self, r: &Result) -> bool {
        self.d_status == r.d_status
            && (self.d_status != Status::UNKNOWN
                || self.d_unknownExplanation == r.d_unknownExplanation)
    }
}

impl std::fmt::Display for Status {
    /// `std::ostream& operator<<(std::ostream& out, enum Result::Status s)`
    ///
    /// eikon: cvc5's `default: Unhandled() << s;`, which no status reaches,
    /// is left out.
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Status::NONE => out.write_str("NONE"),
            Status::UNSAT => out.write_str("UNSAT"),
            Status::SAT => out.write_str("SAT"),
            Status::UNKNOWN => out.write_str("UNKNOWN"),
        }
    }
}

impl StreamOut for Result {
    /// `std::ostream& operator<<(std::ostream& out, const Result& r)`
    fn stream_out(&self, out: &mut dyn ostream) {
        let language = io_utils::getOutputLanguage(out);
        match language {
            Language::LANG_SYGUS_V2 => self.toStreamSmt2(out),
            _ => {
                if language::isLangSmt2(language) {
                    self.toStreamSmt2(out);
                } else {
                    self.toStreamDefault(out);
                }
            }
        }
    }
}
