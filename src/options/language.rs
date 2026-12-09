//! Port of src/options/language.{h,cpp}.
//!
//! Definition of input and output languages.
//!
//! eikon: `operator<<` prints `LANG_AST` as `LANG_AST`, where cvc5 prints
//! `undefined_language` (docs/cvc5-changes.md, "`get-option` prints the AST
//! output language as `undefined_language`"). There is no
//! `LANG_SMTLIB_V2_6_TPTP`, which `toLanguage` reads from `smt2-tptp` in cvc5
//! and no printer prints (docs/cvc5-changes.md, "The output language
//! `smt2-tptp` aborts at its first output"), so the languages after it are
//! numbered one lower.

use std::fmt;

use crate::options::option_exception::OptionException;
use crate::throw;

#[repr(i32)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Language {
    // SPECIAL "NON-LANGUAGE" LANGUAGES HAVE ENUM VALUE < 0
    /// Auto-detect the language
    LANG_AUTO = -1,

    /// The SMTLIB v2.6 language, with support for the strings standard
    LANG_SMTLIB_V2_6 = 0,
    /// The SyGuS language version 2.0
    LANG_SYGUS_V2,

    /// The AST (output) language
    LANG_AST,

    /// LANG_MAX is > any valid Language id
    LANG_MAX,
}

impl fmt::Display for Language {
    /// `std::ostream& operator<<(std::ostream& out, Language lang)`
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Language::LANG_AUTO => out.write_str("LANG_AUTO"),
            Language::LANG_SMTLIB_V2_6 => out.write_str("LANG_SMTLIB_V2_6"),
            Language::LANG_SYGUS_V2 => out.write_str("LANG_SYGUS_V2"),
            // eikon: cvc5 has no case for LANG_AST, which its `default`
            // prints as `undefined_language` (see the top of this file).
            Language::LANG_AST => out.write_str("LANG_AST"),
            Language::LANG_MAX => out.write_str("undefined_language"),
        }
    }
}

/// `namespace language`
pub mod language {
    use super::*;

    /// Is the language a variant of the smtlib version 2 language?
    pub fn isLangSmt2(lang: Language) -> bool {
        // eikon: cvc5 also counts LANG_SMTLIB_V2_6_TPTP (see the top of this
        // file).
        lang == Language::LANG_SMTLIB_V2_6
    }

    /// Is the language a variant of the SyGuS input language?
    pub fn isLangSygus(lang: Language) -> bool {
        lang == Language::LANG_SYGUS_V2
    }

    pub fn toLanguage(language: &str) -> Language {
        if language == "smtlib"
            || language == "smt"
            || language == "smtlib2"
            || language == "smt2"
            || language == "smtlib2.6"
            || language == "smt2.6"
            || language == "LANG_SMTLIB_V2_6"
            || language == "LANG_SMTLIB_V2"
        {
            return Language::LANG_SMTLIB_V2_6;
        } else if language == "sygus"
            || language == "LANG_SYGUS"
            || language == "sygus2"
            || language == "LANG_SYGUS_V2"
        {
            return Language::LANG_SYGUS_V2;
        } else if language == "ast" || language == "LANG_AST" {
            return Language::LANG_AST;
        } else if language == "auto" || language == "LANG_AUTO" {
            return Language::LANG_AUTO;
        }

        throw!(OptionException::new(format!(
            "unknown language `{language}'"
        )))
    }
}
