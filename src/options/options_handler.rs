//! Port of src/options/options_handler.{h,cpp}.
//!
//! Interface for custom handlers and predicates options.
//!
//! eikon: an `OptionsHandler` borrows the `Options` it serves, mutably, for
//! as long as it is used, and `Options::handler()` makes one each time it is
//! called, where cvc5's `Options` owns one that points back to it
//! (docs/porting.md, "Mutual references"). So its methods take `&mut self`,
//! including those that are `const` in cvc5, which write the options
//! through the pointer. `checkMinimum` and `checkMaximum` are generic over
//! what can be compared and printed.
//!
//! Not ported, as safe mode reaches them only through expert options that
//! it refuses to set and that nothing sets internally (docs/porting.md,
//! "Safe mode decides the scope"): `setErrStream` (`--err`),
//! `enableTraceTag` (`--trace`), `setResourceWeight` (`--rweight`) and
//! `showTraceTags` (`--show-trace-tags`), with the helpers `printTags`,
//! `suggestTags` and `selectTags`, which only they use.

use std::cell::RefCell;
use std::fmt;
use std::rc::Rc;

use crate::base::configuration::{Configuration, configuration};
use crate::base::exception::{catch, rethrow};
use crate::base::ostream::{cerr, endl, ostream, stringstream};
use crate::base::output::{WarningChannel, null_os};
use crate::options::io_utils;
use crate::options::{BvSatSolverMode, OutputTag, ParsingMode};
use crate::{Assert, Language, OptionException, Options, language, stream, throw};

/// Class that responds to command line options being set.
///
/// Most functions can throw an OptionException on failure.
pub struct OptionsHandler<'a> {
    /// Pointer to the containing Options object.
    d_options: &'a mut Options,
}

impl<'a> OptionsHandler<'a> {
    /// `explicit OptionsHandler(Options* options)`
    pub fn new(options: &'a mut Options) -> Self {
        OptionsHandler { d_options: options }
    }

    pub fn checkMinimum<T: PartialOrd + fmt::Display>(flag: &str, value: T, minimum: T) {
        if value < minimum {
            let mut ss = stringstream::new();
            stream!(
                &mut ss,
                flag,
                " = ",
                value,
                " is not a legal setting, value should be at least ",
                minimum,
                "."
            );
            throw!(OptionException::new(ss.str()));
        }
    }

    pub fn checkMaximum<T: PartialOrd + fmt::Display>(flag: &str, value: T, maximum: T) {
        if value > maximum {
            let mut ss = stringstream::new();
            stream!(
                &mut ss,
                flag,
                " = ",
                value,
                " is not a legal setting, value should be at most ",
                maximum,
                "."
            );
            throw!(OptionException::new(ss.str()));
        }
    }

    /******************************* base options *******************************/

    /// Convert option value to Language enum
    ///
    /// eikon: the help leaves out `smt2-tptp`, which eikon does not have
    /// (src/options/language.rs).
    pub fn stringToLanguage(&mut self, flag: &str, optarg: &str) -> Language {
        if optarg == "help" {
            let out = self.d_options.base().out.star();
            stream!(
                &mut *out.borrow_mut(),
                r"
Languages currently supported as arguments to the -L / --lang option:
  auto                           attempt to automatically determine language
  smt | smtlib | smt2 |
  smt2.6 | smtlib2.6             SMT-LIB format 2.6 with support for the strings standard
  sygus | sygus2                 SyGuS version 2.0

Languages currently supported as arguments to the --output-lang option:
  auto                           match output language to input language
  smt | smtlib | smt2 |
  smt2.6 | smtlib2.6             SMT-LIB format 2.6 with support for the strings standard
  ast                            internal format (simple syntax trees)
",
                endl
            );
            throw!(OptionException::new("help is not a valid language"));
        }

        match catch(|| language::toLanguage(optarg)) {
            Ok(lang) => lang,
            Err(t) => match t.get::<OptionException>() {
                Some(oe) => throw!(OptionException::new(format!(
                    "Error in {}: {}\nTry --lang help",
                    flag,
                    oe.base.getMessage()
                ))),
                None => rethrow(t),
            },
        }
    }

    /// Set the input language. Check that lang is not LANG_AST
    ///
    /// eikon: cvc5 also refuses `LANG_SMTLIB_V2_6_TPTP`, which eikon does not
    /// have (src/options/language.rs).
    pub fn setInputLanguage(&mut self, flag: &str, lang: Language) {
        if lang == Language::LANG_AST {
            throw!(OptionException::new(format!(
                "This language is not allowed for {flag}"
            )));
        }
        if !self.d_options.printer().outputLanguageWasSetByUser {
            self.d_options.write_printer().outputLanguage = lang;
            io_utils::setDefaultOutputLanguage(lang);
        }
    }

    /// Apply verbosity to the different output channels
    ///
    /// eikon: `value` is the option's `int64_t`, where cvc5 takes an `int`
    /// and so turns warnings off at 2^31 (docs/cvc5-changes.md, "A verbosity
    /// of 2^31 turns warnings off"). A safe build is not muzzled, so only the
    /// warning channel is set (`Configuration::isMuzzledBuild()` is false).
    pub fn setVerbosity(&mut self, _flag: &str, value: i64) {
        let os: Rc<RefCell<dyn ostream>> = if value < 0 { null_os() } else { cerr() };
        WarningChannel().borrow_mut().setStream(os);
    }

    /// Decrease verbosity and call setVerbosity
    ///
    /// eikon: the verbosity wraps at the end of its range, where cvc5's
    /// overflows.
    pub fn decreaseVerbosity(&mut self, flag: &str, _value: bool) {
        let base = self.d_options.write_base();
        base.verbosity = base.verbosity.wrapping_sub(1);
        let verbosity = self.d_options.base().verbosity;
        self.setVerbosity(flag, verbosity);
    }

    /// Increase verbosity and call setVerbosity
    ///
    /// eikon: as `decreaseVerbosity`.
    pub fn increaseVerbosity(&mut self, flag: &str, _value: bool) {
        let base = self.d_options.write_base();
        base.verbosity = base.verbosity.wrapping_add(1);
        let verbosity = self.d_options.base().verbosity;
        self.setVerbosity(flag, verbosity);
    }

    /// If statistics are disabled, disable statistics sub-options
    ///
    /// eikon: a safe build is a statistics build, so cvc5's error for a build
    /// without statistics is left out.
    pub fn setStats(&mut self, _flag: &str, value: bool) {
        const { assert!(configuration::isStatisticsBuild()) };
        if !value {
            self.d_options.write_base().statisticsAll = false;
            self.d_options.write_base().statisticsEveryQuery = false;
            self.d_options.write_base().statisticsInternal = false;
        }
    }

    /// If statistics sub-option is disabled, enable statistics
    ///
    /// eikon: as `setStats`.
    pub fn setStatsDetail(&mut self, _flag: &str, value: bool) {
        const { assert!(configuration::isStatisticsBuild()) };
        if value {
            self.d_options.write_base().statistics = true;
        }
    }

    /// Enable a particular output tag
    pub fn enableOutputTag(&mut self, _flag: &str, optarg: OutputTag) {
        let tagid = optarg as usize;
        Assert!(
            self.d_options.base().outputTagHolder.len() > tagid,
            "Output tag is larger than the bitset that holds it."
        );
        self.d_options.write_base().outputTagHolder[tagid] = true;
    }

    /******************************* bv options *******************************/

    /// Check that the sat solver mode is compatible with other bv options
    pub fn checkBvSatSolver(&mut self, flag: &str, m: BvSatSolverMode) {
        if m == BvSatSolverMode::CRYPTOMINISAT && !Configuration::isBuiltWithCryptominisat() {
            let mut ss = stringstream::new();
            stream!(
                &mut ss,
                "option `",
                flag,
                "' requires a CryptoMiniSat build of cvc5; this binary was not built ",
                "with CryptoMiniSat support"
            );
            throw!(OptionException::new(ss.str()));
        }

        if m == BvSatSolverMode::KISSAT && !Configuration::isBuiltWithKissat() {
            let mut ss = stringstream::new();
            stream!(
                &mut ss,
                "option `",
                flag,
                "' requires a Kissat build of cvc5; this binary was not built with ",
                "Kissat support"
            );
            throw!(OptionException::new(ss.str()));
        }

        // eikon: cvc5 goes on to check the options of a bit-vector solver
        // other than `bitblast`, which safe mode never has when this option
        // is set: it refuses `--bv-solver`, which does not support proofs,
        // and sets it itself only in set_defaults.cpp, after which nothing
        // sets `--bv-sat-solver`. That check's message also suggests
        // `--bv-sat-solver=minisat`, which is not a mode (docs/cvc5-changes.md,
        // "A bit-blasting error suggests a SAT solver that cvc5 does not
        // have").
    }

    /******************************* main options *******************************/

    /// Show the solver build configuration and exit
    pub fn showConfiguration(&mut self, _flag: &str, value: bool) {
        if !value {
            return;
        }
        let out = self.d_options.base().out.star();
        let o = &mut *out.borrow_mut();
        print_config(o, "package", &Configuration::getPackageName());
        print_config(o, "version", &Configuration::getVersionString());
        // eikon: `isGitBuild()` is false (src/base/configuration.rs).
        print_config_cond(o, "scm", false);

        stream!(o, endl);

        print_config_cond(o, "safe-mode", Configuration::isSafeBuild());
        print_config_cond(o, "stable-mode", Configuration::isStableBuild());
        print_config_cond(o, "debug code", Configuration::isDebugBuild());
        print_config_cond(o, "statistics", configuration::isStatisticsBuild());
        print_config_cond(o, "tracing", Configuration::isTracingBuild());
        print_config_cond(o, "muzzled", Configuration::isMuzzledBuild());
        print_config_cond(o, "assertions", Configuration::isAssertionBuild());
        print_config_cond(o, "coverage", Configuration::isCoverageBuild());
        print_config_cond(o, "profiling", Configuration::isProfilingBuild());
        print_config_cond(o, "asan", Configuration::isAsanBuild());
        print_config_cond(o, "ubsan", Configuration::isUbsanBuild());
        print_config_cond(o, "tsan", Configuration::isTsanBuild());
        print_config_cond(o, "competition", Configuration::isCompetitionBuild());
        print_config_cond(o, "portfolio", Configuration::isBuiltWithPortfolio());

        stream!(o, endl);

        print_config_cond(o, "cln", Configuration::isBuiltWithCln());
        print_config_cond(o, "glpk", Configuration::isBuiltWithGlpk());
        print_config_cond(
            o,
            "cryptominisat",
            Configuration::isBuiltWithCryptominisat(),
        );
        print_config_cond(o, "gmp", Configuration::isBuiltWithGmp());
        print_config_cond(o, "mpfr", Configuration::isBuiltWithMpfr());
        print_config_cond(o, "kissat", Configuration::isBuiltWithKissat());
        print_config_cond(o, "poly", Configuration::isBuiltWithPoly());
        print_config_cond(o, "cocoa", Configuration::isBuiltWithCoCoA());
        print_config_cond(o, "normaliz", Configuration::isBuiltWithNormaliz());
        print_config_cond(o, "editline", Configuration::isBuiltWithEditline());
    }

    /// Show copyright information and exit
    pub fn showCopyright(&mut self, _flag: &str, value: bool) {
        if !value {
            return;
        }
        let out = self.d_options.base().out.star();
        stream!(&mut *out.borrow_mut(), Configuration::copyright(), endl);
    }

    /// Show version information and exit
    pub fn showVersion(&mut self, _flag: &str, value: bool) {
        if !value {
            return;
        }
        let out = self.d_options.base().out.star();
        stream!(
            &mut *out.borrow_mut(),
            Configuration::aboutAndCopyright(),
            endl
        );
    }

    /***************************** parser options *******************************/

    pub fn strictParsing(&mut self, _flag: &str, value: bool) {
        if value {
            self.d_options.write_parser().parsingMode = ParsingMode::STRICT;
        } else if self.d_options.parser().parsingMode == ParsingMode::STRICT {
            self.d_options.write_parser().parsingMode = ParsingMode::DEFAULT;
        }
    }
}

fn print_config(out: &mut dyn ostream, str: &str, config: &str) {
    let mut s = str.to_string();
    const sz: usize = 14;
    if s.len() < sz {
        s.extend(std::iter::repeat_n(' ', sz - s.len()));
    }
    stream!(out, s, ": ", config, endl);
}

fn print_config_cond(out: &mut dyn ostream, str: &str, cond: bool) {
    print_config(out, str, if cond { "yes" } else { "no" });
}
