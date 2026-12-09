//! eikon: no counterpart in cvc5. cvc5's test/unit/options/options_black.cpp
//! tests options_public through the API (`Solver::setOption`,
//! `getOptionInfo`), which is not yet ported; until it is, these test
//! `options::get`, `set`, `getInfo` and `getNames`, and the handlers of
//! options_handler.rs, with what the reference binary prints for the same
//! options: `(get-option :random-freq)` prints `0.000000`, and
//! `--verbosity=1.5` is the error expected here.

use eikon::base::configuration::Configuration;
use eikon::base::exception::catch;
use eikon::base::ostream::stringstream;
use eikon::base::output::WarningChannel;
use eikon::options::{
    self, Category, ModeInfo, NumberInfo, OptionInfo, OutputTag, ParsingMode, ValueInfo,
    ValueInfoVariant, VoidInfo, io_utils,
};
use eikon::{Language, OptionException, Options};

use crate::ASSERT_DEATH;
use crate::test::assert_stdout;

/// The message, without its prefix, of the OptionException that `f` throws.
fn option_error(f: impl FnOnce()) -> String {
    match catch(f) {
        Ok(()) => panic!("expected an OptionException"),
        Err(t) => match t.get::<OptionException>() {
            Some(e) => e.getRawMessage(),
            None => panic!("expected an OptionException, got {}", t.what()),
        },
    }
}

/// The error of `set(opts, name, value)`.
fn set_error(opts: &mut Options, name: &str, value: &str) -> String {
    option_error(|| options::set(opts, name, value))
}

#[test]
fn get_defaults() {
    let opts = Options::default();
    // As the reference binary prints them with `get-option`. The binary's
    // driver sets the output language from the input's; a fresh Options has
    // its default.
    for (name, value) in [
        ("random-freq", "0.000000"),
        ("restart-int-inc", "3.000000"),
        ("diagnostic-output-channel", "stderr"),
        ("regular-output-channel", "stdout"),
        ("err", "stderr"),
        ("in", "stdin"),
        ("verbosity", "0"),
        ("bv-sat-solver", "cadical"),
        ("strings-alpha-card", "196608"),
        ("tlimit", "0"),
        ("force-logic", ""),
        ("copyright", "false"),
        ("safe-mode", "safe"),
        ("output-language", "LANG_AUTO"),
        ("lang", "LANG_AUTO"),
    ] {
        assert_eq!(options::get(&opts, name), value, "{name}");
    }
}

#[test]
fn get_errors() {
    let opts = Options::default();
    // An option without a name has no value: the binary prints `unsupported`
    // for each.
    for name in ["verbose", "quiet", "output", "trace", "rweight"] {
        assert_eq!(
            option_error(|| {
                options::get(&opts, name);
            }),
            format!("Ungettable option key or setting: {name}")
        );
    }
    assert_eq!(
        option_error(|| {
            options::get(&opts, "foo");
        }),
        "Unrecognized option key or setting: foo"
    );
}

#[test]
fn set_numbers() {
    let mut opts = Options::default();
    // As the reference binary parses them, on its command line or in
    // `set-option`.
    for (name, value, result) in [
        ("verbosity", " 12", "12"),
        ("verbosity", "\t7", "7"),
        ("verbosity", "+3", "3"),
        ("verbosity", "-9223372036854775808", "-9223372036854775808"),
        ("tlimit", "+5", "5"),
        ("tlimit", "18446744073709551615", "18446744073709551615"),
    ] {
        options::set(&mut opts, name, value);
        assert_eq!(options::get(&opts, name), result, "{name}={value}");
    }
    assert!(opts.base().verbosityWasSetByUser);
    for (name, value, error) in [
        (
            "verbosity",
            "1.5",
            "Argument '1.5' for int64_t option verbosity did parse only partially as int64_t, leaving '.5'",
        ),
        (
            "verbosity",
            "0x10",
            "Argument '0x10' for int64_t option verbosity did parse only partially as int64_t, leaving 'x10'",
        ),
        (
            "verbosity",
            "-",
            "Argument '-' for int64_t option verbosity did not parse as int64_t",
        ),
        (
            "verbosity",
            "",
            "Argument '' for int64_t option verbosity did not parse as int64_t",
        ),
        (
            "verbosity",
            "  ",
            "Argument '  ' for int64_t option verbosity did not parse as int64_t",
        ),
        (
            "verbosity",
            "9223372036854775808",
            "Argument '9223372036854775808' for int64_t option verbosity did not parse as int64_t",
        ),
        (
            "verbosity",
            "99999999999999999999",
            "Argument '99999999999999999999' for int64_t option verbosity did not parse as int64_t",
        ),
        (
            "tlimit",
            "-1",
            "Argument '-1' for uint64_t option tlimit is negative",
        ),
        (
            "tlimit",
            "5-",
            "Argument '5-' for uint64_t option tlimit is negative",
        ),
        (
            "tlimit",
            " +7 ",
            "Argument ' +7 ' for uint64_t option tlimit did parse only partially as uint64_t, leaving ' '",
        ),
        (
            "tlimit",
            "18446744073709551616",
            "Argument '18446744073709551616' for uint64_t option tlimit did not parse as uint64_t",
        ),
        (
            "expr-depth",
            "-2",
            "expr-depth = -2 is not a legal setting, value should be at least -1.",
        ),
        (
            "dag-thresh",
            "-1",
            "dag-thresh = -1 is not a legal setting, value should be at least 0.",
        ),
        (
            "strings-alpha-card",
            "1114113",
            "strings-alpha-card = 1114113 is not a legal setting, value should be at most 1114112.",
        ),
    ] {
        assert_eq!(set_error(&mut opts, name, value), error, "{name}={value:?}");
    }
    // A value that is refused is not set.
    assert_eq!(options::get(&opts, "tlimit"), "18446744073709551615");
}

#[test]
fn set_bools_and_modes() {
    let mut opts = Options::default();
    options::set(&mut opts, "stats-every-query", "true");
    assert_eq!(options::get(&opts, "stats-every-query"), "true");
    assert_eq!(
        set_error(&mut opts, "stats-every-query", "bar"),
        "Argument 'bar' for bool option stats-every-query is not a bool constant"
    );
    assert_eq!(
        set_error(&mut opts, "bv-sat-solver", "foo"),
        "unknown option for --bv-sat-solver: `foo'.  Try --bv-sat-solver=help."
    );
    assert_eq!(
        set_error(&mut opts, "bv-sat-solver", "minisat"),
        "unknown option for --bv-sat-solver: `minisat'.  Try --bv-sat-solver=help."
    );
    assert_eq!(
        set_error(&mut opts, "bv-sat-solver", "kissat"),
        "option `bv-sat-solver' requires a Kissat build of cvc5; this binary was not built with Kissat support"
    );
    assert_eq!(
        set_error(&mut opts, "bv-sat-solver", "cryptominisat"),
        "option `bv-sat-solver' requires a CryptoMiniSat build of cvc5; this binary was not built with CryptoMiniSat support"
    );
    assert!(!opts.bv().bvSatSolverWasSetByUser);
    options::set(&mut opts, "bv-sat-solver", "cadical");
    assert!(opts.bv().bvSatSolverWasSetByUser);
    assert_eq!(
        set_error(&mut opts, "output", "foo"),
        "unknown option for --output: `foo'.  Try --output=help."
    );
    options::set(&mut opts, "output", "inst");
    assert!(opts.base().outputTagHolder[OutputTag::INST as usize]);
    assert!(!opts.base().outputTagHolder[OutputTag::SYGUS as usize]);
    // `strict-parsing` sets the parsing mode, as `(get-option :parsing-mode)`
    // shows on the binary.
    options::set(&mut opts, "strict-parsing", "true");
    assert_eq!(opts.parser().parsingMode, ParsingMode::STRICT);
    assert_eq!(options::get(&opts, "parsing-mode"), "strict");
    options::set(&mut opts, "strict-parsing", "false");
    assert_eq!(options::get(&opts, "parsing-mode"), "default");
}

#[test]
fn set_statistics() {
    let mut opts = Options::default();
    options::set(&mut opts, "stats-all", "true");
    assert_eq!(options::get(&opts, "stats"), "true");
    options::set(&mut opts, "stats", "false");
    assert_eq!(options::get(&opts, "stats-all"), "false");
    assert!(!opts.base().statisticsInternal);
    assert!(!opts.base().statisticsEveryQuery);
}

#[test]
fn set_languages() {
    let mut opts = Options::default();
    // As the binary prints them for `--lang=foo`, `(set-option
    // :output-language foo)` and `--lang=ast`.
    assert_eq!(
        set_error(&mut opts, "lang", "foo"),
        "Error in lang: Error in option parsing: unknown language `foo'\nTry --lang help"
    );
    assert_eq!(
        set_error(&mut opts, "output-language", "foo"),
        "Error in output-language: Error in option parsing: unknown language `foo'\nTry --lang help"
    );
    assert_eq!(
        set_error(&mut opts, "lang", "ast"),
        "This language is not allowed for lang"
    );
    // eikon has no `smt2-tptp` (src/options/language.rs).
    assert_eq!(
        set_error(&mut opts, "output-lang", "smt2-tptp"),
        "Error in output-lang: Error in option parsing: unknown language `smt2-tptp'\nTry --lang help"
    );

    // The input language sets the output language, and its default for
    // printing, unless the user set it.
    options::set(&mut opts, "input-language", "smt2");
    assert_eq!(opts.base().inputLanguage, Language::LANG_SMTLIB_V2_6);
    assert_eq!(opts.printer().outputLanguage, Language::LANG_SMTLIB_V2_6);
    assert!(!opts.printer().outputLanguageWasSetByUser);
    assert_eq!(
        io_utils::getOutputLanguage(&mut stringstream::new()),
        Language::LANG_SMTLIB_V2_6
    );
    options::set(&mut opts, "output-lang", "ast");
    assert_eq!(
        io_utils::getOutputLanguage(&mut stringstream::new()),
        Language::LANG_AST
    );
    options::set(&mut opts, "lang", "sygus");
    assert_eq!(opts.base().inputLanguage, Language::LANG_SYGUS_V2);
    assert_eq!(opts.printer().outputLanguage, Language::LANG_AST);
    io_utils::setDefaultOutputLanguage(Language::LANG_AUTO);
}

#[test]
fn set_verbosity() {
    // Each test runs on a thread of its own, with its own warning channel.
    let on = || WarningChannel().borrow().isOn();
    let mut opts = Options::default();
    assert!(on());
    options::set(&mut opts, "verbosity", "-1");
    assert!(!on());
    options::set(&mut opts, "verbosity", "0");
    assert!(on());
    // eikon: cvc5 turns warnings off here, as it narrows the verbosity to an
    // `int` (docs/cvc5-changes.md, "A verbosity of 2^31 turns warnings off").
    options::set(&mut opts, "verbosity", "2147483648");
    assert!(on());
    options::set(&mut opts, "verbosity", "0");
    // `quiet` and `verbose` count down and up, whatever their value: the
    // binary prints 1 for `(get-option :verbosity)` after `(set-option
    // :verbose false)`.
    options::set(&mut opts, "verbose", "false");
    assert_eq!(options::get(&opts, "verbosity"), "1");
    options::set(&mut opts, "quiet", "true");
    options::set(&mut opts, "quiet", "true");
    assert_eq!(options::get(&opts, "verbosity"), "-1");
    assert!(!on());
    options::set(&mut opts, "verbose", "true");
    assert!(on());
}

#[test]
fn set_unrecognized() {
    let mut opts = Options::default();
    assert_eq!(
        set_error(&mut opts, "foo", "1"),
        "Unrecognized option key or setting: foo"
    );
    assert_eq!(
        option_error(|| {
            options::getInfo(&opts, "foo");
        }),
        "Unrecognized option key or setting: foo"
    );
}

#[test]
fn set_unported() {
    // Safe mode refuses these expert options from the user, and nothing sets
    // them internally, so what would set them is not ported.
    ASSERT_DEATH!(
        1,
        options::set(&mut Options::default(), "random-freq", "0.5"),
        "Unreachable code reached set random-freq"
    );
    ASSERT_DEATH!(
        2,
        options::set(
            &mut Options::default(),
            "diagnostic-output-channel",
            "stdout"
        ),
        "Unreachable code reached set err"
    );
}

#[test]
fn get_info() {
    let mut opts = Options::default();
    options::set(&mut opts, "dag-thresh", "5");
    assert_eq!(
        options::getInfo(&opts, "dag-thresh"),
        OptionInfo {
            name: "dag-thresh".to_string(),
            aliases: vec![],
            noSupports: vec![],
            setByUser: true,
            category: Category::COMMON,
            valueInfo: ValueInfoVariant::NumberInfo_i64(NumberInfo {
                defaultValue: 1,
                currentValue: 5,
                minimum: Some(0),
                maximum: None,
            }),
        }
    );
    // An alias gives the option's info.
    assert_eq!(
        options::getInfo(&opts, "random-frequency"),
        OptionInfo {
            name: "random-freq".to_string(),
            aliases: vec!["random-frequency".to_string()],
            noSupports: vec![],
            setByUser: false,
            category: Category::EXPERT,
            valueInfo: ValueInfoVariant::NumberInfo_f64(NumberInfo {
                defaultValue: 0.0,
                currentValue: 0.0,
                minimum: Some(0.0),
                maximum: Some(1.0),
            }),
        }
    );
    assert_eq!(
        options::getInfo(&opts, "bv-sat-solver").valueInfo,
        ValueInfoVariant::ModeInfo(ModeInfo {
            defaultValue: "cadical".to_string(),
            currentValue: "cadical".to_string(),
            modes: vec![
                "cadical".to_string(),
                "cryptominisat".to_string(),
                "kissat".to_string()
            ],
        })
    );
    let bv_solver = options::getInfo(&opts, "bv-solver");
    assert_eq!(bv_solver.category, Category::REGULAR);
    assert_eq!(bv_solver.noSupports, vec!["proofs".to_string()]);
    assert_eq!(
        options::getInfo(&opts, "force-logic").valueInfo,
        ValueInfoVariant::ValueInfo_String(ValueInfo {
            defaultValue: String::new(),
            currentValue: String::new(),
        })
    );
    // An option without a name, or of a type that is neither a number, a
    // bool, a string nor a mode, has no value information.
    for name in ["verbose", "lang", "err"] {
        assert_eq!(
            options::getInfo(&opts, name).valueInfo,
            ValueInfoVariant::VoidInfo(VoidInfo {}),
            "{name}"
        );
    }
    assert!(!options::getInfo(&opts, "verbose").setByUser);
    assert_eq!(
        options::getInfo(&opts, "lang").aliases,
        vec!["input-language".to_string()]
    );
    // A safe build checks semantics by default (`DO_SEMANTIC_CHECKS_BY_DEFAULT`).
    assert_eq!(
        options::getInfo(&opts, "semantic-checks").valueInfo,
        ValueInfoVariant::ValueInfo_bool(ValueInfo {
            defaultValue: true,
            currentValue: true,
        })
    );
}

#[test]
fn get_names() {
    let names = options::getNames();
    let mut sorted = names.clone();
    sorted.sort();
    sorted.dedup();
    assert_eq!(names, sorted, "sorted, without duplicates");
    for name in [
        "verbosity",
        "verbose",
        "input-language",
        "lang",
        "regular-output-channel",
        "show-config",
    ] {
        assert!(names.iter().any(|n| n == name), "{name}");
    }
    // Every name is recognized.
    let opts = Options::default();
    for name in &names {
        options::getInfo(&opts, name);
    }
}

#[test]
fn show_configuration() {
    let yes_no = |b: bool| if b { "yes" } else { "no" };
    let expected = format!(
        "package       : eikon\n\
         version       : {}\n\
         scm           : no\n\
         \n\
         safe-mode     : yes\n\
         stable-mode   : no\n\
         debug code    : {}\n\
         statistics    : yes\n\
         tracing       : no\n\
         muzzled       : no\n\
         assertions    : {}\n\
         coverage      : no\n\
         profiling     : no\n\
         asan          : no\n\
         ubsan         : no\n\
         tsan          : no\n\
         competition   : no\n\
         portfolio     : no\n\
         \n\
         cln           : no\n\
         glpk          : no\n\
         cryptominisat : no\n\
         gmp           : no\n\
         mpfr          : no\n\
         kissat        : no\n\
         poly          : no\n\
         cocoa         : no\n\
         normaliz      : no\n\
         editline      : no\n",
        Configuration::getVersionString(),
        yes_no(Configuration::isDebugBuild()),
        yes_no(Configuration::isAssertionBuild()),
    );
    assert_stdout(
        1,
        || options::set(&mut Options::default(), "show-config", "true"),
        &expected,
    );
    assert_stdout(
        2,
        || options::set(&mut Options::default(), "copyright", "true"),
        &format!("{}\n", Configuration::copyright()),
    );
    assert_stdout(
        3,
        || options::set(&mut Options::default(), "version", "true"),
        &format!("{}\n", Configuration::aboutAndCopyright()),
    );
    // `false` prints nothing.
    assert_stdout(
        4,
        || options::set(&mut Options::default(), "show-config", "false"),
        "",
    );
}

#[test]
fn about() {
    let about = Configuration::about();
    let mut lines = about.lines();
    // The release and commit are the pin's (scripts/deps.lock).
    let first = lines.next().unwrap();
    let prefix = format!("eikon {}, a port of cvc5 ", env!("CARGO_PKG_VERSION"));
    assert!(first.starts_with(&prefix), "{first}");
    let (release, commit) = first[prefix.len()..].split_once(" at commit ").unwrap();
    assert!(release.starts_with("1."), "{release}");
    assert!(
        commit.len() == 40 && commit.bytes().all(|c| c.is_ascii_hexdigit()),
        "{commit}"
    );
    let compiled = lines.next().unwrap();
    assert!(
        compiled.starts_with(&format!(
            "compiled as a {} build with rustc version 1.",
            Configuration::getBuildType()
        )),
        "{compiled}"
    );
    // `__DATE__ " " __TIME__`: `Dec  9 2026 17:02:11`.
    let date = compiled.rsplit(" on ").next().unwrap();
    assert_eq!(date.len(), 20, "{date}");
    assert_eq!(&date[11..12], " ", "{date}");
    assert_eq!(lines.next(), None);
}
