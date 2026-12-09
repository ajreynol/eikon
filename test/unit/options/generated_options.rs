//! eikon: no counterpart in cvc5. cvc5's test/unit/options/options_black.cpp
//! tests the options through the API (`Solver::setOption`,
//! `getOptionInfo`), which is not yet ported; until it is, these test what
//! mkoptions.py generates and the files it uses, with values from the
//! reference binary where it shows them.

use eikon::base::exception::catch;
use eikon::options::{self, ModelUninterpPrintMode, SafeMode, printer};
use eikon::{Language, OptionException, Options, language};

use crate::ASSERT_DEATH;

#[test]
fn defaults() {
    let opts = Options::default();
    // A safe build starts, and stays, in safe mode (`(get-option :safe-mode)`
    // prints `safe`).
    assert_eq!(opts.base().safeMode, SafeMode::SAFE);
    assert!(!opts.base().safeModeWasSetByUser);
    assert_eq!(opts.printer().dagThresh, 1);
    assert_eq!(opts.printer().nodeDepth, -1);
    assert_eq!(opts.printer().outputLanguage, Language::LANG_AUTO);
    assert_eq!(
        opts.printer().modelUninterpPrint,
        ModelUninterpPrintMode::None
    );
    assert_eq!(opts.base().out.to_string(), "stdout");
    assert_eq!(opts.base().err.to_string(), "stderr");
    assert_eq!(opts.base().r#in.to_string(), "stdin");
    assert!(opts.base().outputTagHolder.iter().all(|t| !t));
    assert_eq!(
        opts.base().outputTagHolder.len(),
        options::OutputTag::__MAX_VALUE as usize + 1
    );
    assert_eq!(opts.driver().filename, "");
}

#[test]
fn write_and_copy() {
    let mut a = Options::default();
    a.write_printer().dagThresh = 0;
    a.write_printer().dagThreshWasSetByUser = true;
    a.write_base().outputTagHolder[options::OutputTag::INST as usize] = true;
    let mut b = Options::default();
    b.copyValues(&a);
    assert_eq!(b.printer().dagThresh, 0);
    assert!(b.printer().dagThreshWasSetByUser);
    assert!(b.base().outputTagHolder[options::OutputTag::INST as usize]);
    // The copy is of the values: changing one does not change the other.
    a.write_printer().dagThresh = 7;
    assert_eq!(b.printer().dagThresh, 0);
}

#[test]
fn long_names() {
    assert_eq!(printer::longName::dagThresh, "dag-thresh");
    assert_eq!(printer::longName::nodeDepth, "expr-depth");
    assert_eq!(options::base::longName::r#in, "in");
    assert_eq!(options::base::longName::safeMode, "safe-mode");
}

#[test]
fn modes() {
    for m in [
        ModelUninterpPrintMode::DeclSortAndFun,
        ModelUninterpPrintMode::DeclFun,
        ModelUninterpPrintMode::Datatype,
        ModelUninterpPrintMode::None,
    ] {
        assert_eq!(options::stringToModelUninterpPrintMode(&m.to_string()), m);
    }
    assert_eq!(ModelUninterpPrintMode::Datatype.to_string(), "dt");
    assert_eq!(
        ModelUninterpPrintMode::__MAX_VALUE,
        ModelUninterpPrintMode::None
    );
    assert_eq!(SafeMode::SAFE.to_string(), "safe");
    // As `cvc5 --model-u-print=foo` reports it.
    match catch(|| options::stringToModelUninterpPrintMode("foo")) {
        Ok(m) => panic!("parsed foo as {m}"),
        Err(t) => {
            assert!(t.is::<OptionException>());
            assert_eq!(
                t.what(),
                "Error in option parsing: unknown option for --model-u-print: `foo'.  \
                 Try --model-u-print=help."
            );
            assert_eq!(
                t.get::<OptionException>().unwrap().getRawMessage(),
                "unknown option for --model-u-print: `foo'.  Try --model-u-print=help."
            );
        }
    }
}

#[test]
fn mode_help() {
    // As `cvc5 --model-u-print=help` prints it, before it exits with 1.
    ASSERT_DEATH!(
        1,
        options::stringToModelUninterpPrintMode("help"),
        "\n  uninterpreted elements in models printing modes.\n\
         Available modes for --model-u-print are:\n\
         + decl-sort-and-fun\n"
    );
}

#[test]
fn languages() {
    assert_eq!(Language::LANG_AUTO as i32, -1);
    assert_eq!(Language::LANG_SMTLIB_V2_6 as i32, 0);
    for (name, lang) in [
        ("smt2", Language::LANG_SMTLIB_V2_6),
        ("LANG_SMTLIB_V2", Language::LANG_SMTLIB_V2_6),
        ("sygus2", Language::LANG_SYGUS_V2),
        ("ast", Language::LANG_AST),
        ("auto", Language::LANG_AUTO),
    ] {
        assert_eq!(language::toLanguage(name), lang);
        // What is printed is read back.
        assert_eq!(language::toLanguage(&lang.to_string()), lang);
    }
    assert!(language::isLangSmt2(Language::LANG_SMTLIB_V2_6));
    assert!(!language::isLangSmt2(Language::LANG_SYGUS_V2));
    assert!(language::isLangSygus(Language::LANG_SYGUS_V2));
    assert_eq!(Language::LANG_MAX.to_string(), "undefined_language");
    match catch(|| language::toLanguage("foo")) {
        Ok(l) => panic!("parsed foo as {l}"),
        Err(t) => assert_eq!(t.what(), "Error in option parsing: unknown language `foo'"),
    }
}

/// eikon prints the AST language as `LANG_AST`, where cvc5 prints
/// `undefined_language` (docs/cvc5-changes.md, "`get-option` prints the AST
/// output language as `undefined_language`"), and has no `smt2-tptp`, which
/// cvc5 accepts and then cannot print (docs/cvc5-changes.md, "The output
/// language `smt2-tptp` aborts at its first output").
#[test]
fn language_cvc5_gets_wrong() {
    assert_eq!(Language::LANG_AST.to_string(), "LANG_AST");
    match catch(|| language::toLanguage("smt2-tptp")) {
        Ok(l) => panic!("parsed smt2-tptp as {l}"),
        Err(t) => assert_eq!(
            t.what(),
            "Error in option parsing: unknown language `smt2-tptp'"
        ),
    }
}
