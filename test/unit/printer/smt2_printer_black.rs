//! Port of test/unit/printer/smt2_printer_black.cpp.
//!
//! The fixture's SolverEngine is not ported (test/unit/test_smt.rs); these
//! tests use only the node manager, and set the output language on the
//! stream as cvc5's do.

use eikon::base::ostream::stringstream;
use eikon::options::io_utils;
use eikon::{Kind, Language, RegExpLoop, RegExpRepeat, String, TNode, stream};

use crate::test_smt::TestSmt;

/// `class TestPrinterBlackSmt2 : public TestSmt`
fn checkToString(n: &TNode, expected: &str) {
    let mut ss = stringstream::new();
    io_utils::applyNodeDepth(&mut ss, -1);
    io_utils::applyOutputLanguage(&mut ss, Language::LANG_SMTLIB_V2_6);
    stream!(&mut ss, n);
    assert_eq!(ss.str(), expected);
}

#[test]
fn regexp_repeat() {
    let t = TestSmt::SetUp();
    let nm = &t.d_nodeManager;
    let n = nm.mkNode(
        &nm.mkConst(&RegExpRepeat::new(5)),
        nm.mkNode(
            Kind::STRING_TO_REGEXP,
            nm.mkConst(&String::new_str("x", None)),
        ),
    );
    checkToString(&n, "((_ re.^ 5) (str.to_re \"x\"))");
}

#[test]
fn regexp_loop() {
    let t = TestSmt::SetUp();
    let nm = &t.d_nodeManager;
    let n = nm.mkNode(
        &nm.mkConst(&RegExpLoop::new(1, 3)),
        nm.mkNode(
            Kind::STRING_TO_REGEXP,
            nm.mkConst(&String::new_str("x", None)),
        ),
    );
    checkToString(&n, "((_ re.loop 1 3) (str.to_re \"x\"))");
}
