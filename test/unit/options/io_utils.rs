//! eikon: no counterpart in cvc5, which tests io_utils only through what
//! it prints. These test that a stream carries the printer's options as
//! cvc5's `iword`s do: the defaults on a fresh stream, a value applied to one
//! stream and not to another, `setDefault*`, and `Scope`.

use eikon::Language;
use eikon::NodeManager;
use eikon::base::ostream::{ostream, stringstream};
use eikon::options::ModelUninterpPrintMode;
use eikon::options::io_utils as ioutils;

#[test]
fn defaults() {
    let mut ss = stringstream::new();
    assert_eq!(ioutils::getDagThresh(&mut ss), 1);
    assert_eq!(ioutils::getNodeDepth(&mut ss), -1);
    assert_eq!(ioutils::getOutputLanguage(&mut ss), Language::LANG_AUTO);
    assert_eq!(
        ioutils::getModelUninterpPrint(&mut ss),
        ModelUninterpPrintMode::None
    );
    assert!(!ioutils::getPrintArithLitToken(&mut ss));
}

#[test]
fn apply() {
    let mut ss = stringstream::new();
    let mut other = stringstream::new();
    ioutils::applyDagThresh(&mut ss, 0);
    ioutils::applyNodeDepth(&mut ss, -1);
    ioutils::applyOutputLanguage(&mut ss, Language::LANG_AST);
    ioutils::applyModelUninterpPrint(&mut ss, ModelUninterpPrintMode::Datatype);
    ioutils::applyPrintArithLitToken(&mut ss, true);
    assert_eq!(ioutils::getDagThresh(&mut ss), 0);
    assert_eq!(ioutils::getNodeDepth(&mut ss), -1);
    assert_eq!(ioutils::getOutputLanguage(&mut ss), Language::LANG_AST);
    assert_eq!(
        ioutils::getModelUninterpPrint(&mut ss),
        ModelUninterpPrintMode::Datatype
    );
    assert!(ioutils::getPrintArithLitToken(&mut ss));
    // another stream keeps the defaults
    assert_eq!(ioutils::getDagThresh(&mut other), 1);
    assert_eq!(ioutils::getOutputLanguage(&mut other), Language::LANG_AUTO);
}

#[test]
fn setDefault() {
    let mut applied = stringstream::new();
    ioutils::applyDagThresh(&mut applied, 3);
    ioutils::setDefaultDagThresh(7);
    let mut fresh = stringstream::new();
    assert_eq!(ioutils::getDagThresh(&mut fresh), 7);
    // a stream with a value of its own keeps it
    assert_eq!(ioutils::getDagThresh(&mut applied), 3);
    ioutils::setDefaultDagThresh(1);
}

#[test]
fn Scope() {
    let mut ss = stringstream::new();
    ioutils::applyDagThresh(&mut ss, 5);
    {
        let mut scope = ioutils::Scope::new(&mut ss);
        ioutils::applyDagThresh(&mut *scope, 0);
        ioutils::applyOutputLanguage(&mut *scope, Language::LANG_AST);
        assert_eq!(ioutils::getDagThresh(&mut *scope), 0);
        let _ = scope.write_str("x");
    }
    assert_eq!(ioutils::getDagThresh(&mut ss), 5);
    // restored to the value it read, the default
    assert_eq!(ioutils::getOutputLanguage(&mut ss), Language::LANG_AUTO);
    assert_eq!(ss.str(), "x");
}

#[test]
fn typeToStream() {
    // TypeNode::toStream prints with a DAG threshold of 0 and restores the
    // stream's own
    let nm = NodeManager::new();
    let mut ss = stringstream::new();
    ioutils::applyDagThresh(&mut ss, 3);
    nm.integerType().toStream(&mut ss);
    assert_eq!(ioutils::getDagThresh(&mut ss), 3);
    assert!(!ss.str().is_empty());
}

#[test]
fn iword() {
    let mut ss = stringstream::new();
    let i = eikon::base::ostream::xalloc();
    let j = eikon::base::ostream::xalloc();
    assert_ne!(i, j);
    assert_eq!(*ss.iword(i), 0);
    *ss.iword(i) = 42;
    assert_eq!(*ss.iword(i), 42);
    assert_eq!(*ss.iword(j), 0);
}
