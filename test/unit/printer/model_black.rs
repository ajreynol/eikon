//! eikon: no counterpart in cvc5, whose unit tests print models and unsat
//! cores only through the API's `Solver` (test/unit/api/cpp/
//! api_solver_black.cpp), which waits for the `SolverEngine`. What the
//! printers print for an `smt::Model` and an `UnsatCore`, as cvc5's binary
//! prints them for
//!
//! ```text
//! (set-logic ALL)
//! (set-option :produce-models true)
//! (declare-sort U 0)
//! (declare-fun x () Int)
//! (declare-fun u () U)
//! (declare-fun |a b| () Bool)
//! (assert (= x 3))
//! (assert |a b|)
//! (check-sat)
//! (get-model)
//! ```
//!
//! with `--model-u-print` of each mode, and with `--output-lang=ast`; and for
//! an unsat core of assertions named `a1` and `|x y|`, with and without
//! `--print-cores-full`. scripts/compare-nodes compares the printers of
//! models and unsat cores with cvc5's on random ones.

use eikon::base::ostream::stringstream;
use eikon::options::io_utils;
use eikon::options::printer_options::ModelUninterpPrintMode;
use eikon::smt::model::Model;
use eikon::{
    Integer, Kind, Language, Node, NodeManager, Rational, SkolemFlags, UninterpretedSortValue,
    UnsatCore, stream,
};

use crate::test_smt::TestSmt;

/// The model of the script above.
fn model(t: &TestSmt) -> Model {
    let nm: &NodeManager = &t.d_nodeManager;
    let sm = t.d_skolemManager();
    let flags = Some(SkolemFlags::SKOLEM_EXACT_NAME);
    let sortU = nm.mkSort_name("U", None);
    let x = sm.mkDummySkolem("x", &nm.integerType(), flags);
    let u = sm.mkDummySkolem("u", &sortU, flags);
    let ab = sm.mkDummySkolem("a b", &nm.booleanType(), flags);
    let u0 = nm.mkConst(&UninterpretedSortValue::new(&sortU, &Integer::from(0)));
    let mut m = Model::new(true, "");
    m.addDeclarationSort(sortU, std::slice::from_ref(&u0));
    m.addDeclarationTerm(x, nm.mkConstInt(&Rational::from(3)));
    m.addDeclarationTerm(u, u0);
    m.addDeclarationTerm(ab, nm.mkConst(&true));
    m
}

fn print(m: &Model, lang: Language, mode: ModelUninterpPrintMode) -> String {
    let mut ss = stringstream::new();
    io_utils::applyOutputLanguage(&mut ss, lang);
    io_utils::applyModelUninterpPrint(&mut ss, mode);
    stream!(&mut ss, m);
    ss.str()
}

#[test]
fn model_smt2() {
    let t = TestSmt::SetUp();
    let m = model(&t);
    let smt2 = Language::LANG_SMTLIB_V2_6;
    let terms = "(define-fun x () Int 3)\n\
                 (define-fun u () U (as @U_0 U))\n\
                 (define-fun |a b| () Bool true)\n\
                 )\n";
    assert_eq!(
        print(&m, smt2, ModelUninterpPrintMode::None),
        format!("(\n; cardinality of U is 1\n; rep: (as @U_0 U)\n{terms}")
    );
    assert_eq!(
        print(&m, smt2, ModelUninterpPrintMode::DeclSortAndFun),
        format!("(\n; cardinality of U is 1\n(declare-sort U 0)\n(declare-fun @U_0 () U)\n{terms}")
    );
    assert_eq!(
        print(&m, smt2, ModelUninterpPrintMode::DeclFun),
        format!("(\n; cardinality of U is 1\n(declare-fun @U_0 () U)\n{terms}")
    );
    assert_eq!(
        print(&m, smt2, ModelUninterpPrintMode::Datatype),
        format!("(\n(declare-datatype U ((@U_0)))\n{terms}")
    );
}

#[test]
fn model_ast() {
    let t = TestSmt::SetUp();
    let m = model(&t);
    assert_eq!(
        print(&m, Language::LANG_AST, ModelUninterpPrintMode::None),
        "Model(\n\
         (U((UNINTERPRETED_SORT_VALUE @U_0)))\n\
         (x (CONST_INTEGER 3))\n\
         (u (UNINTERPRETED_SORT_VALUE @U_0))\n\
         (a b (CONST_BOOLEAN 1))\n\
         )\n"
    );
}

/// A model prints its terms without lets, whatever the stream's threshold,
/// and leaves the threshold as it was.
#[test]
fn model_no_lets() {
    let t = TestSmt::SetUp();
    let nm: &NodeManager = &t.d_nodeManager;
    let sm = t.d_skolemManager();
    let flags = Some(SkolemFlags::SKOLEM_EXACT_NAME);
    let y = sm.mkDummySkolem("y", &nm.integerType(), flags);
    let z = sm.mkDummySkolem("z", &nm.integerType(), flags);
    let yz = nm.mkNode(Kind::ADD, (&y, &z));
    let v = nm.mkNode(Kind::MULT, (&yz, &yz));
    let mut m = Model::new(false, "input.smt2");
    m.addDeclarationTerm(y.clone(), v.clone());
    assert!(!m.isKnownSat());
    assert_eq!(m.getInputName(), "input.smt2");
    let mut ss = stringstream::new();
    io_utils::applyDagThresh(&mut ss, 1);
    stream!(&mut ss, m);
    assert_eq!(
        ss.str(),
        "(\n(define-fun y () Int (* (+ y z) (+ y z)))\n)\n"
    );
    ss.str_string("");
    stream!(&mut ss, v);
    assert_eq!(ss.str(), "(let ((_let_1 (+ y z))) (* _let_1 _let_1))");
}

#[test]
fn unsat_core() {
    let t = TestSmt::SetUp();
    let nm: &NodeManager = &t.d_nodeManager;
    let sm = t.d_skolemManager();
    let p = sm.mkDummySkolem("p", &nm.booleanType(), Some(SkolemFlags::SKOLEM_EXACT_NAME));
    let notp = nm.mkNode(Kind::NOT, &p);
    let core = UnsatCore::new(&[p.clone(), notp.clone()]);
    assert!(!core.useNames());
    assert_eq!(core.iter().cloned().collect::<Vec<Node>>(), vec![p, notp]);
    let mut ss = stringstream::new();
    stream!(&mut ss, core);
    assert_eq!(ss.str(), "(\np\n(not p)\n)\n");

    let names = UnsatCore::new_names(&["a1".to_string(), "x y".to_string()]);
    assert!(names.useNames());
    assert_eq!(names.getCoreNames(), &["a1", "x y"]);
    let mut ss = stringstream::new();
    stream!(&mut ss, names);
    assert_eq!(ss.str(), "(\na1\n|x y|\n)\n");

    // the AST printer prints the assertions as commands
    let mut ss = stringstream::new();
    io_utils::applyOutputLanguage(&mut ss, Language::LANG_AST);
    stream!(&mut ss, core);
    assert_eq!(ss.str(), "Assert(p)\n\nAssert((NOT p))\n\n");
}
