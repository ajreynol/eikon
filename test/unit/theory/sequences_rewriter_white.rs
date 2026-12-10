//! Port of test/unit/theory/sequences_rewriter_white.cpp: the two ArithEntail
//! tests. Remaining tests wait for SequencesRewriter/StringsEntail. The fixture
//! borrows the ported rewriters; these cases require no string rewriting.

use eikon::theory::arith::arith_rewriter::ArithRewriter;
use eikon::theory::booleans::theory_bool_rewriter::TheoryBoolRewriter;
use eikon::theory::builtin::theory_builtin_rewriter::TheoryBuiltinRewriter;
use eikon::theory::rewriter::Rewriter;
use eikon::theory::strings::arith_entail::ArithEntail;
use eikon::theory::theory_id::*;
use eikon::{Kind, NodeManager, Rational};

#[test]
fn check_entail_arith() {
    let nm = NodeManager::new();
    let ae = ArithEntail::new(&nm, None, Some(true));
    let z = NodeManager::mkBoundVar("z", &nm.stringType());
    let n = NodeManager::mkBoundVar("n", &nm.integerType());
    let one = nm.mkConstInt(&Rational::from(1));
    let substr_z = nm.mkNode(
        Kind::STRING_LENGTH,
        nm.mkNode(Kind::STRING_SUBSTR, (&z, &n, &one)),
    );
    assert!(ae.check(&one, &substr_z, None, None));
    assert!(!ae.check(&substr_z, &one, None, None));
}

#[test]
fn check_entail_with_with_assumption() {
    let nm = NodeManager::new();
    let builtin = TheoryBuiltinRewriter::new(&nm);
    let boolean = TheoryBoolRewriter::new(&nm);
    let arith = ArithRewriter::new(&nm);
    let mut rr = Rewriter::new(&nm);
    for i in 0..THEORY_LAST.0 {
        rr.registerTheoryRewriter(TheoryId(i), Some(&builtin));
    }
    rr.registerTheoryRewriter(THEORY_BOOL, Some(&boolean));
    rr.registerTheoryRewriter(THEORY_ARITH, Some(&arith));
    let ae = ArithEntail::new(&nm, Some(&rr), Some(true));
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let y = NodeManager::mkBoundVar("y", &nm.stringType());
    let z = NodeManager::mkBoundVar("z", &nm.integerType());
    let zero = nm.mkConstInt(&Rational::from(0));
    let len = nm.mkNode(Kind::STRING_LENGTH, &y);
    let sum = nm.mkNode(Kind::ADD, (&x, &len));
    let eq = rr.rewrite(&nm.mkNode(Kind::EQUAL, (&sum, &zero)));
    assert!(ae.checkWithAssumption(&eq, &zero, &x, Some(false)));
    assert!(!ae.checkWithAssumption(&eq, &zero, &x, Some(true)));
    let eq = rr.rewrite(&nm.mkNode(Kind::EQUAL, (nm.mkNode(Kind::ADD, (&sum, &z)), &zero)));
    assert!(!ae.checkWithAssumption(&eq, &zero, &x, Some(true)));
    let eq = rr.rewrite(&nm.mkNode(Kind::EQUAL, (nm.mkNode(Kind::ADD, (&sum, &len)), &zero)));
    assert!(ae.checkWithAssumption(&eq, &zero, &x, Some(false)));
    let five = nm.mkConstInt(&Rational::from(5));
    let six = nm.mkConstInt(&Rational::from(6));
    let plus_five = nm.mkNode(Kind::ADD, (&x, &five));
    let lt = rr.rewrite(&nm.mkNode(Kind::LT, (&plus_five, &six)));
    assert!(ae.checkWithAssumption(&lt, &zero, &x, Some(false)));
    assert!(!ae.checkWithAssumption(&lt, &zero, &x, Some(true)));
    let lt = rr.rewrite(&nm.mkNode(Kind::LT, (&plus_five, &five)));
    let neg = nm.mkNode(Kind::NEG, &x);
    assert!(ae.checkWithAssumption(&lt, &neg, &zero, Some(false)));
    assert!(ae.checkWithAssumption(&lt, &zero, &x, Some(false)));
    let lt = rr.rewrite(&nm.mkNode(Kind::LT, (&zero, &x)));
    let len = nm.mkNode(Kind::STRING_LENGTH, nm.mkNode(Kind::STRING_ITOS, &x));
    assert!(ae.checkWithAssumption(&lt, &x, &len, Some(false)));
    assert!(!ae.checkWithAssumptions(&[], &zero, &x, None));
    assert!(ae.checkWithAssumptions(&[nm.mkConst(&true), lt], &x, &len, None));
}
