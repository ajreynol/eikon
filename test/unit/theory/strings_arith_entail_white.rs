//! ArithEntail regressions and semantic checks; no upstream test counterpart.

use std::rc::Rc;

use eikon::expr::sequence::Sequence;
use eikon::theory::evaluator::Evaluator;
use eikon::theory::strings::arith_entail::ArithEntail;
use eikon::theory::strings::{Word, utils};
use eikon::{Kind, NodeManager, Rational, String};

#[test]
fn kind_search_visits_operators_and_preserves_the_shared_visited_contract() {
    use eikon::expr::node_algorithm::{hasSubtermKind, hasSubtermKinds, hasSubtermKinds_visited};
    use eikon::util::hash::HashSet;
    let nm = NodeManager::new();
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let op = nm.mkConst(&eikon::Divisible::new(&eikon::Integer::from(2)));
    let n = nm.mkNode(&op, &x);
    assert!(hasSubtermKind(op.getKind(), &n));
    assert!(!hasSubtermKind(Kind::STRING_LENGTH, &n));
    assert!(!hasSubtermKinds(&HashSet::default(), &n));
    let ks = HashSet::from_iter([Kind::BOUND_VARIABLE, op.getKind()]);
    let mut visited = HashSet::default();
    assert_eq!(
        hasSubtermKinds_visited(&ks, &n, &mut visited),
        Kind::BOUND_VARIABLE
    );
    assert!(visited.contains(&*n));
    assert!(!visited.contains(&*x)); // the matching node is not inserted
    assert_eq!(
        hasSubtermKinds_visited(&ks, &n, &mut visited),
        Kind::UNDEFINED_KIND
    );
    assert!(hasSubtermKinds(&ks, &n));
}

#[test]
fn recursive_entailment_stops_when_rewriting_restores_the_original_product() {
    use eikon::theory::arith::arith_rewriter::ArithRewriter;
    use eikon::theory::builtin::theory_builtin_rewriter::TheoryBuiltinRewriter;
    use eikon::theory::rewriter::Rewriter;
    use eikon::theory::theory_id::*;
    let nm = NodeManager::new();
    let builtin = Rc::new(TheoryBuiltinRewriter::new(&nm));
    let arith = Rc::new(ArithRewriter::new(&nm, &std::rc::Weak::new()));
    let rr = Rewriter::new(&nm);
    for i in 0..THEORY_LAST.0 {
        rr.registerTheoryRewriter(TheoryId(i), Some(builtin.clone()));
    }
    rr.registerTheoryRewriter(THEORY_ARITH, Some(arith.clone()));
    let ae = ArithEntail::new(&nm, Some(&rr), Some(true));
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let y = NodeManager::mkBoundVar("y", &nm.integerType());
    let p = nm.mkNode(Kind::NONLINEAR_MULT, (&x, &y));
    for _ in 0..2 {
        assert!(ae.findApprox(&p, None).isNull());
        assert!(!ae.check_zero(&p, None, None));
    }
}

#[test]
fn length_introduction_flattens_words_and_preserves_operators() {
    let nm = NodeManager::new();
    let ae = ArithEntail::new(&nm, None, None);
    let x = NodeManager::mkBoundVar("x", &nm.stringType());
    let y = NodeManager::mkBoundVar("y", &nm.stringType());
    let unicode = nm.mkConst(&String::new(vec![0x1f642, 0, 0x30000]));
    assert_eq!(Word::getLength(&unicode), 3);
    let three = nm.mkConstInt(&Rational::from(3));
    let empty = Word::mkEmptyWord(&nm.stringType());
    let nested = nm.mkNode(Kind::STRING_CONCAT, (&x, &unicode));
    let word = nm.mkNode(Kind::STRING_CONCAT, (&nested, &empty, &y));
    let len = nm.mkNode(Kind::STRING_LENGTH, &word);
    assert_eq!(
        ae.rewriteLengthIntro(&len, None),
        nm.mkNode(
            Kind::ADD,
            (
                nm.mkNode(Kind::STRING_LENGTH, &x),
                &three,
                nm.mkNode(Kind::STRING_LENGTH, &y)
            )
        )
    );
    let mut cc = vec![y.clone()];
    utils::getConcat(&word, &mut cc);
    assert_eq!(cc, vec![y.clone(), nested, empty, y]);
    utils::getConcat(&x, &mut cc);
    assert_eq!(cc.last(), Some(&x));
    let seq = nm.mkConst(&Sequence::new(
        &nm.integerType(),
        &[three.clone(), three.clone()],
    ));
    assert_eq!(Word::getLength(&seq), 2);
    assert_eq!(
        ae.rewriteLengthIntro(&nm.mkNode(Kind::STRING_LENGTH, &seq), None),
        nm.mkConstInt(&Rational::from(2))
    );
    let op = nm.mkConst(&eikon::Divisible::new(&eikon::Integer::from(2)));
    let atom = nm.mkNode(&op, &len);
    let result = ae.rewriteLengthIntro(&atom, None);
    assert_eq!(result.getOperator(), op);
    assert_eq!(result[0], *ae.rewriteLengthIntro(&len, None));
}

#[test]
fn predicates_distinguish_strictness_unknowns_and_explanations() {
    let nm = NodeManager::new();
    let ae = ArithEntail::new(&nm, None, Some(true));
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let s = NodeManager::mkBoundVar("s", &nm.stringType());
    let len = nm.mkNode(Kind::STRING_LENGTH, &s);
    let zero = nm.mkConstInt(&Rational::from(0));
    let one = nm.mkConstInt(&Rational::from(1));
    let minus = nm.mkConstInt(&Rational::from(-1));
    assert!(ae.check(&len, &zero, None, None));
    assert!(!ae.check(&len, &zero, Some(true), None));
    assert!(ae.check(&x, &x, None, None));
    assert!(!ae.check(&x, &x, Some(true), None));
    for _ in 0..2 {
        assert!(ae.findApprox(&x, None).isNull());
        assert!(!ae.check_zero(&x, None, None));
    }
    let mut exp = one.clone();
    let impossible = nm.mkNode(Kind::EQUAL, (&len, &minus));
    assert_eq!(
        ae.rewritePredViaEntailment_exp(&impossible, &mut exp, None),
        nm.mkConst(&false)
    );
    assert_eq!(
        exp,
        nm.mkNode(Kind::SUB, (nm.mkNode(Kind::SUB, (&len, &minus)), &one))
    );
    let same = nm.mkNode(Kind::EQUAL, (nm.mkNode(Kind::ADD, (&len, &zero)), &len));
    assert_eq!(
        ae.rewritePredViaEntailment_exp(&same, &mut exp, None),
        nm.mkConst(&true)
    );
    assert!(exp.isNull());
    let unknown = nm.mkNode(Kind::GEQ, (&x, &zero));
    assert!(
        ae.rewritePredViaEntailment_exp(&unknown, &mut exp, None)
            .isNull()
    );
    assert!(exp.isNull());
    let strict = nm.mkNode(Kind::LT, (&x, &len));
    exp = one.clone();
    assert!(
        ae.rewritePredViaEntailment_exp(&strict, &mut exp, None)
            .isNull()
    );
    assert_eq!(exp, one);
    assert_eq!(
        ae.normalizeGeq(&strict),
        nm.mkNode(Kind::GEQ, (&len, nm.mkNode(Kind::ADD, (&x, &one))))
    );
    assert!(
        ae.normalizeGeq(&nm.mkNode(Kind::EQUAL, (&x, &len)))
            .isNull()
    );
}

#[test]
fn constant_bounds_and_removable_summands_preserve_failure_outputs() {
    let nm = NodeManager::new();
    let ae = ArithEntail::new(&nm, None, None);
    let s = NodeManager::mkBoundVar("s", &nm.stringType());
    let t = NodeManager::mkBoundVar("t", &nm.stringType());
    let zero = nm.mkConstInt(&Rational::from(0));
    let one = nm.mkConstInt(&Rational::from(1));
    let len = nm.mkNode(Kind::STRING_LENGTH, &s);
    let other = nm.mkNode(Kind::STRING_LENGTH, &t);
    let literal = nm.mkConst(&String::new_str("ab", None));
    let word = nm.mkNode(Kind::STRING_CONCAT, (&s, &literal));
    for _ in 0..2 {
        assert_eq!(
            ae.getConstantBoundLength(&word, None),
            nm.mkConstInt(&Rational::from(2))
        );
        assert!(ae.getConstantBoundLength(&word, Some(false)).isNull());
        assert_eq!(ae.getConstantBound(&len, None), zero);
        assert!(ae.getConstantBound(&len, Some(false)).isNull());
    }
    let term = ae.rewriteArith(&mut nm.mkNode(Kind::ADD, (&one, &len)));
    assert_eq!(ae.getConstantBound(&term, None), one);
    let mut ys = vec![len.clone(), other.clone(), one.clone()];
    let mut removed = Vec::new();
    assert!(ae.inferZerosInSumGeq(&len, &mut ys, &mut removed));
    assert_eq!(ys, vec![len.clone()]);
    assert_eq!(removed, vec![other.clone(), one]);
    let mut ys = vec![other.clone()];
    removed.clear();
    assert!(!ae.inferZerosInSumGeq(&len, &mut ys, &mut removed));
    assert_eq!(ys, vec![other]);
    assert!(removed.is_empty());
}

#[test]
fn approximation_witnesses_are_nonnegative_lower_bounds_on_concrete_values() {
    let nm = NodeManager::new();
    let s = NodeManager::mkBoundVar("s", &nm.stringType());
    let t = NodeManager::mkBoundVar("t", &nm.stringType());
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let zero = nm.mkConstInt(&Rational::from(0));
    let one = nm.mkConstInt(&Rational::from(1));
    let lens = nm.mkNode(Kind::STRING_LENGTH, &s);
    let lent = nm.mkNode(Kind::STRING_LENGTH, &t);
    let sub = nm.mkNode(
        Kind::STRING_LENGTH,
        nm.mkNode(Kind::STRING_SUBSTR, (&s, &x, &one)),
    );
    let rep = nm.mkNode(
        Kind::STRING_LENGTH,
        nm.mkNode(Kind::STRING_REPLACE, (&s, &t, &s)),
    );
    let idx = nm.mkNode(Kind::STRING_INDEXOF, (&s, &t, &x));
    let stoi = nm.mkNode(Kind::STRING_STOI, &s);
    let itos = nm.mkNode(Kind::STRING_LENGTH, nm.mkNode(Kind::STRING_ITOS, &lens));
    let terms = [
        nm.mkNode(Kind::SUB, (&one, &sub)),
        nm.mkNode(Kind::SUB, (&lens, &sub)),
        nm.mkNode(Kind::ADD, (&idx, &one)),
        nm.mkNode(Kind::SUB, (&lens, &idx)),
        nm.mkNode(Kind::ADD, (&stoi, &one)),
        nm.mkNode(Kind::SUB, (&rep, &lens)),
        nm.mkNode(Kind::SUB, (nm.mkNode(Kind::ADD, (&lens, &lent)), &sub)),
        nm.mkNode(Kind::SUB, (nm.mkNode(Kind::ADD, (&lens, &one)), &itos)),
        nm.mkNode(Kind::SUB, (&itos, &one)),
    ];
    let values: Vec<_> = ["", "a", "ab", "123", "0"]
        .iter()
        .map(|s| nm.mkConst(&String::new_str(s, None)))
        .collect();
    let ev = Evaluator::new(None, None);
    for recursive in [false, true] {
        let ae = ArithEntail::new(&nm, None, Some(recursive));
        for term in &terms {
            let ar = ae.rewriteArith(&mut term.clone());
            let witness = ae.findApprox(&ar, None);
            assert!(!witness.isNull(), "no witness for {}", term.toString());
            assert_eq!(ae.findApprox(&ar, None), witness);
            for sv in &values {
                for tv in &values {
                    for xv in [-2, 0, 1, 4] {
                        let vals = [sv.clone(), tv.clone(), nm.mkConstInt(&Rational::from(xv))];
                        let vars = [s.clone(), t.clone(), x.clone()];
                        let a = ev.eval(&ar, &vars, &vals, None);
                        let b = ev.eval(&witness, &vars, &vals, None);
                        assert!(a.isConst() && b.isConst());
                        assert!(*a.getConst::<Rational>() >= *b.getConst::<Rational>());
                        assert!(*b.getConst::<Rational>() >= *zero.getConst::<Rational>());
                    }
                }
            }
        }
    }
}
