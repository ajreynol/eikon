//! Arithmetic-ordering regressions; no upstream test-file counterpart.

use eikon::theory::arith::rewriter::ordering::{LeafNodeComparator, TermComparator};
use eikon::{Kind, Node, NodeManager, Rational};

fn assert_order(expected: &[Node], compare: impl Fn(&Node, &Node) -> bool) {
    for (i, a) in expected.iter().enumerate() {
        for (j, b) in expected.iter().enumerate() {
            assert_eq!(compare(a, b), i < j, "{a:?} versus {b:?}");
        }
    }
    let mut reversed: Vec<_> = expected.iter().rev().cloned().collect();
    reversed.sort_by(|a, b| {
        if compare(a, b) {
            std::cmp::Ordering::Less
        } else if compare(b, a) {
            std::cmp::Ordering::Greater
        } else {
            std::cmp::Ordering::Equal
        }
    });
    assert_eq!(reversed, expected);
}

#[test]
fn arithmetic_leaves_respect_type_variable_and_id_priority() {
    let nm = NodeManager::new();
    let ivar = NodeManager::mkBoundVar("i", &nm.integerType());
    let rvar = NodeManager::mkBoundVar("r", &nm.realType());
    let rother = nm.mkNode(Kind::NEG, &rvar);
    let iother = nm.mkNode(Kind::NEG, &ivar);
    let rlate = NodeManager::mkBoundVar("r_late", &nm.realType());
    let ilate = NodeManager::mkBoundVar("i_late", &nm.integerType());
    let value = nm.mkConstInt(&Rational::from(7));
    assert_order(
        &[value, rvar, rlate, rother, ivar, ilate, iother],
        |a, b| LeafNodeComparator.call(a, b),
    );
}

#[test]
fn arithmetic_terms_compare_arity_before_sorted_factors() {
    let nm = NodeManager::new();
    let i = NodeManager::mkBoundVar("i", &nm.integerType());
    let r = NodeManager::mkBoundVar("r", &nm.realType());
    let rlate = NodeManager::mkBoundVar("r_late", &nm.realType());
    for kind in [Kind::MULT, Kind::NONLINEAR_MULT] {
        let repeated = nm.mkNode(kind, (&r, &r));
        let two_reals = nm.mkNode(kind, (&r, &rlate));
        let mixed = nm.mkNode(kind, (&r, &i));
        let three = nm.mkNode(kind, (&r, &r, &r));
        let four = nm.mkNode(kind, (&r, &r, &r, &r));
        let value = nm.mkConstReal(&Rational::new_frac(1, 2));
        assert_order(
            &[
                value,
                r.clone(),
                rlate.clone(),
                i.clone(),
                repeated,
                two_reals,
                mixed,
                three,
                four,
            ],
            |a, b| TermComparator.call(a, b),
        );
    }
}
