//! Tests of src/theory/quantifiers/{extended_rewrite,term_util}.rs, which have
//! no unit tests of their own in cvc5. sequences_rewriter_white.rs has cvc5's
//! tests of the extended rewriter on strings, and `scripts/compare-nodes
//! --extended-rewriter` compares both with cvc5's.

use eikon::expr::node_algorithm::{getSubtermsKind, getSubtermsKinds};
use eikon::options::theory_options::TheoryOfMode;
use eikon::theory::quantifiers::term_util::TermUtil;
use eikon::theory::rewriter::Rewriter;
use eikon::theory::theory::Theory;
use eikon::theory::theory_id::*;
use eikon::util::hash::HashSet;
use eikon::{Kind, Node, NodeManager, Rational};
use std::collections::BTreeMap;

use super::sequences_rewriter_white::with_rewriter;

fn booleans<const N: usize>(nm: &NodeManager, names: [&str; N]) -> [Node; N] {
    names.map(|name| NodeManager::mkBoundVar(name, &nm.booleanType()))
}

fn integers<const N: usize>(nm: &NodeManager, names: [&str; N]) -> [Node; N] {
    names.map(|name| NodeManager::mkBoundVar(name, &nm.integerType()))
}

/// What the aggressive extended rewriter makes of n, in SMT-LIB.
fn ext(rr: &Rewriter, n: &Node) -> String {
    rr.extendedRewrite(n, None).toString()
}

/// An equality of two clauses where one's atoms are among the other's is
/// simplified whichever was made first. cvc5 misses it when the larger one was
/// (docs/cvc5-changes.md, "Subsumption in an equality chain depends on which
/// clause is older").
#[test]
fn eq_chain_subsumption_in_any_order() {
    for larger_first in [false, true] {
        with_rewriter(|test, nm| {
            let [x, y, z] = booleans(nm, ["x", "y", "z"]);
            let small = || nm.mkNode(Kind::OR, (&x, &y));
            let large = || nm.mkNode(Kind::OR, (&x, &y, &z));
            let (s, l) = if larger_first {
                let l = large();
                (small(), l)
            } else {
                let s = small();
                (s, large())
            };
            assert_eq!(s < l, !larger_first);
            for eq in [
                nm.mkNode(Kind::EQUAL, (&s, &l)),
                nm.mkNode(Kind::EQUAL, (&l, &s)),
            ] {
                assert_eq!(ext(&test.rr, &eq), "(or x y (not z))");
                // this rewrite is aggressive
                assert_eq!(
                    test.rr.extendedRewrite(&eq, Some(false)).getKind(),
                    Kind::EQUAL
                );
            }
        });
    }
}

/// The examples of the comments of extendedRewriteEqChain, extendedRewriteBcp,
/// extendedRewriteFactoring and extendedRewriteEqRes.
#[test]
fn boolean_rewrites() {
    with_rewriter(|test, nm| {
        let [a, b, c] = booleans(nm, ["a", "b", "c"]);
        let n = |k, ns: &[&Node]| nm.mkNode(k, ns.iter().map(|n| (*n).clone()).collect::<Vec<_>>());
        let not = |x: &Node| n(Kind::NOT, &[x]);

        // A = ( A = B ) ---> B
        let e = n(Kind::EQUAL, &[&a, &n(Kind::EQUAL, &[&a, &b])]);
        assert_eq!(ext(&test.rr, &e), "b");
        // A = ( A & B ) ---> ~A | B
        let e = n(Kind::EQUAL, &[&a, &n(Kind::AND, &[&a, &b])]);
        assert_eq!(ext(&test.rr, &e), "(or b (not a))");
        // ~( A & B ) is put in negation normal form
        let e = not(&n(Kind::AND, &[&a, &n(Kind::OR, &[&b, &c])]));
        assert_eq!(ext(&test.rr, &e), "(or (not a) (and (not b) (not c)))");
        // ( A | B ) & ~A ---> B & ~A
        let e = n(Kind::AND, &[&n(Kind::OR, &[&a, &b]), &not(&a)]);
        assert_eq!(ext(&test.rr, &e), "(and b (not a))");
        // ( A | B ) & ( A | C ) ---> A | ( B & C )
        let e = n(
            Kind::AND,
            &[&n(Kind::OR, &[&a, &b]), &n(Kind::OR, &[&a, &c])],
        );
        assert_eq!(ext(&test.rr, &e), "(or a (and b c))");
    });
}

/// Conditions are used in the branches, and ite is pulled out of terms.
#[test]
fn ite_rewrites() {
    with_rewriter(|test, nm| {
        let [b] = booleans(nm, ["b"]);
        let [x, y, z] = integers(nm, ["x", "y", "z"]);
        let int = |i: i32| nm.mkConstInt(&Rational::from(i));
        let three = int(3);
        let eq = nm.mkNode(Kind::EQUAL, (&x, &three));
        // ite( x = 3, x, y ) ---> ite( x = 3, 3, y )
        let e = nm.mkNode(Kind::ITE, (&eq, &x, &y));
        assert_eq!(ext(&test.rr, &e), "(ite (= x 3) 3 y)");
        // ite( x = 3, 2 * x, 6 ) ---> 6
        let twice = nm.mkNode(Kind::MULT, (&int(2), &x));
        let e = nm.mkNode(Kind::ITE, (&eq, &twice, &int(6)));
        assert_eq!(ext(&test.rr, &e), "6");
        // nested conditions merge
        let inner = nm.mkNode(Kind::ITE, (&b, &y, &z));
        let e = nm.mkNode(Kind::ITE, (&b, &x, &inner));
        assert_eq!(ext(&test.rr, &e), "(ite b x z)");
        // 3 = ite( b, 3, y ) is pulled apart: b | y = 3
        let ite = nm.mkNode(Kind::ITE, (&b, &three, &y));
        let e = nm.mkNode(Kind::EQUAL, (&three, &ite));
        let r = test.rr.extendedRewrite(&e, None);
        assert_eq!(r.getKind(), Kind::OR);
        assert_eq!(r.getNumChildren(), 2);
    });
}

/// r = s + ite( b, to_int( r - s ), i ) is not solved for the Int ite, as this
/// would round r - s. cvc5 makes it b | i = to_int( r - s ), which also holds
/// where r - s is not an integer (docs/cvc5-changes.md, "Integer isolation
/// floors a Real expression and weakens an equality").
#[test]
fn int_ite_in_a_real_equality() {
    with_rewriter(|test, nm| {
        let [b] = booleans(nm, ["b"]);
        let [i] = integers(nm, ["i"]);
        let [r, s] = ["r", "s"].map(|x| NodeManager::mkBoundVar(x, &nm.realType()));
        let floor = nm.mkNode(Kind::TO_INTEGER, nm.mkNode(Kind::SUB, (&r, &s)));
        let ite = nm.mkNode(Kind::ITE, (&b, &floor, &i));
        let sum = nm.mkNode(Kind::ADD, (&s, &nm.mkNode(Kind::TO_REAL, &ite)));
        let e = nm.mkNode(Kind::EQUAL, (&r, &sum));
        let x = test.rr.extendedRewrite(&e, None);
        assert_eq!(x.getKind(), Kind::EQUAL, "{}", x.toString());
        // b, r = 0.5, s = 0 and i = 0 falsify both
        let vars = [b, i, r, s];
        let values = [
            nm.mkConst(&true),
            nm.mkConstInt(&Rational::from(0)),
            nm.mkConstReal(&Rational::new_frac(1, 2)),
            nm.mkConstReal(&Rational::from(0)),
        ];
        for n in [&e, &x] {
            let v = n.substitute_iter(&vars, &values, None);
            assert_eq!(test.rr.rewrite(&v), nm.mkConst(&false));
        }
    });
}

/// An extended normal form is kept for each of the two modes, and is its own.
#[test]
fn normal_forms_are_cached_apart() {
    with_rewriter(|test, nm| {
        let [a, b, c] = booleans(nm, ["a", "b", "c"]);
        let ab = nm.mkNode(Kind::OR, (&a, &b));
        let ac = nm.mkNode(Kind::OR, (&a, &c));
        let e = nm.mkNode(Kind::AND, (&ab, &ac));
        let plain = test.rr.extendedRewrite(&e, Some(false));
        let aggressive = test.rr.extendedRewrite(&e, Some(true));
        assert_eq!(plain, e);
        assert_eq!(aggressive.getKind(), Kind::OR);
        assert_eq!(test.rr.extendedRewrite(&e, Some(false)), plain);
        assert_eq!(test.rr.extendedRewrite(&e, None), aggressive);
        assert_eq!(test.rr.extendedRewrite(&aggressive, None), aggressive);
    });
}

#[test]
fn term_util_negation_and_values() {
    with_rewriter(|_, nm| {
        let [a, b] = booleans(nm, ["a", "b"]);
        let na = TermUtil::mkNegate(Kind::NOT, &a);
        assert_eq!(na, a.notNode());
        assert_eq!(TermUtil::mkNegate(Kind::NOT, &na), a);
        let e = nm.mkNode(Kind::AND, (&na, &b));
        assert_eq!(TermUtil::simpleNegate(&e).toString(), "(or a (not b))");

        let (bt, vt, it) = (nm.booleanType(), nm.mkBitVectorType(4), nm.integerType());
        // pol ? maximum : minimum
        assert_eq!(TermUtil::mkTypeConst(&bt, true), nm.mkConst(&true));
        assert_eq!(TermUtil::mkTypeConst(&bt, false), nm.mkConst(&false));
        assert_eq!(TermUtil::mkTypeConst(&vt, true).toString(), "#b1111");
        assert_eq!(TermUtil::mkTypeConst(&vt, false).toString(), "#b0000");
        assert_eq!(TermUtil::mkTypeValue(&vt, -1).toString(), "#b1111");
        assert_eq!(TermUtil::mkTypeValue(&it, -1).toString(), "(- 1)");
        assert!(TermUtil::mkTypeMaxValue(&it).isNull());

        // n-ary is asked for only where a kind can be binary only
        assert!(TermUtil::isAssoc(Kind::SET_UNION, None));
        assert!(!TermUtil::isAssoc(Kind::SET_UNION, Some(true)));
        assert!(TermUtil::isComm(Kind::EQUAL, None));
        assert!(!TermUtil::isAssoc(Kind::EQUAL, None));
        assert!(!TermUtil::isNonAdditive(Kind::ADD));

        let [x] = integers(nm, ["x"]);
        assert_eq!(TermUtil::ensureType(&x, &it), x);
        let r = TermUtil::ensureType(&x, &nm.realType());
        assert_eq!(r.getKind(), Kind::TO_REAL);
        assert!(TermUtil::ensureType(&x, &bt).isNull());
    });
}

#[test]
fn theory_of_and_leaves() {
    with_rewriter(|_, nm| {
        let [x, y] = integers(nm, ["x", "y"]);
        let sum = nm.mkNode(Kind::ADD, (&x, &y));
        let eq = nm.mkNode(Kind::EQUAL, (&x, &y));
        let (types, terms) = (
            TheoryOfMode::THEORY_OF_TYPE_BASED,
            TheoryOfMode::THEORY_OF_TERM_BASED,
        );
        assert_eq!(<dyn Theory>::theoryOf_node(&sum, None, None), THEORY_ARITH);
        // a variable belongs to the theory of its type, or to UF
        assert_eq!(
            <dyn Theory>::theoryOf_node(&x, Some(types), None),
            THEORY_ARITH
        );
        assert_eq!(
            <dyn Theory>::theoryOf_node(&x, Some(terms), None),
            THEORY_UF
        );
        // an equality goes by its sides
        assert_eq!(<dyn Theory>::theoryOf_node(&eq, None, None), THEORY_ARITH);
        assert_eq!(
            <dyn Theory>::theoryOf_node(&eq, Some(terms), None),
            THEORY_UF
        );
        // the owner of uninterpreted sorts
        let u = NodeManager::mkBoundVar("u", &nm.mkRawSymbolType("U"));
        assert_eq!(<dyn Theory>::theoryOf_node(&u, None, None), THEORY_UF);
        assert_eq!(
            <dyn Theory>::theoryOf_node(&u, None, Some(THEORY_ARRAYS)),
            THEORY_ARRAYS
        );

        assert!(<dyn Theory>::isLeafOf(&x, THEORY_ARITH, None));
        assert!(!<dyn Theory>::isLeafOf(&sum, THEORY_ARITH, None));
        assert!(<dyn Theory>::isLeafOf(&sum, THEORY_BV, None));
    });
}

#[test]
fn subterms_of_a_kind() {
    with_rewriter(|_, nm| {
        let [x, y, z] = integers(nm, ["x", "y", "z"]);
        let inner = nm.mkNode(Kind::NONLINEAR_MULT, (&x, &y));
        let sum = nm.mkNode(Kind::ADD, (&inner, &z));
        let outer = nm.mkNode(Kind::NONLINEAR_MULT, (&sum, &z));

        let mut ts = HashSet::default();
        getSubtermsKind(Kind::NONLINEAR_MULT, &outer, &mut ts, None);
        assert_eq!(ts, HashSet::from_iter([inner.clone(), outer.clone()]));
        ts.clear();
        getSubtermsKind(Kind::NONLINEAR_MULT, &outer, &mut ts, Some(false));
        assert_eq!(ts, HashSet::from_iter([outer.clone()]));

        let mut all = BTreeMap::new();
        let ks = HashSet::from_iter([Kind::ADD, Kind::ITE]);
        getSubtermsKinds(&ks, &outer, &mut all, None);
        assert_eq!(all[&Kind::ADD], HashSet::from_iter([sum]));
        // a kind that does not occur has an entry too
        assert!(all[&Kind::ITE].is_empty());
    });
}
