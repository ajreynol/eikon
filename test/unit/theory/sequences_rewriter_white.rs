//! Port of test/unit/theory/sequences_rewriter_white.cpp.
//!
//! As in cvc5, the normal forms are those of the extended rewriter.
//! `scripts/compare-nodes --strings-rewriter` and `--extended-rewriter` have the
//! same terms.

#![allow(clippy::many_single_char_names)]

use std::rc::Rc;

use eikon::theory::arith::arith_rewriter::ArithRewriter;
use eikon::theory::booleans::theory_bool_rewriter::TheoryBoolRewriter;
use eikon::theory::builtin::theory_builtin_rewriter::TheoryBuiltinRewriter;
use eikon::theory::rewriter::Rewriter;
use eikon::theory::strings::arith_entail::ArithEntail;
use eikon::theory::strings::strings_entail::StringsEntail;
use eikon::theory::strings::strings_rewriter::StringsRewriter;
use eikon::theory::theory_id::*;
use eikon::theory::theory_rewriter::TheoryRewriter;
use eikon::util::string::String;
use eikon::{Kind, Node, NodeManager, ProofRewriteRule, Rational, Sequence};

/// The fixture: the rewriters of the theories that occur here, and the
/// entailment utilities, which allow recursive approximations.
pub struct TestTheoryWhiteSequencesRewriter {
    pub rr: Rc<Rewriter>,
    strEntail: Rc<StringsEntail>,
    strRewriter: StringsRewriter,
}

impl TestTheoryWhiteSequencesRewriter {
    fn new(nm: &NodeManager) -> Self {
        let rr = Rewriter::new(nm);
        let builtin = Rc::new(TheoryBuiltinRewriter::new(nm));
        for i in 0..THEORY_LAST.0 {
            rr.registerTheoryRewriter(TheoryId(i), Some(builtin.clone()));
        }
        rr.registerTheoryRewriter(THEORY_BOOL, Some(Rc::new(TheoryBoolRewriter::new(nm))));
        rr.registerTheoryRewriter(
            THEORY_ARITH,
            Some(Rc::new(ArithRewriter::new(nm, &std::rc::Weak::new()))),
        );
        // as the theory of strings makes its own
        let ae = Rc::new(ArithEntail::new(nm, None, Some(false)));
        let se = Rc::new(StringsEntail::new(Some(&rr), &ae));
        let sr = StringsRewriter::new(nm, &ae, &se, None, None);
        rr.registerTheoryRewriter(THEORY_STRINGS, Some(Rc::new(sr)));
        let ae = Rc::new(ArithEntail::new(nm, Some(&rr), Some(true)));
        let strEntail = Rc::new(StringsEntail::new(Some(&rr), &ae));
        let strRewriter = StringsRewriter::new(nm, &ae, &strEntail, None, None);
        Self {
            rr,
            strEntail,
            strRewriter,
        }
    }

    fn inNormalForm(&self, t: &Node) {
        assert_eq!(*t, self.rr.extendedRewrite(t, None));
    }

    fn sameNormalForm(&self, t1: &Node, t2: &Node) {
        assert_eq!(
            self.rr.extendedRewrite(t1, None),
            self.rr.extendedRewrite(t2, None),
            "{} and {}",
            t1.toString(),
            t2.toString()
        );
    }

    fn differentNormalForms(&self, t1: &Node, t2: &Node) {
        assert_ne!(
            self.rr.extendedRewrite(t1, None),
            self.rr.extendedRewrite(t2, None),
            "{} and {}",
            t1.toString(),
            t2.toString()
        );
    }
}

pub fn with_rewriter(f: impl FnOnce(&TestTheoryWhiteSequencesRewriter, &NodeManager)) {
    let nm = NodeManager::new();
    f(&TestTheoryWhiteSequencesRewriter::new(&nm), &nm);
}

/// The application of a kind to nodes.
macro_rules! n {
    ($nm:expr, $k:ident) => {
        $nm.mkNode(Kind::$k, ())
    };
    ($nm:expr, $k:ident, $($a:expr),+) => {
        $nm.mkNode(Kind::$k, &vec![$(Node::clone(&$a)),+])
    };
}

#[test]
fn check_entail_length_one() {
    with_rewriter(|test, nm| {
        let int = |i: i64| nm.mkConstInt(&Rational::from(i));
        let str = |s: &str| nm.mkConst(&String::new_str(s, None));
        let strType = nm.stringType();

        let a = str("A");
        let x = NodeManager::mkBoundVar("x", &strType);
        let zero = int(0);
        let one = int(1);
        let two = int(2);

        assert!(test.strEntail.checkLengthOne(&a, None));
        assert!(test.strEntail.checkLengthOne(&a, Some(true)));

        let substr = n!(nm, STRING_SUBSTR, x, zero, one);
        assert!(test.strEntail.checkLengthOne(&substr, None));
        assert!(!test.strEntail.checkLengthOne(&substr, Some(true)));

        let substr = n!(nm, STRING_SUBSTR, n!(nm, STRING_CONCAT, a, x), zero, one);
        assert!(test.strEntail.checkLengthOne(&substr, None));
        assert!(test.strEntail.checkLengthOne(&substr, Some(true)));

        let substr = n!(nm, STRING_SUBSTR, x, zero, two);
        assert!(!test.strEntail.checkLengthOne(&substr, None));
        assert!(!test.strEntail.checkLengthOne(&substr, Some(true)));
    });
}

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
    let builtin = Rc::new(TheoryBuiltinRewriter::new(&nm));
    let boolean = Rc::new(TheoryBoolRewriter::new(&nm));
    let arith = Rc::new(ArithRewriter::new(&nm, &std::rc::Weak::new()));
    let rr = Rewriter::new(&nm);
    for i in 0..THEORY_LAST.0 {
        rr.registerTheoryRewriter(TheoryId(i), Some(builtin.clone()));
    }
    rr.registerTheoryRewriter(THEORY_BOOL, Some(boolean.clone()));
    rr.registerTheoryRewriter(THEORY_ARITH, Some(arith.clone()));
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

#[test]
fn rewrite_nth() {
    with_rewriter(|test, nm| {
        let int = |i: i64| nm.mkConstInt(&Rational::from(i));
        let intType = nm.integerType();

        let x = NodeManager::mkBoundVar("x", &intType);
        let y = NodeManager::mkBoundVar("y", &intType);
        let z = NodeManager::mkBoundVar("z", &intType);

        let zero = int(0);
        let one = int(1);
        // Position that is greater than the maximum value that can be represented
        // with a uint32_t
        let largePos = int(i64::from(u32::MAX) + 1);

        let s01 = nm.mkConst(&Sequence::new(&intType, &[zero.clone(), one.clone()]));
        let sx = n!(nm, SEQ_UNIT, x);
        let sy = n!(nm, SEQ_UNIT, y);
        let sz = n!(nm, SEQ_UNIT, z);
        let xyz = n!(nm, STRING_CONCAT, sx, sy, sz);

        {
            // Same normal form for:
            //
            // (seq.nth (seq.unit x) 0)
            //
            // x
            let n = n!(nm, SEQ_NTH, sx, zero);
            test.sameNormalForm(&n, &x);
        }

        {
            // Same normal form for:
            //
            // (seq.nth (seq.++ (seq.unit x) (seq.unit y) (seq.unit z)) 0)
            //
            // x
            let n = n!(nm, SEQ_NTH, xyz, zero);
            test.sameNormalForm(&n, &x);
        }

        {
            // Same normal form for:
            //
            // (seq.nth (seq.++ (seq.unit x) (seq.unit y) (seq.unit z)) 0)
            //
            // x
            let n = n!(nm, SEQ_NTH, xyz, one);
            test.sameNormalForm(&n, &y);
        }

        {
            // Check that there are no errors when trying to rewrite
            // (seq.nth (seq.++ (seq.unit 0) (seq.unit 1)) n) where n cannot be
            // represented as a 32-bit integer
            let n = n!(nm, SEQ_NTH, s01, largePos);
            test.sameNormalForm(&n, &n);
        }
    });
}

#[test]
fn rewrite_substr() {
    with_rewriter(|test, nm| {
        let int = |i: i64| nm.mkConstInt(&Rational::from(i));
        let str = |s: &str| nm.mkConst(&String::new_str(s, None));
        let intType = nm.integerType();
        let strType = nm.stringType();

        let empty = str("");
        let a = str("A");
        let b = str("B");
        let abcd = str("ABCD");
        let negone = int(-1);
        let zero = int(0);
        let one = int(1);
        let two = int(2);
        let three = int(3);

        let s = NodeManager::mkBoundVar("s", &strType);
        let s2 = NodeManager::mkBoundVar("s2", &strType);
        let x = NodeManager::mkBoundVar("x", &intType);
        let y = NodeManager::mkBoundVar("y", &intType);

        // (str.substr "A" x x) --> ""
        let n = n!(nm, STRING_SUBSTR, a, x, x);
        let res = test.strRewriter.rewriteSubstr(&n);
        assert_eq!(res, empty);

        // (str.substr "A" (+ x 1) x) -> ""
        let n = n!(nm, STRING_SUBSTR, a, n!(nm, ADD, x, int(1)), x);
        test.sameNormalForm(&n, &empty);

        // (str.substr "A" (+ x (str.len s2)) x) -> ""
        let n = n!(
            nm,
            STRING_SUBSTR,
            a,
            n!(nm, ADD, x, n!(nm, STRING_LENGTH, s)),
            x
        );
        test.sameNormalForm(&n, &empty);

        // (str.substr "A" x y) -> (str.substr "A" x y)
        let n = n!(nm, STRING_SUBSTR, a, x, y);
        let res = test.strRewriter.rewriteSubstr(&n);
        assert_eq!(res, n);

        // (str.substr "ABCD" (+ x 3) x) -> ""
        let n = n!(nm, STRING_SUBSTR, abcd, n!(nm, ADD, x, three), x);
        test.sameNormalForm(&n, &empty);

        // (str.substr "ABCD" (+ x 2) x) -> (str.substr "ABCD" (+ x 2) x)
        let n = n!(nm, STRING_SUBSTR, abcd, n!(nm, ADD, x, two), x);
        let res = test.strRewriter.rewriteSubstr(&n);
        test.sameNormalForm(&res, &n);

        // (str.substr (str.substr s x x) x x) -> ""
        let n = n!(nm, STRING_SUBSTR, n!(nm, STRING_SUBSTR, s, x, x), x, x);
        test.sameNormalForm(&n, &empty);

        // Same normal form for:
        //
        // (str.substr (str.replace "" s "B") x x)
        //
        // (str.replace "" s (str.substr "B" x x)))
        let lhs = n!(nm, STRING_SUBSTR, n!(nm, STRING_REPLACE, empty, s, b), x, x);
        let rhs = n!(nm, STRING_REPLACE, empty, s, n!(nm, STRING_SUBSTR, b, x, x));
        test.sameNormalForm(&lhs, &rhs);

        // Same normal form:
        //
        // (str.substr (str.replace s "A" "B") 0 x)
        //
        // (str.replace (str.substr s 0 x) "A" "B")
        let substr_repl = n!(nm, STRING_SUBSTR, n!(nm, STRING_REPLACE, s, a, b), zero, x);
        let repl_substr = n!(nm, STRING_REPLACE, n!(nm, STRING_SUBSTR, s, zero, x), a, b);
        test.sameNormalForm(&substr_repl, &repl_substr);

        // Same normal form:
        //
        // (str.substr (str.replace s (str.substr (str.++ s2 "A") 0 1) "B") 0 x)
        //
        // (str.replace (str.substr s 0 x) (str.substr (str.++ s2 "A") 0 1) "B")
        let substr_y = n!(nm, STRING_SUBSTR, n!(nm, STRING_CONCAT, s2, a), zero, one);
        let substr_repl = n!(
            nm,
            STRING_SUBSTR,
            n!(nm, STRING_REPLACE, s, substr_y, b),
            zero,
            x
        );
        let repl_substr = n!(
            nm,
            STRING_REPLACE,
            n!(nm, STRING_SUBSTR, s, zero, x),
            substr_y,
            b
        );
        test.sameNormalForm(&substr_repl, &repl_substr);

        // (str.substr (str.int.to.str x) x x) ---> empty
        let substr_itos = n!(nm, STRING_SUBSTR, n!(nm, STRING_ITOS, x), x, x);
        test.sameNormalForm(&substr_itos, &empty);

        // (str.substr s (* (- 1) (str.len s)) 1) ---> empty
        let substr = n!(
            nm,
            STRING_SUBSTR,
            s,
            n!(nm, MULT, negone, n!(nm, STRING_LENGTH, s)),
            one
        );
        test.sameNormalForm(&substr, &empty);
    });
}

#[test]
fn rewrite_update() {
    with_rewriter(|test, nm| {
        let int = |i: i64| nm.mkConstInt(&Rational::from(i));
        let intType = nm.integerType();

        let x = NodeManager::mkBoundVar("x", &intType);
        let y = NodeManager::mkBoundVar("y", &intType);
        let z = NodeManager::mkBoundVar("z", &intType);
        let w = NodeManager::mkBoundVar("w", &intType);
        let v = NodeManager::mkBoundVar("v", &intType);

        let negOne = int(-1);
        let zero = int(0);
        let one = int(1);
        let three = int(3);

        let sx = n!(nm, SEQ_UNIT, x);
        let sy = n!(nm, SEQ_UNIT, y);
        let sz = n!(nm, SEQ_UNIT, z);
        let sw = n!(nm, SEQ_UNIT, w);
        let sv = n!(nm, SEQ_UNIT, v);
        let xyz = n!(nm, STRING_CONCAT, sx, sy, sz);
        let wv = n!(nm, STRING_CONCAT, sw, sv);

        {
            // Same normal form for:
            //
            // (seq.update
            //   (seq.unit x))
            //   0
            //   (seq.unit w))
            //
            // (seq.unit w)
            let n = n!(nm, STRING_UPDATE, sx, zero, sw);
            test.sameNormalForm(&n, &sw);
        }

        {
            // Same normal form for:
            //
            // (seq.update
            //   (seq.++ (seq.unit x) (seq.unit y) (seq.unit z))
            //   0
            //   (seq.unit w))
            //
            // (seq.++ (seq.unit w) (seq.unit y) (seq.unit z))
            let n = n!(nm, STRING_UPDATE, xyz, zero, sw);
            let wyz = n!(nm, STRING_CONCAT, sw, sy, sz);
            test.sameNormalForm(&n, &wyz);
        }

        {
            // Same normal form for:
            //
            // (seq.update
            //   (seq.++ (seq.unit x) (seq.unit y) (seq.unit z))
            //   1
            //   (seq.unit w))
            //
            // (seq.++ (seq.unit x) (seq.unit w) (seq.unit z))
            let n = n!(nm, STRING_UPDATE, xyz, one, sw);
            let xwz = n!(nm, STRING_CONCAT, sx, sw, sz);
            test.sameNormalForm(&n, &xwz);
        }

        {
            // Same normal form for:
            //
            // (seq.update
            //   (seq.++ (seq.unit x) (seq.unit y) (seq.unit z))
            //   1
            //   (seq.++ (seq.unit w) (seq.unit v)))
            //
            // (seq.++ (seq.unit x) (seq.unit w) (seq.unit v))
            let n = n!(nm, STRING_UPDATE, xyz, one, wv);
            let xwv = n!(nm, STRING_CONCAT, sx, sw, sv);
            test.sameNormalForm(&n, &xwv);
        }

        {
            // Same normal form for:
            //
            // (seq.update
            //   (seq.++ (seq.unit x) (seq.unit y) (seq.unit z))
            //   -1
            //   (seq.++ (seq.unit w) (seq.unit v)))
            //
            //  (seq.++ (seq.unit x) (seq.unit y) (seq.unit z))
            let n = n!(nm, STRING_UPDATE, xyz, negOne, wv);
            test.sameNormalForm(&n, &xyz);
        }

        {
            // Same normal form for:
            //
            // (seq.update
            //   (seq.++ (seq.unit x) (seq.unit y) (seq.unit z))
            //   3
            //   w)
            //
            //  (seq.++ (seq.unit x) (seq.unit y) (seq.unit z))
            let n = n!(nm, STRING_UPDATE, xyz, three, sw);
            test.sameNormalForm(&n, &xyz);
        }
    });
}

#[test]
fn rewrite_concat() {
    with_rewriter(|test, nm| {
        let int = |i: i64| nm.mkConstInt(&Rational::from(i));
        let str = |s: &str| nm.mkConst(&String::new_str(s, None));
        let intType = nm.integerType();
        let strType = nm.stringType();

        let empty = str("");
        let a = str("A");
        let zero = int(0);
        let three = int(3);

        let i = NodeManager::mkBoundVar("i", &intType);
        let x = NodeManager::mkBoundVar("x", &strType);
        let y = NodeManager::mkBoundVar("y", &strType);

        // Same normal form for:
        //
        // (str.++ (str.replace "A" x "") "A")
        //
        // (str.++ "A" (str.replace "A" x ""))
        let repl_a_x_e = n!(nm, STRING_REPLACE, a, x, empty);
        let repl_a = n!(nm, STRING_CONCAT, repl_a_x_e, a);
        let a_repl = n!(nm, STRING_CONCAT, a, repl_a_x_e);
        test.sameNormalForm(&repl_a, &a_repl);

        // Same normal form for:
        //
        // (str.++ y (str.replace "" x (str.substr y 0 3)) (str.substr y 0 3) "A"
        // (str.substr y 0 3))
        //
        // (str.++ y (str.substr y 0 3) (str.replace "" x (str.substr y 0 3)) "A"
        // (str.substr y 0 3))
        let z = n!(nm, STRING_SUBSTR, y, zero, three);
        let repl_e_x_z = n!(nm, STRING_REPLACE, empty, x, z);
        let repl_a = n!(nm, STRING_CONCAT, y, repl_e_x_z, z, a, z);
        let a_repl = n!(nm, STRING_CONCAT, y, z, repl_e_x_z, a, z);
        test.sameNormalForm(&repl_a, &a_repl);

        // Same normal form for:
        //
        // (str.++ "A" (str.replace "A" x "") (str.substr "A" 0 i))
        //
        // (str.++ (str.substr "A" 0 i) (str.replace "A" x "") "A")
        let substr_a = n!(nm, STRING_SUBSTR, a, zero, i);
        let a_substr_repl = n!(nm, STRING_CONCAT, a, substr_a, repl_a_x_e);
        let substr_repl_a = n!(nm, STRING_CONCAT, substr_a, repl_a_x_e, a);
        test.sameNormalForm(&a_substr_repl, &substr_repl_a);

        // Same normal form for:
        //
        // (str.++ (str.replace "" x (str.substr "A" 0 i)) (str.substr "A" 0 i)
        // (str.at "A" i))
        //
        // (str.++ (str.at "A" i) (str.replace "" x (str.substr "A" 0 i)) (str.substr
        // "A" 0 i))
        let charat_a = n!(nm, STRING_CHARAT, a, i);
        let repl_e_x_s = n!(nm, STRING_REPLACE, empty, x, substr_a);
        let repl_substr_a = n!(nm, STRING_CONCAT, repl_e_x_s, substr_a, charat_a);
        let a_repl_substr = n!(nm, STRING_CONCAT, charat_a, repl_e_x_s, substr_a);
        test.sameNormalForm(&repl_substr_a, &a_repl_substr);
    });
}

#[test]
fn length_preserve_rewrite() {
    with_rewriter(|test, nm| {
        let str = |s: &str| nm.mkConst(&String::new_str(s, None));
        let strType = nm.stringType();

        let abcd = str("ABCD");
        let gh = str("GH");
        let ij = str("IJ");

        let x = NodeManager::mkBoundVar("x", &strType);

        // Same length preserving rewrite for:
        //
        // (str.++ "ABCD" (str.++ x x))
        //
        // (str.++ "GH" (str.repl "GH" "IJ") "IJ")
        let concat1 = n!(nm, STRING_CONCAT, abcd, n!(nm, STRING_CONCAT, x, x));
        let concat2 = n!(
            nm,
            STRING_CONCAT,
            gh,
            x,
            n!(nm, STRING_REPLACE, x, gh, ij),
            ij
        );
        let res_concat1 = test.strRewriter.lengthPreserveRewrite(&concat1);
        let res_concat2 = test.strRewriter.lengthPreserveRewrite(&concat2);
        assert_eq!(res_concat1, res_concat2);
    });
}

#[test]
fn rewrite_indexOf() {
    with_rewriter(|test, nm| {
        let int = |i: i64| nm.mkConstInt(&Rational::from(i));
        let str = |s: &str| nm.mkConst(&String::new_str(s, None));
        let intType = nm.integerType();
        let strType = nm.stringType();

        let a = str("A");
        let abcd = str("ABCD");
        let aaad = str("AAAD");
        let b = str("B");
        let c = str("C");
        let x = NodeManager::mkBoundVar("x", &strType);
        let y = NodeManager::mkBoundVar("y", &strType);
        let negOne = int(-1);
        let zero = int(0);
        let one = int(1);
        let two = int(2);
        let three = int(3);
        let i = NodeManager::mkBoundVar("i", &intType);

        // Same normal form for:
        //
        // (str.to.int (str.indexof "A" x 1))
        //
        // (str.to.int (str.indexof "B" x 1))
        let a_idof_x = n!(nm, STRING_INDEXOF, a, x, two);
        let itos_a_idof_x = n!(nm, STRING_ITOS, a_idof_x);
        let b_idof_x = n!(nm, STRING_INDEXOF, b, x, two);
        let itos_b_idof_x = n!(nm, STRING_ITOS, b_idof_x);
        test.sameNormalForm(&itos_a_idof_x, &itos_b_idof_x);

        // Same normal form for:
        //
        // (str.indexof (str.++ "ABCD" x) y 3)
        //
        // (str.indexof (str.++ "AAAD" x) y 3)
        let idof_abcd = n!(nm, STRING_INDEXOF, n!(nm, STRING_CONCAT, abcd, x), y, three);
        let idof_aaad = n!(nm, STRING_INDEXOF, n!(nm, STRING_CONCAT, aaad, x), y, three);
        test.sameNormalForm(&idof_abcd, &idof_aaad);

        // (str.indexof (str.substr x 1 i) "A" i) ---> -1
        let idof_substr = n!(nm, STRING_INDEXOF, n!(nm, STRING_SUBSTR, x, one, i), a, i);
        test.sameNormalForm(&idof_substr, &negOne);

        {
            // Same normal form for:
            //
            // (str.indexof (str.++ "B" "C" "A" x y) "A" 0)
            //
            // (+ 2 (str.indexof (str.++ "A" x y) "A" 0))
            let lhs = n!(
                nm,
                STRING_INDEXOF,
                n!(nm, STRING_CONCAT, b, c, a, x, y),
                a,
                zero
            );
            let rhs = n!(
                nm,
                ADD,
                two,
                n!(nm, STRING_INDEXOF, n!(nm, STRING_CONCAT, a, x, y), a, zero)
            );
            test.sameNormalForm(&lhs, &rhs);
        }
    });
}

#[test]
fn rewrite_replace() {
    with_rewriter(|test, nm| {
        let int = |i: i64| nm.mkConstInt(&Rational::from(i));
        let str = |s: &str| nm.mkConst(&String::new_str(s, None));
        let strType = nm.stringType();

        let empty = str("");
        let a = str("A");
        let ab = str("AB");
        let b = str("B");
        let c = str("C");
        let d = str("D");
        let x = NodeManager::mkBoundVar("x", &strType);
        let y = NodeManager::mkBoundVar("y", &strType);
        let z = NodeManager::mkBoundVar("z", &strType);
        let zero = int(0);
        let one = int(1);

        // (str.replace (str.replace x "B" x) x "A") -->
        //   (str.replace (str.replace x "B" "A") x "A")
        let repl_repl = n!(nm, STRING_REPLACE, n!(nm, STRING_REPLACE, x, b, x), x, a);
        let repl_repl_short = n!(nm, STRING_REPLACE, n!(nm, STRING_REPLACE, x, b, a), x, a);
        test.sameNormalForm(&repl_repl, &repl_repl_short);

        // (str.replace "A" (str.replace "B", x, "C") "D") --> "A"
        let repl_repl = n!(nm, STRING_REPLACE, a, n!(nm, STRING_REPLACE, b, x, c), d);
        test.sameNormalForm(&repl_repl, &a);

        // (str.replace "A" (str.replace "B", x, "A") "D") -/-> "A"
        let repl_repl = n!(nm, STRING_REPLACE, a, n!(nm, STRING_REPLACE, b, x, a), d);
        test.differentNormalForms(&repl_repl, &a);

        // Same normal form for:
        //
        // (str.replace x (str.++ x y z) y)
        //
        // (str.replace x (str.++ x y z) z)
        let xyz = n!(nm, STRING_CONCAT, x, y, z);
        let repl_x_xyz = n!(nm, STRING_REPLACE, x, xyz, y);
        let repl_x_zyx = n!(nm, STRING_REPLACE, x, xyz, z);
        test.sameNormalForm(&repl_x_xyz, &repl_x_zyx);

        // (str.replace "" (str.++ x x) x) --> ""
        let repl_empty_xx = n!(nm, STRING_REPLACE, empty, n!(nm, STRING_CONCAT, x, x), x);
        test.sameNormalForm(&repl_empty_xx, &empty);

        // (str.replace "AB" (str.++ x "A") x) --> (str.replace "AB" (str.++ x "A")
        // "")
        let repl_ab_xa_x = n!(
            nm,
            STRING_REPLACE,
            n!(nm, STRING_CONCAT, a, b),
            n!(nm, STRING_CONCAT, x, a),
            x
        );
        let repl_ab_xa_e = n!(
            nm,
            STRING_REPLACE,
            n!(nm, STRING_CONCAT, a, b),
            n!(nm, STRING_CONCAT, x, a),
            empty
        );
        test.sameNormalForm(&repl_ab_xa_x, &repl_ab_xa_e);

        // (str.replace "AB" (str.++ x "A") x) -/-> (str.replace "AB" (str.++ "A" x)
        // "")
        let repl_ab_ax_e = n!(
            nm,
            STRING_REPLACE,
            n!(nm, STRING_CONCAT, a, b),
            n!(nm, STRING_CONCAT, a, x),
            empty
        );
        test.differentNormalForms(&repl_ab_ax_e, &repl_ab_xa_e);

        // (str.replace "" (str.replace y x "A") y) ---> ""
        let repl_repl = n!(
            nm,
            STRING_REPLACE,
            empty,
            n!(nm, STRING_REPLACE, y, x, a),
            y
        );
        test.sameNormalForm(&repl_repl, &empty);

        // (str.replace "" (str.replace x y x) x) ---> ""
        let repl_repl = n!(
            nm,
            STRING_REPLACE,
            empty,
            n!(nm, STRING_REPLACE, x, y, x),
            x
        );
        test.sameNormalForm(&repl_repl, &empty);

        // (str.replace "" (str.substr x 0 1) x) ---> ""
        let repl_repl = n!(
            nm,
            STRING_REPLACE,
            empty,
            n!(nm, STRING_SUBSTR, x, zero, one),
            x
        );
        test.sameNormalForm(&repl_repl, &empty);

        // Same normal form for:
        //
        // (str.replace "" (str.replace x y x) y)
        //
        // (str.replace "" x y)
        let repl_repl = n!(
            nm,
            STRING_REPLACE,
            empty,
            n!(nm, STRING_REPLACE, x, y, x),
            y
        );
        let repl = n!(nm, STRING_REPLACE, empty, x, y);
        test.sameNormalForm(&repl_repl, &repl);

        // Same normal form:
        //
        // (str.replace "B" (str.replace x "A" "B") "B")
        //
        // (str.replace "B" x "B"))
        let repl_repl = n!(nm, STRING_REPLACE, b, n!(nm, STRING_REPLACE, x, a, b), b);
        let repl = n!(nm, STRING_REPLACE, b, x, b);
        test.sameNormalForm(&repl_repl, &repl);

        // Different normal forms for:
        //
        // (str.replace "B" (str.replace "" x "A") "B")
        //
        // (str.replace "B" x "B")
        let repl_repl = n!(
            nm,
            STRING_REPLACE,
            b,
            n!(nm, STRING_REPLACE, empty, x, a),
            b
        );
        let repl = n!(nm, STRING_REPLACE, b, x, b);
        test.differentNormalForms(&repl_repl, &repl);

        {
            // Same normal form:
            //
            // (str.replace (str.++ "AB" x) "C" y)
            //
            // (str.++ "AB" (str.replace x "C" y))
            let lhs = n!(nm, STRING_REPLACE, n!(nm, STRING_CONCAT, ab, x), c, y);
            let rhs = n!(nm, STRING_CONCAT, ab, n!(nm, STRING_REPLACE, x, c, y));
            test.sameNormalForm(&lhs, &rhs);
        }
    });
}

#[test]
fn rewrite_replace_re() {
    with_rewriter(|test, nm| {
        let str = |s: &str| nm.mkConst(&String::new_str(s, None));

        let sigStar = n!(nm, REGEXP_STAR, n!(nm, REGEXP_ALLCHAR));
        let foo = str("FOO");
        let a = str("A");
        let b = str("B");
        let re = n!(
            nm,
            REGEXP_CONCAT,
            n!(nm, STRING_TO_REGEXP, a),
            sigStar,
            n!(nm, STRING_TO_REGEXP, b)
        );

        // Same normal form:
        //
        // (str.replace_re
        //   "AZZZB"
        //   (re.++ (str.to_re "A") re.all (str.to_re "B"))
        //   "FOO")
        //
        // "FOO"
        {
            let t = n!(nm, STRING_REPLACE_RE, str("AZZZB"), re, foo);
            let res = str("FOO");
            test.sameNormalForm(&t, &res);
        }

        // Same normal form:
        //
        // (str.replace_re
        //   "ZAZZZBZZB"
        //   (re.++ (str.to_re "A") re.all (str.to_re "B"))
        //   "FOO")
        //
        // "ZFOOZZB"
        {
            let t = n!(nm, STRING_REPLACE_RE, str("ZAZZZBZZB"), re, foo);
            let res = str("ZFOOZZB");
            test.sameNormalForm(&t, &res);
        }

        // Same normal form:
        //
        // (str.replace_re
        //   "ZAZZZBZAZB"
        //   (re.++ (str.to_re "A") re.all (str.to_re "B"))
        //   "FOO")
        //
        // "ZFOOZAZB"
        {
            let t = n!(nm, STRING_REPLACE_RE, str("ZAZZZBZAZB"), re, foo);
            let res = str("ZFOOZAZB");
            test.sameNormalForm(&t, &res);
        }

        // Same normal form:
        //
        // (str.replace_re
        //   "ZZZ"
        //   (re.++ (str.to_re "A") re.all (str.to_re "B"))
        //   "FOO")
        //
        // "ZZZ"
        {
            let t = n!(nm, STRING_REPLACE_RE, str("ZZZ"), re, foo);
            let res = str("ZZZ");
            test.sameNormalForm(&t, &res);
        }

        // Same normal form:
        //
        // (str.replace_re
        //   "ZZZ"
        //   re.all
        //   "FOO")
        //
        // "FOOZZZ"
        {
            let t = n!(nm, STRING_REPLACE_RE, str("ZZZ"), sigStar, foo);
            let res = str("FOOZZZ");
            test.sameNormalForm(&t, &res);
        }

        // Same normal form:
        //
        // (str.replace_re
        //   ""
        //   re.all
        //   "FOO")
        //
        // "FOO"
        {
            let t = n!(nm, STRING_REPLACE_RE, str(""), sigStar, foo);
            let res = str("FOO");
            test.sameNormalForm(&t, &res);
        }
    });
}

#[test]
fn rewrite_replace_all() {
    with_rewriter(|test, nm| {
        let str = |s: &str| nm.mkConst(&String::new_str(s, None));

        let sigStar = n!(nm, REGEXP_STAR, n!(nm, REGEXP_ALLCHAR));
        let foo = str("FOO");
        let a = str("A");
        let b = str("B");
        let re = n!(
            nm,
            REGEXP_CONCAT,
            n!(nm, STRING_TO_REGEXP, a),
            sigStar,
            n!(nm, STRING_TO_REGEXP, b)
        );

        // Same normal form:
        //
        // (str.replace_re
        //   "AZZZB"
        //   (re.++ (str.to_re "A") re.all (str.to_re "B"))
        //   "FOO")
        //
        // "FOO"
        {
            let t = n!(nm, STRING_REPLACE_RE_ALL, str("AZZZB"), re, foo);
            let res = str("FOO");
            test.sameNormalForm(&t, &res);
        }

        // Same normal form:
        //
        // (str.replace_re
        //   "ZAZZZBZZB"
        //   (re.++ (str.to_re "A") re.all (str.to_re "B"))
        //   "FOO")
        //
        // "ZFOOZZB"
        {
            let t = n!(nm, STRING_REPLACE_RE_ALL, str("ZAZZZBZZB"), re, foo);
            let res = str("ZFOOZZB");
            test.sameNormalForm(&t, &res);
        }

        // Same normal form:
        //
        // (str.replace_re
        //   "ZAZZZBZAZB"
        //   (re.++ (str.to_re "A") re.all (str.to_re "B"))
        //   "FOO")
        //
        // "ZFOOZFOO"
        {
            let t = n!(nm, STRING_REPLACE_RE_ALL, str("ZAZZZBZAZB"), re, foo);
            let res = str("ZFOOZFOO");
            test.sameNormalForm(&t, &res);
        }

        // Same normal form:
        //
        // (str.replace_re
        //   "ZZZ"
        //   (re.++ (str.to_re "A") re.all (str.to_re "B"))
        //   "FOO")
        //
        // "ZZZ"
        {
            let t = n!(nm, STRING_REPLACE_RE_ALL, str("ZZZ"), re, foo);
            let res = str("ZZZ");
            test.sameNormalForm(&t, &res);
        }

        // Same normal form:
        //
        // (str.replace_re
        //   "ZZZ"
        //   re.all
        //   "FOO")
        //
        // "FOOFOOFOO"
        {
            let t = n!(nm, STRING_REPLACE_RE_ALL, str("ZZZ"), sigStar, foo);
            let res = str("FOOFOOFOO");
            test.sameNormalForm(&t, &res);
        }

        // Same normal form:
        //
        // (str.replace_re
        //   ""
        //   re.all
        //   "FOO")
        //
        // ""
        {
            let t = n!(nm, STRING_REPLACE_RE_ALL, str(""), sigStar, foo);
            let res = str("");
            test.sameNormalForm(&t, &res);
        }
    });
}

#[test]
fn rewrite_contains() {
    with_rewriter(|test, nm| {
        let int = |i: i64| nm.mkConstInt(&Rational::from(i));
        let str = |s: &str| nm.mkConst(&String::new_str(s, None));
        let intType = nm.integerType();
        let strType = nm.stringType();

        let empty = str("");
        let a = str("A");
        let b = str("B");
        let c = str("C");
        let abc = str("ABC");
        let def = str("DEF");
        let ghi = str("GHI");
        let x = NodeManager::mkBoundVar("x", &strType);
        let y = NodeManager::mkBoundVar("y", &strType);
        let xy = n!(nm, STRING_CONCAT, x, y);
        let yx = n!(nm, STRING_CONCAT, y, x);
        let z = NodeManager::mkBoundVar("z", &strType);
        let n = NodeManager::mkBoundVar("n", &intType);
        let one = int(1);
        let three = int(3);
        let four = int(4);
        let t = nm.mkConst(&true);
        let f = nm.mkConst(&false);

        // Same normal form for:
        //
        // (str.replace "A" (str.substr x 1 3) y z)
        //
        // (str.replace "A" (str.substr x 1 4) y z)
        let substr_3 = n!(
            nm,
            STRING_REPLACE,
            a,
            n!(nm, STRING_SUBSTR, x, one, three),
            z
        );
        let substr_4 = n!(
            nm,
            STRING_REPLACE,
            a,
            n!(nm, STRING_SUBSTR, x, one, four),
            z
        );
        test.sameNormalForm(&substr_3, &substr_4);

        // Same normal form for:
        //
        // (str.replace "A" (str.++ y (str.substr x 1 3)) y z)
        //
        // (str.replace "A" (str.++ y (str.substr x 1 4)) y z)
        let concat_substr_3 = n!(
            nm,
            STRING_REPLACE,
            a,
            n!(nm, STRING_CONCAT, y, n!(nm, STRING_SUBSTR, x, one, three)),
            z
        );
        let concat_substr_4 = n!(
            nm,
            STRING_REPLACE,
            a,
            n!(nm, STRING_CONCAT, y, n!(nm, STRING_SUBSTR, x, one, four)),
            z
        );
        test.sameNormalForm(&concat_substr_3, &concat_substr_4);

        // (str.contains "A" (str.++ a (str.replace "B", x, "C")) --> false
        let ctn_repl = n!(
            nm,
            STRING_CONTAINS,
            a,
            n!(nm, STRING_CONCAT, a, n!(nm, STRING_REPLACE, b, x, c))
        );
        test.sameNormalForm(&ctn_repl, &f);

        // (str.contains x (str.++ x x)) --> (= x "")
        let x_cnts_x_x = n!(nm, STRING_CONTAINS, x, n!(nm, STRING_CONCAT, x, x));
        test.sameNormalForm(&x_cnts_x_x, &n!(nm, EQUAL, x, empty));

        // Same normal form for:
        //
        // (str.contains (str.++ y x) (str.++ x z y))
        //
        // (and (str.contains (str.++ y x) (str.++ x y)) (= z ""))
        let yx_cnts_xzy = n!(nm, STRING_CONTAINS, yx, n!(nm, STRING_CONCAT, x, z, y));
        let yx_cnts_xy = n!(
            nm,
            AND,
            n!(nm, EQUAL, z, empty),
            n!(nm, STRING_CONTAINS, yx, xy)
        );
        test.sameNormalForm(&yx_cnts_xzy, &yx_cnts_xy);

        // Same normal form for:
        //
        // (str.contains (str.substr x n (str.len y)) y)
        //
        // (= (str.substr x n (str.len y)) y)
        let ctn_substr = n!(
            nm,
            STRING_CONTAINS,
            n!(nm, STRING_SUBSTR, x, n, n!(nm, STRING_LENGTH, y)),
            y
        );
        let substr_eq = n!(
            nm,
            EQUAL,
            n!(nm, STRING_SUBSTR, x, n, n!(nm, STRING_LENGTH, y)),
            y
        );
        test.sameNormalForm(&ctn_substr, &substr_eq);

        // Same normal form for:
        //
        // (str.contains x (str.replace y x y))
        //
        // (str.contains x y)
        let ctn_repl_y_x_y = n!(nm, STRING_CONTAINS, x, n!(nm, STRING_REPLACE, y, x, y));
        test.sameNormalForm(&ctn_repl_y_x_y, &ctn_repl_y_x_y);

        // Same normal form for:
        //
        // (str.contains x (str.replace x y x))
        //
        // (= x (str.replace x y x))
        let ctn_repl_self = n!(nm, STRING_CONTAINS, x, n!(nm, STRING_REPLACE, x, y, x));
        let eq_repl = n!(nm, EQUAL, x, n!(nm, STRING_REPLACE, x, y, x));
        test.sameNormalForm(&ctn_repl_self, &eq_repl);

        // (str.contains x (str.++ "A" (str.replace x y x))) ---> false
        let ctn_repl_self_f = n!(
            nm,
            STRING_CONTAINS,
            x,
            n!(nm, STRING_CONCAT, a, n!(nm, STRING_REPLACE, x, y, x))
        );
        test.sameNormalForm(&ctn_repl_self_f, &f);

        // Same normal form for:
        //
        // (str.contains x (str.replace "" x y))
        //
        // (= "" (str.replace "" x y))
        let ctn_repl_empty = n!(nm, STRING_CONTAINS, x, n!(nm, STRING_REPLACE, empty, x, y));
        let eq_repl_empty = n!(nm, EQUAL, empty, n!(nm, STRING_REPLACE, empty, x, y));
        test.sameNormalForm(&ctn_repl_empty, &eq_repl_empty);

        // Same normal form for:
        //
        // (str.contains x (str.++ x y))
        //
        // (= "" y)
        let ctn_x_x_y = n!(nm, STRING_CONTAINS, x, n!(nm, STRING_CONCAT, x, y));
        let eq_emp_y = n!(nm, EQUAL, empty, y);
        test.sameNormalForm(&ctn_x_x_y, &eq_emp_y);

        // Same normal form for:
        //
        // (str.contains (str.++ y x) (str.++ x y))
        //
        // (= (str.++ y x) (str.++ x y))
        let ctn_yxxy = n!(nm, STRING_CONTAINS, yx, xy);
        let eq_yxxy = n!(nm, EQUAL, yx, xy);
        test.sameNormalForm(&ctn_yxxy, &eq_yxxy);

        // (str.contains (str.replace x y x) x) ---> true
        let ctn_repl = n!(nm, STRING_CONTAINS, n!(nm, STRING_REPLACE, x, y, x), x);
        test.sameNormalForm(&ctn_repl, &t);

        // (str.contains (str.replace (str.++ x y) z (str.++ y x)) x) ---> true
        let ctn_repl = n!(nm, STRING_CONTAINS, n!(nm, STRING_REPLACE, xy, z, yx), x);
        test.sameNormalForm(&ctn_repl, &t);

        // (str.contains (str.++ z (str.replace (str.++ x y) z (str.++ y x))) x)
        //   ---> true
        let ctn_repl = n!(
            nm,
            STRING_CONTAINS,
            n!(nm, STRING_CONCAT, z, n!(nm, STRING_REPLACE, xy, z, yx)),
            x
        );
        test.sameNormalForm(&ctn_repl, &t);

        // Same normal form for:
        //
        // (str.contains (str.replace x y x) y)
        //
        // (str.contains x y)
        let lhs = n!(nm, STRING_CONTAINS, n!(nm, STRING_REPLACE, x, y, x), y);
        let rhs = n!(nm, STRING_CONTAINS, x, y);
        test.sameNormalForm(&lhs, &rhs);

        // Same normal form for:
        //
        // (str.contains (str.replace x y x) "B")
        //
        // (str.contains x "B")
        let lhs = n!(nm, STRING_CONTAINS, n!(nm, STRING_REPLACE, x, y, x), b);
        let rhs = n!(nm, STRING_CONTAINS, x, b);
        test.sameNormalForm(&lhs, &rhs);

        // Same normal form for:
        //
        // (str.contains (str.replace x y x) (str.substr z n 1))
        //
        // (str.contains x (str.substr z n 1))
        let substr_z = n!(nm, STRING_SUBSTR, z, n, one);
        let lhs = n!(
            nm,
            STRING_CONTAINS,
            n!(nm, STRING_REPLACE, x, y, x),
            substr_z
        );
        let rhs = n!(nm, STRING_CONTAINS, x, substr_z);
        test.sameNormalForm(&lhs, &rhs);

        // Same normal form for:
        //
        // (str.contains (str.replace x y z) z)
        //
        // (str.contains (str.replace x z y) y)
        let lhs = n!(nm, STRING_CONTAINS, n!(nm, STRING_REPLACE, x, y, z), z);
        let rhs = n!(nm, STRING_CONTAINS, n!(nm, STRING_REPLACE, x, z, y), y);
        test.sameNormalForm(&lhs, &rhs);

        // Same normal form for:
        //
        // (str.contains (str.replace x "A" "B") "A")
        //
        // (str.contains (str.replace x "A" "") "A")
        let lhs = n!(nm, STRING_CONTAINS, n!(nm, STRING_REPLACE, x, a, b), a);
        let rhs = n!(nm, STRING_CONTAINS, n!(nm, STRING_REPLACE, x, a, empty), a);
        test.sameNormalForm(&lhs, &rhs);

        {
            // (str.contains (str.++ x "A") (str.++ "B" x)) ---> false
            let ctn = n!(
                nm,
                STRING_CONTAINS,
                n!(nm, STRING_CONCAT, x, a),
                n!(nm, STRING_CONCAT, b, x)
            );
            test.sameNormalForm(&ctn, &f);
        }

        {
            // Same normal form for:
            //
            // (str.contains (str.replace x "ABC" "DEF") "GHI")
            //
            // (str.contains x "GHI")
            let lhs = n!(
                nm,
                STRING_CONTAINS,
                n!(nm, STRING_REPLACE, x, abc, def),
                ghi
            );
            let rhs = n!(nm, STRING_CONTAINS, x, ghi);
            test.sameNormalForm(&lhs, &rhs);
        }

        {
            // Different normal forms for:
            //
            // (str.contains (str.replace x "ABC" "DEF") "B")
            //
            // (str.contains x "B")
            let lhs = n!(nm, STRING_CONTAINS, n!(nm, STRING_REPLACE, x, abc, def), b);
            let rhs = n!(nm, STRING_CONTAINS, x, b);
            test.differentNormalForms(&lhs, &rhs);
        }

        {
            // Different normal forms for:
            //
            // (str.contains (str.replace x "B" "DEF") "ABC")
            //
            // (str.contains x "ABC")
            let lhs = n!(nm, STRING_CONTAINS, n!(nm, STRING_REPLACE, x, b, def), abc);
            let rhs = n!(nm, STRING_CONTAINS, x, abc);
            test.differentNormalForms(&lhs, &rhs);
        }

        {
            // Same normal form for:
            //
            // (str.contains "ABC" (str.at x n))
            //
            // (or (= x "")
            //     (= x "A") (= x "B") (= x "C"))
            let cat = n!(nm, STRING_CHARAT, x, n);
            let lhs = n!(nm, STRING_CONTAINS, abc, cat);
            let rhs = n!(
                nm,
                OR,
                n!(nm, EQUAL, cat, empty),
                n!(nm, EQUAL, cat, a),
                n!(nm, EQUAL, cat, b),
                n!(nm, EQUAL, cat, c)
            );
            test.sameNormalForm(&lhs, &rhs);
        }
    });
}

#[test]
fn infer_eqs_from_contains() {
    with_rewriter(|test, nm| {
        let str = |s: &str| nm.mkConst(&String::new_str(s, None));
        let strType = nm.stringType();

        let empty = str("");
        let a = str("A");
        let b = str("B");
        let x = NodeManager::mkBoundVar("x", &strType);
        let y = NodeManager::mkBoundVar("y", &strType);
        let xy = n!(nm, STRING_CONCAT, x, y);
        let f = nm.mkConst(&false);

        // inferEqsFromContains("", (str.++ x y)) returns something equivalent to
        // (= "" y)
        let empty_x_y = n!(nm, AND, n!(nm, EQUAL, empty, x), n!(nm, EQUAL, empty, y));
        test.sameNormalForm(
            &test.strEntail.inferEqsFromContains(&empty, &xy),
            &empty_x_y,
        );

        // inferEqsFromContains(x, (str.++ x y)) returns false
        let bxya = n!(nm, STRING_CONCAT, b, y, x, a);
        test.sameNormalForm(&test.strEntail.inferEqsFromContains(&x, &bxya), &f);

        // inferEqsFromContains(x, y) returns null
        let n = test.strEntail.inferEqsFromContains(&x, &y);
        assert!(n.isNull());

        // inferEqsFromContains(x, x) returns something equivalent to (= x x)
        let eq_x_x = n!(nm, EQUAL, x, x);
        test.sameNormalForm(&test.strEntail.inferEqsFromContains(&x, &x), &eq_x_x);

        // inferEqsFromContains((str.replace x "B" "A"), x) returns something
        // equivalent to (= (str.replace x "B" "A") x)
        let repl = n!(nm, STRING_REPLACE, x, b, a);
        let eq_repl_x = n!(nm, EQUAL, repl, x);
        test.sameNormalForm(&test.strEntail.inferEqsFromContains(&repl, &x), &eq_repl_x);

        // inferEqsFromContains(x, (str.replace x "B" "A")) returns something
        // equivalent to (= (str.replace x "B" "A") x)
        let eq_x_repl = n!(nm, EQUAL, x, repl);
        test.sameNormalForm(&test.strEntail.inferEqsFromContains(&x, &repl), &eq_x_repl);
    });
}

#[test]
fn rewrite_prefix_suffix() {
    with_rewriter(|test, nm| {
        let str = |s: &str| nm.mkConst(&String::new_str(s, None));
        let strType = nm.stringType();

        let empty = str("");
        let a = str("A");
        let x = NodeManager::mkBoundVar("x", &strType);
        let y = NodeManager::mkBoundVar("y", &strType);
        let xx = n!(nm, STRING_CONCAT, x, x);
        let xxa = n!(nm, STRING_CONCAT, x, x, a);
        let xy = n!(nm, STRING_CONCAT, x, y);
        let f = nm.mkConst(&false);

        // Same normal form for:
        //
        // (str.prefix (str.++ x y) x)
        //
        // (= y "")
        let p_xy = n!(nm, STRING_PREFIX, xy, x);
        let empty_y = n!(nm, EQUAL, y, empty);
        test.sameNormalForm(&p_xy, &empty_y);

        // Same normal form for:
        //
        // (str.suffix (str.++ x x) x)
        //
        // (= x "")
        let p_xx = n!(nm, STRING_SUFFIX, xx, x);
        let empty_x = n!(nm, EQUAL, x, empty);
        test.sameNormalForm(&p_xx, &empty_x);

        // (str.suffix x (str.++ x x "A")) ---> false
        let p_xxa = n!(nm, STRING_SUFFIX, xxa, x);
        test.sameNormalForm(&p_xxa, &f);
    });
}

#[test]
fn rewrite_equality_ext() {
    with_rewriter(|test, nm| {
        let int = |i: i64| nm.mkConstInt(&Rational::from(i));
        let str = |s: &str| nm.mkConst(&String::new_str(s, None));
        let strType = nm.stringType();
        let intType = nm.integerType();

        let empty = str("");
        let a = str("A");
        let aaa = str("AAA");
        let b = str("B");
        let ba = str("BA");
        let w = NodeManager::mkBoundVar("w", &strType);
        let x = NodeManager::mkBoundVar("x", &strType);
        let y = NodeManager::mkBoundVar("y", &strType);
        let z = NodeManager::mkBoundVar("z", &strType);
        let xxa = n!(nm, STRING_CONCAT, x, x, a);
        let f = nm.mkConst(&false);
        let n = NodeManager::mkBoundVar("n", &intType);
        let zero = int(0);
        let one = int(1);
        let three = int(3);

        // Same normal form for:
        //
        // (= "" (str.replace "" x "B"))
        //
        // (not (= x ""))
        let empty_repl = n!(nm, EQUAL, empty, n!(nm, STRING_REPLACE, empty, x, b));
        let empty_x = n!(nm, NOT, n!(nm, EQUAL, x, empty));
        test.sameNormalForm(&empty_repl, &empty_x);

        // Same normal form for:
        //
        // (= "" (str.replace x y (str.++ x x "A")))
        //
        // (and (= x "") (not (= y "")))
        let empty_repl_xaa = n!(nm, EQUAL, empty, n!(nm, STRING_REPLACE, x, y, xxa));
        let empty_xy = n!(
            nm,
            AND,
            n!(nm, EQUAL, x, empty),
            n!(nm, NOT, n!(nm, EQUAL, y, empty))
        );
        test.sameNormalForm(&empty_repl_xaa, &empty_xy);

        // (= "" (str.replace (str.++ x x "A") x y)) ---> false
        let empty_repl_xxaxy = n!(nm, EQUAL, empty, n!(nm, STRING_REPLACE, xxa, x, y));
        test.sameNormalForm(&empty_repl_xxaxy, &f);

        // Same normal form for:
        //
        // (and (= y "") (= x "A"))
        //
        // (= "A" (str.replace "" y x))
        let empty_repl_axy = n!(nm, AND, n!(nm, EQUAL, y, empty), n!(nm, EQUAL, x, a));
        let eq_a_repl = n!(nm, EQUAL, a, n!(nm, STRING_REPLACE, empty, y, x));
        test.sameNormalForm(&empty_repl_axy, &eq_a_repl);

        // Same normal form for:
        //
        // (= "" (str.replace x "A" ""))
        //
        // (str.prefix x "A")
        let empty_repl_a = n!(nm, EQUAL, empty, n!(nm, STRING_REPLACE, x, a, empty));
        let prefix_a = n!(nm, STRING_PREFIX, x, a);
        test.sameNormalForm(&empty_repl_a, &prefix_a);

        // Same normal form for:
        //
        // (= "" (str.substr x 1 2))
        //
        // (<= (str.len x) 1)
        let empty_substr = n!(nm, EQUAL, empty, n!(nm, STRING_SUBSTR, x, one, three));
        let leq_len_x = n!(nm, LEQ, n!(nm, STRING_LENGTH, x), one);
        test.sameNormalForm(&empty_substr, &leq_len_x);

        // Different normal form for:
        //
        // (= "" (str.substr x 0 n))
        //
        // (<= n 0)
        let empty_substr_x = n!(nm, EQUAL, empty, n!(nm, STRING_SUBSTR, x, zero, n));
        let leq_n = n!(nm, LEQ, n, zero);
        test.differentNormalForms(&empty_substr_x, &leq_n);

        // Same normal form for:
        //
        // (= "" (str.substr "A" 0 n))
        //
        // (<= n 0)
        let empty_substr_a = n!(nm, EQUAL, empty, n!(nm, STRING_SUBSTR, a, zero, n));
        test.sameNormalForm(&empty_substr_a, &leq_n);

        // Same normal form for:
        //
        // (= (str.++ x x a) (str.replace y (str.++ x x a) y))
        //
        // (= (str.++ x x a) y)
        let eq_xxa_repl_y = n!(nm, EQUAL, xxa, n!(nm, STRING_REPLACE, y, xxa, y));
        let eq_xxa_y = n!(nm, EQUAL, xxa, y);
        test.sameNormalForm(&eq_xxa_repl_y, &eq_xxa_y);

        // (= (str.++ x x a) (str.replace (str.++ x x a) "A" "B")) ---> false
        let eq_xxa_repl_xxa = n!(nm, EQUAL, xxa, n!(nm, STRING_REPLACE, xxa, a, b));
        test.sameNormalForm(&eq_xxa_repl_xxa, &f);

        // Same normal form for:
        //
        // (= (str.replace x "A" "B") "")
        //
        // (= x "")
        let eq_repl = n!(nm, EQUAL, n!(nm, STRING_REPLACE, x, a, b), empty);
        let eq_x = n!(nm, EQUAL, x, empty);
        test.sameNormalForm(&eq_repl, &eq_x);

        {
            // Same normal form for:
            //
            // (= (str.replace y "A" "B") "B")
            //
            // (= (str.replace y "B" "A") "A")
            let lhs = n!(nm, EQUAL, n!(nm, STRING_REPLACE, x, a, b), b);
            let rhs = n!(nm, EQUAL, n!(nm, STRING_REPLACE, x, b, a), a);
            test.sameNormalForm(&lhs, &rhs);
        }

        {
            // Same normal form for:
            //
            // (= (str.++ x "A" y) (str.++ "A" "A" (str.substr "AAA" 0 n)))
            //
            // (= (str.++ y x) (str.++ (str.substr "AAA" 0 n) "A"))
            let lhs = n!(
                nm,
                EQUAL,
                n!(nm, STRING_CONCAT, x, a, y),
                n!(nm, STRING_CONCAT, a, a, n!(nm, STRING_SUBSTR, aaa, zero, n))
            );
            let rhs = n!(
                nm,
                EQUAL,
                n!(nm, STRING_CONCAT, x, y),
                n!(nm, STRING_CONCAT, n!(nm, STRING_SUBSTR, aaa, zero, n), a)
            );
            test.sameNormalForm(&lhs, &rhs);
        }

        {
            // Same normal form for:
            //
            // (= (str.++ "A" x) "A")
            //
            // (= x "")
            let lhs = n!(nm, EQUAL, n!(nm, STRING_CONCAT, a, x), a);
            let rhs = n!(nm, EQUAL, x, empty);
            test.sameNormalForm(&lhs, &rhs);
        }

        {
            // (= (str.++ x "A") "") ---> false
            let eq = n!(nm, EQUAL, n!(nm, STRING_CONCAT, x, a), empty);
            test.sameNormalForm(&eq, &f);
        }

        {
            // (= (str.++ x "B") "AAA") ---> false
            let eq = n!(nm, EQUAL, n!(nm, STRING_CONCAT, x, b), aaa);
            test.sameNormalForm(&eq, &f);
        }

        {
            // (= (str.++ x "AAA") "A") ---> false
            let eq = n!(nm, EQUAL, n!(nm, STRING_CONCAT, x, aaa), a);
            test.sameNormalForm(&eq, &f);
        }

        {
            // (= (str.++ "AAA" (str.substr "A" 0 n)) (str.++ x "B")) ---> false
            let eq = n!(
                nm,
                EQUAL,
                n!(
                    nm,
                    STRING_CONCAT,
                    aaa,
                    n!(nm, STRING_CONCAT, a, a, n!(nm, STRING_SUBSTR, x, zero, n))
                ),
                n!(nm, STRING_CONCAT, x, b)
            );
            test.sameNormalForm(&eq, &f);
        }

        {
            // (= (str.++ "A" (int.to.str n)) "A") -/-> false
            let eq = n!(
                nm,
                EQUAL,
                n!(nm, STRING_CONCAT, a, n!(nm, STRING_ITOS, n)),
                a
            );
            test.differentNormalForms(&eq, &f);
        }

        {
            // (= (str.++ "A" x y) (str.++ x "B" z)) --> false
            let eq = n!(
                nm,
                EQUAL,
                n!(nm, STRING_CONCAT, a, x, y),
                n!(nm, STRING_CONCAT, x, b, z)
            );
            test.sameNormalForm(&eq, &f);
        }

        {
            // (= (str.++ "B" x y) (str.++ x "AAA" z)) --> false
            let eq = n!(
                nm,
                EQUAL,
                n!(nm, STRING_CONCAT, b, x, y),
                n!(nm, STRING_CONCAT, x, aaa, z)
            );
            test.sameNormalForm(&eq, &f);
        }

        {
            let xrepl = n!(nm, STRING_REPLACE, x, a, b);

            // Same normal form for:
            //
            // (= (str.++ "B" (str.replace x "A" "B") z y w)
            //    (str.++ z x "BA" z))
            //
            // (and (= (str.++ "B" (str.replace x "A" "B") z)
            //         (str.++ z x "B"))
            //      (= (str.++ y w) (str.++ "A" z)))
            let lhs = n!(
                nm,
                EQUAL,
                n!(nm, STRING_CONCAT, b, xrepl, z, y, w),
                n!(nm, STRING_CONCAT, z, x, ba, z)
            );
            let rhs = n!(
                nm,
                AND,
                n!(
                    nm,
                    EQUAL,
                    n!(nm, STRING_CONCAT, b, xrepl, z),
                    n!(nm, STRING_CONCAT, z, x, b)
                ),
                n!(
                    nm,
                    EQUAL,
                    n!(nm, STRING_CONCAT, y, w),
                    n!(nm, STRING_CONCAT, a, z)
                )
            );
            test.sameNormalForm(&lhs, &rhs);
        }
    });
}

#[test]
fn strip_constant_endpoints() {
    with_rewriter(|_, nm| {
        let str = |s: &str| nm.mkConst(&String::new_str(s, None));
        let intType = nm.integerType();
        let strType = nm.stringType();

        let empty = str("");
        let a = str("A");
        let ab = str("AB");
        let abc = str("ABC");
        let abcd = str("ABCD");
        let bc = str("BC");
        let c = str("C");
        let cd = str("CD");
        let x = NodeManager::mkBoundVar("x", &strType);
        let y = NodeManager::mkBoundVar("y", &strType);
        let n = NodeManager::mkBoundVar("n", &intType);

        {
            // stripConstantEndpoints({ "" }, { "A" }, {}, {}, 0) ---> false
            let mut n1 = vec![empty.clone()];
            let n2 = vec![a.clone()];
            let mut nb = Vec::new();
            let mut ne = Vec::new();
            let res =
                StringsEntail::stripConstantEndpoints(&mut n1, &n2, &mut nb, &mut ne, Some(0));
            assert!(!res);
        }

        {
            // stripConstantEndpoints({ "A" }, { "A". (int.to.str n) }, {}, {}, 0)
            // ---> false
            let mut n1 = vec![a.clone()];
            let n2 = vec![a.clone(), n!(nm, STRING_ITOS, n)];
            let mut nb = Vec::new();
            let mut ne = Vec::new();
            let res =
                StringsEntail::stripConstantEndpoints(&mut n1, &n2, &mut nb, &mut ne, Some(0));
            assert!(!res);
        }

        {
            // stripConstantEndpoints({ "ABCD" }, { "C" }, {}, {}, 1)
            // ---> true
            // n1 is updated to { "CD" }
            // nb is updated to { "AB" }
            let mut n1 = vec![abcd.clone()];
            let n2 = vec![c.clone()];
            let mut nb = Vec::new();
            let mut ne = Vec::new();
            let n1r = vec![cd.clone()];
            let nbr = vec![ab.clone()];
            let res =
                StringsEntail::stripConstantEndpoints(&mut n1, &n2, &mut nb, &mut ne, Some(1));
            assert!(res);
            assert_eq!(n1, n1r);
            assert_eq!(nb, nbr);
        }

        {
            // stripConstantEndpoints({ "ABC", x }, { "CD" }, {}, {}, 1)
            // ---> true
            // n1 is updated to { "C", x }
            // nb is updated to { "AB" }
            let mut n1 = vec![abc.clone(), x.clone()];
            let n2 = vec![cd.clone()];
            let mut nb = Vec::new();
            let mut ne = Vec::new();
            let n1r = vec![c.clone(), x.clone()];
            let nbr = vec![ab.clone()];
            let res =
                StringsEntail::stripConstantEndpoints(&mut n1, &n2, &mut nb, &mut ne, Some(1));
            assert!(res);
            assert_eq!(n1, n1r);
            assert_eq!(nb, nbr);
        }

        {
            // stripConstantEndpoints({ "ABC" }, { "A" }, {}, {}, -1)
            // ---> true
            // n1 is updated to { "A" }
            // nb is updated to { "BC" }
            let mut n1 = vec![abc.clone()];
            let n2 = vec![a.clone()];
            let mut nb = Vec::new();
            let mut ne = Vec::new();
            let n1r = vec![a.clone()];
            let ner = vec![bc.clone()];
            let res =
                StringsEntail::stripConstantEndpoints(&mut n1, &n2, &mut nb, &mut ne, Some(-1));
            assert!(res);
            assert_eq!(n1, n1r);
            assert_eq!(ne, ner);
        }

        {
            // stripConstantEndpoints({ x, "ABC" }, { y, "A" }, {}, {}, -1)
            // ---> true
            // n1 is updated to { x, "A" }
            // nb is updated to { "BC" }
            let mut n1 = vec![x.clone(), abc.clone()];
            let n2 = vec![y.clone(), a.clone()];
            let mut nb = Vec::new();
            let mut ne = Vec::new();
            let n1r = vec![x.clone(), a.clone()];
            let ner = vec![bc.clone()];
            let res =
                StringsEntail::stripConstantEndpoints(&mut n1, &n2, &mut nb, &mut ne, Some(-1));
            assert!(res);
            assert_eq!(n1, n1r);
            assert_eq!(ne, ner);
        }
    });
}

#[test]
fn strip_constant_endpoints_empty() {
    with_rewriter(|test, nm| {
        let str = |s: &str| nm.mkConst(&String::new_str(s, None));
        let intType = nm.integerType();
        let strType = nm.stringType();

        let empty = str("");
        let a = str("A");
        let x = NodeManager::mkBoundVar("x", &strType);
        let y = NodeManager::mkBoundVar("y", &strType);
        let n = NodeManager::mkBoundVar("n", &intType);
        let itos = n!(nm, STRING_ITOS, n);

        // The empty string has no first or last character, hence we cannot strip
        // (str.from_int n) when comparing it with the empty string.
        {
            // stripConstantEndpoints({ x, (str.from_int n) }, { "" }, {}, {}, -1)
            // ---> false
            let mut n1 = vec![x.clone(), itos.clone()];
            let n1r = n1.clone();
            let n2 = vec![empty.clone()];
            let mut nb = Vec::new();
            let mut ne = Vec::new();
            let res =
                StringsEntail::stripConstantEndpoints(&mut n1, &n2, &mut nb, &mut ne, Some(-1));
            assert!(!res);
            assert_eq!(n1, n1r);
            assert!(nb.is_empty());
            assert!(ne.is_empty());
        }

        {
            // stripConstantEndpoints({ (str.from_int n), x }, { "" }, {}, {}, 1)
            // ---> false
            let mut n1 = vec![itos.clone(), x.clone()];
            let n1r = n1.clone();
            let n2 = vec![empty.clone()];
            let mut nb = Vec::new();
            let mut ne = Vec::new();
            let res =
                StringsEntail::stripConstantEndpoints(&mut n1, &n2, &mut nb, &mut ne, Some(1));
            assert!(!res);
            assert_eq!(n1, n1r);
            assert!(nb.is_empty());
            assert!(ne.is_empty());
        }

        {
            // stripConstantEndpoints({ (str.from_int n) }, { "", y }, {}, {}, 0)
            // ---> false
            let mut n1 = vec![itos.clone()];
            let n1r = n1.clone();
            let n2 = vec![empty.clone(), y.clone()];
            let mut nb = Vec::new();
            let mut ne = Vec::new();
            let res =
                StringsEntail::stripConstantEndpoints(&mut n1, &n2, &mut nb, &mut ne, Some(0));
            assert!(!res);
            assert_eq!(n1, n1r);
            assert!(nb.is_empty());
            assert!(ne.is_empty());
        }

        {
            // stripConstantEndpoints({ x, (str.from_int n) }, { "A" }, {}, {}, -1)
            // ---> true
            // n1 is updated to { x }
            // ne is updated to { (str.from_int n) }
            let mut n1 = vec![x.clone(), itos.clone()];
            let n2 = vec![a.clone()];
            let mut nb = Vec::new();
            let mut ne = Vec::new();
            let n1r = vec![x.clone()];
            let ner = vec![itos.clone()];
            let res =
                StringsEntail::stripConstantEndpoints(&mut n1, &n2, &mut nb, &mut ne, Some(-1));
            assert!(res);
            assert_eq!(n1, n1r);
            assert!(nb.is_empty());
            assert_eq!(ne, ner);
        }

        let id = ProofRewriteRule::MACRO_STR_STRIP_ENDPOINTS;
        {
            // (str.contains (str.++ x (str.from_int n)) "A") --->
            // (str.contains x "A")
            let t = n!(nm, STRING_CONTAINS, n!(nm, STRING_CONCAT, x, itos), a);
            let res = test.strRewriter.rewriteViaRule(id, &t);
            assert_eq!(res, n!(nm, STRING_CONTAINS, x, a));
        }

        {
            // (str.contains (str.++ x (str.from_int n)) "") is not rewritten
            let t = n!(nm, STRING_CONTAINS, n!(nm, STRING_CONCAT, x, itos), empty);
            assert!(test.strRewriter.rewriteViaRule(id, &t).isNull());
        }

        {
            // (str.replace (str.from_int n) (str.++ "" y) "A") is not rewritten, in
            // particular not to
            //   (str.++ (str.from_int n) (str.replace "" (str.++ "" y) "A")),
            // which is "1A" and not "A1" for n = 1 and y = "".
            let t = n!(nm, STRING_REPLACE, itos, n!(nm, STRING_CONCAT, empty, y), a);
            assert!(test.strRewriter.rewriteViaRule(id, &t).isNull());
        }
    });
}

#[test]
fn overlap_split_ctn() {
    with_rewriter(|test, nm| {
        let str = |s: &str| nm.mkConst(&String::new_str(s, None));
        let intType = nm.integerType();
        let strType = nm.stringType();

        let a = str("A");
        let b = str("B");
        let ab = str("AB");
        let ba = str("BA");
        let x = NodeManager::mkBoundVar("x", &strType);
        let y = NodeManager::mkBoundVar("y", &strType);
        let i = NodeManager::mkBoundVar("i", &intType);
        let three = nm.mkConstInt(&Rational::from(3));
        let id = ProofRewriteRule::STR_OVERLAP_SPLIT_CTN;

        {
            // (str.contains (str.++ x "B" y) "A") --->
            // (or (str.contains x "A") (str.contains y "A"))
            let t = n!(nm, STRING_CONTAINS, n!(nm, STRING_CONCAT, x, b, y), a);
            let res = test.strRewriter.rewriteViaRule(id, &t);
            let expected = n!(
                nm,
                OR,
                n!(nm, STRING_CONTAINS, x, a),
                n!(nm, STRING_CONTAINS, y, a)
            );
            assert_eq!(res, expected);
        }

        {
            // (str.contains (str.++ x "AB" y) "BA") is not rewritten, since "AB" and
            // "BA" overlap
            let t = n!(nm, STRING_CONTAINS, n!(nm, STRING_CONCAT, x, ab, y), ba);
            assert!(test.strRewriter.rewriteViaRule(id, &t).isNull());
        }

        // The rule does not apply if the first argument is not a concatenation.
        {
            // (str.contains (str.replace x "B" y) "A") is not rewritten, in
            // particular not to (or (str.contains x "A") (str.contains y "A")), which
            // differs from it for x = "" and y = "A".
            let t = n!(nm, STRING_CONTAINS, n!(nm, STRING_REPLACE, x, b, y), a);
            assert!(test.strRewriter.rewriteViaRule(id, &t).isNull());
        }

        {
            // (str.contains (str.substr x 3 i) "A") is not rewritten
            let t = n!(nm, STRING_CONTAINS, n!(nm, STRING_SUBSTR, x, three, i), a);
            assert!(test.strRewriter.rewriteViaRule(id, &t).isNull());
        }
    });
}

#[test]
fn overlap_endpoints_ctn() {
    with_rewriter(|test, nm| {
        let str = |s: &str| nm.mkConst(&String::new_str(s, None));
        let intType = nm.integerType();
        let strType = nm.stringType();

        let a = str("A");
        let b = str("B");
        let c = str("C");
        let d = str("D");
        let x = NodeManager::mkBoundVar("x", &strType);
        let y = NodeManager::mkBoundVar("y", &strType);
        let i = NodeManager::mkBoundVar("i", &intType);
        let three = nm.mkConstInt(&Rational::from(3));
        let id = ProofRewriteRule::STR_OVERLAP_ENDPOINTS_CTN;
        let axb = n!(nm, STRING_CONCAT, a, x, b);
        let cyd = n!(nm, STRING_CONCAT, c, y, d);

        {
            // (str.contains (str.++ "A" x "B") (str.++ "C" y "D")) --->
            // (str.contains x (str.++ "C" y "D"))
            let t = n!(nm, STRING_CONTAINS, axb, cyd);
            let res = test.strRewriter.rewriteViaRule(id, &t);
            assert_eq!(res, n!(nm, STRING_CONTAINS, x, cyd));
        }

        // The rule does not apply if an argument is not a concatenation.
        {
            // (str.contains (str.replace "A" x "B") (str.++ "C" y "D")) is not
            // rewritten, in particular not to (str.contains x (str.++ "C" y "D")),
            // which differs from it for x = "CD" and y = "".
            let t = n!(nm, STRING_CONTAINS, n!(nm, STRING_REPLACE, a, x, b), cyd);
            assert!(test.strRewriter.rewriteViaRule(id, &t).isNull());
        }

        {
            // (str.contains (str.++ "A" x "C") (str.replace "B" y "A")) is not
            // rewritten, in particular not to
            // (str.contains x (str.replace "B" y "A")), which differs from it for
            // x = "B" and y = "".
            let t = n!(
                nm,
                STRING_CONTAINS,
                n!(nm, STRING_CONCAT, a, x, c),
                n!(nm, STRING_REPLACE, b, y, a)
            );
            assert!(test.strRewriter.rewriteViaRule(id, &t).isNull());
        }

        {
            // (str.contains (str.++ "A" x "B") (str.substr "C" i 3)) is not rewritten
            let t = n!(nm, STRING_CONTAINS, axb, n!(nm, STRING_SUBSTR, c, i, three));
            assert!(test.strRewriter.rewriteViaRule(id, &t).isNull());
        }
    });
}

#[test]
fn overlap_endpoints_indexof() {
    with_rewriter(|test, nm| {
        let str = |s: &str| nm.mkConst(&String::new_str(s, None));
        let strType = nm.stringType();

        let b = str("B");
        let d = str("D");
        let x = NodeManager::mkBoundVar("x", &strType);
        let y = NodeManager::mkBoundVar("y", &strType);
        let zero = nm.mkConstInt(&Rational::from(0));
        let id = ProofRewriteRule::STR_OVERLAP_ENDPOINTS_INDEXOF;
        let xb = n!(nm, STRING_CONCAT, x, b);
        let yd = n!(nm, STRING_CONCAT, y, d);

        {
            // (str.indexof (str.++ x "B") (str.++ y "D") 0) --->
            // (str.indexof x (str.++ y "D") 0)
            let t = n!(nm, STRING_INDEXOF, xb, yd, zero);
            let res = test.strRewriter.rewriteViaRule(id, &t);
            assert_eq!(res, n!(nm, STRING_INDEXOF, x, yd, zero));
        }

        // The rule does not apply if an argument is not a concatenation.
        {
            // (str.indexof (str.at x 0) (str.++ y "D") 0) is not rewritten
            let t = n!(nm, STRING_INDEXOF, n!(nm, STRING_CHARAT, x, zero), yd, zero);
            assert!(test.strRewriter.rewriteViaRule(id, &t).isNull());
        }

        {
            // (str.indexof (str.++ x "B") (str.at y 0) 0) is not rewritten
            let t = n!(nm, STRING_INDEXOF, xb, n!(nm, STRING_CHARAT, y, zero), zero);
            assert!(test.strRewriter.rewriteViaRule(id, &t).isNull());
        }
    });
}

#[test]
fn overlap_endpoints_replace() {
    with_rewriter(|test, nm| {
        let str = |s: &str| nm.mkConst(&String::new_str(s, None));
        let strType = nm.stringType();

        let a = str("A");
        let b = str("B");
        let c = str("C");
        let d = str("D");
        let x = NodeManager::mkBoundVar("x", &strType);
        let y = NodeManager::mkBoundVar("y", &strType);
        let z = NodeManager::mkBoundVar("z", &strType);
        let id = ProofRewriteRule::STR_OVERLAP_ENDPOINTS_REPLACE;
        let cyd = n!(nm, STRING_CONCAT, c, y, d);

        {
            // (str.replace (str.++ "A" x "B") (str.++ "C" y "D") z) --->
            // (str.++ "A" (str.replace x (str.++ "C" y "D") z) "B")
            let t = n!(nm, STRING_REPLACE, n!(nm, STRING_CONCAT, a, x, b), cyd, z);
            let res = test.strRewriter.rewriteViaRule(id, &t);
            let expected = n!(nm, STRING_CONCAT, a, n!(nm, STRING_REPLACE, x, cyd, z), b);
            assert_eq!(res, expected);
        }

        // The rule does not apply if an argument is not a concatenation.
        {
            // (str.replace (str.replace_all "A" x "B") (str.++ "C" y "D") z) is not
            // rewritten, in particular not to
            // (str.++ "A" (str.replace x (str.++ "C" y "D") z) "B"), which differs
            // from it for x = "".
            let t = n!(
                nm,
                STRING_REPLACE,
                n!(nm, STRING_REPLACE_ALL, a, x, b),
                cyd,
                z
            );
            assert!(test.strRewriter.rewriteViaRule(id, &t).isNull());
        }

        {
            // (str.replace (str.++ "A" x "C") (str.replace "B" y "A") z) is not
            // rewritten, in particular not to
            // (str.++ "A" (str.replace x (str.replace "B" y "A") z) "C"), which
            // differs from it for x = "B", y = "" and z = "".
            let t = n!(
                nm,
                STRING_REPLACE,
                n!(nm, STRING_CONCAT, a, x, c),
                n!(nm, STRING_REPLACE, b, y, a),
                z
            );
            assert!(test.strRewriter.rewriteViaRule(id, &t).isNull());
        }
    });
}

#[test]
fn rewrite_membership() {
    with_rewriter(|test, nm| {
        let str = |s: &str| nm.mkConst(&String::new_str(s, None));
        let strType = nm.stringType();

        let abc = str("ABC");
        let re_abc = n!(nm, STRING_TO_REGEXP, abc);
        let x = NodeManager::mkBoundVar("x", &strType);

        {
            // Same normal form for:
            //
            // (str.in.re x (re.++ (re.* re.allchar)
            //                     (re.* re.allchar)
            //                     (str.to.re "ABC")
            //                     (re.* re.allchar)))
            //
            // (str.contains x "ABC")
            let sig_star = n!(nm, REGEXP_STAR, n!(nm, REGEXP_ALLCHAR));
            let lhs = n!(
                nm,
                STRING_IN_REGEXP,
                x,
                n!(nm, REGEXP_CONCAT, sig_star, sig_star, re_abc, sig_star)
            );
            let rhs = n!(nm, STRING_CONTAINS, x, abc);
            test.sameNormalForm(&lhs, &rhs);
        }

        {
            // Different normal forms for:
            //
            // (str.in.re x (re.++ (re.* re.allchar) (str.to.re "ABC")))
            //
            // (str.contains x "ABC")
            let sig_star = n!(nm, REGEXP_STAR, n!(nm, REGEXP_ALLCHAR));
            let lhs = n!(
                nm,
                STRING_IN_REGEXP,
                x,
                n!(nm, REGEXP_CONCAT, sig_star, re_abc)
            );
            let rhs = n!(nm, STRING_CONTAINS, x, abc);
            test.differentNormalForms(&lhs, &rhs);
        }
    });
}

#[test]
fn rewrite_regexp_concat() {
    with_rewriter(|test, nm| {
        let strType = nm.stringType();

        let x = NodeManager::mkBoundVar("x", &strType);
        let y = NodeManager::mkBoundVar("y", &strType);
        let allStar = n!(nm, REGEXP_STAR, n!(nm, REGEXP_ALLCHAR));
        let xReg = n!(nm, STRING_TO_REGEXP, x);
        let yReg = n!(nm, STRING_TO_REGEXP, y);

        {
            // In normal form:
            //
            // (re.++ (re.* re.allchar) (re.union (str.to.re x) (str.to.re y)))
            let n = n!(nm, REGEXP_CONCAT, allStar, n!(nm, REGEXP_UNION, xReg, yReg));
            test.inNormalForm(&n);
        }

        {
            // In normal form:
            //
            // (re.++ (str.to.re x) (re.* re.allchar))
            let n = n!(nm, REGEXP_CONCAT, xReg, allStar);
            test.inNormalForm(&n);
        }
    });
}
