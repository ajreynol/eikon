//! Checks of the linear arithmetic normal form
//! (src/theory/arith/linear/normal_form.rs); no upstream test-file
//! counterpart. cvc5's linear solver builds its constraints from the
//! inequalities the arithmetic rewriter leaves, which are in this normal form
//! (`Comparison::isNormalAtom`); the rewriter only orients equalities, whose
//! normal form TheoryArithPrivate::setupAtom makes. These tests check that
//! agreement.

use std::rc::Rc;

use eikon::theory::arith::arith_rewriter::ArithRewriter;
use eikon::theory::arith::delta_rational::DeltaRational;
use eikon::theory::arith::linear::normal_form::{
    Comparison, Constant, DioLinearForm, Polynomial, Variable,
};
use eikon::theory::booleans::theory_bool_rewriter::TheoryBoolRewriter;
use eikon::theory::builtin::theory_builtin_rewriter::TheoryBuiltinRewriter;
use eikon::theory::rewriter::Rewriter;
use eikon::theory::theory_id::*;
use eikon::{Integer, Kind, Node, NodeManager, Rational};

fn with_rewriter(f: impl FnOnce(&NodeManager, &Rewriter)) {
    let nm = NodeManager::new();
    let rr = Rewriter::new(&nm);
    let builtin = Rc::new(TheoryBuiltinRewriter::new(&nm));
    for i in 0..THEORY_LAST.0 {
        rr.registerTheoryRewriter(TheoryId(i), Some(builtin.clone()));
    }
    rr.registerTheoryRewriter(THEORY_BOOL, Some(Rc::new(TheoryBoolRewriter::new(&nm))));
    rr.registerTheoryRewriter(
        THEORY_ARITH,
        Some(Rc::new(ArithRewriter::new(&nm, &std::rc::Weak::new()))),
    );
    f(&nm, &rr);
}

#[test]
fn rewritten_atoms_are_normal() {
    with_rewriter(|nm, rr| {
        let int = nm.integerType();
        let real = nm.realType();
        let x = NodeManager::mkBoundVar("x", &int);
        let y = NodeManager::mkBoundVar("y", &int);
        let r = NodeManager::mkBoundVar("r", &real);
        let s = NodeManager::mkBoundVar("s", &real);
        let c = |q: i64| nm.mkConstInt(&Rational::from(q));
        let cr = |n: i64, d: i64| nm.mkConstReal(&Rational::new_frac(n, d));
        let lin = |a: i64, u: &Node, b: i64, v: &Node, k: i64| {
            nm.mkNode(
                Kind::ADD,
                (
                    &nm.mkNode(Kind::MULT, (&c(a), u)),
                    &nm.mkNode(Kind::MULT, (&c(b), v)),
                    &c(k),
                ),
            )
        };
        let reals = nm.mkNode(
            Kind::ADD,
            (
                &nm.mkNode(Kind::MULT, (&cr(3, 2), &r)),
                &nm.mkNode(Kind::MULT, (&cr(-2, 1), &s)),
            ),
        );
        let mut atoms = Vec::new();
        for k in [Kind::GEQ, Kind::GT, Kind::LEQ, Kind::LT] {
            atoms.push(nm.mkNode(k, (&lin(2, &x, 4, &y, 3), &c(7))));
            atoms.push(nm.mkNode(k, (&lin(-3, &x, 6, &y, 0), &c(-5))));
            atoms.push(nm.mkNode(k, (&lin(1, &x, -1, &y, 0), &c(0))));
            atoms.push(nm.mkNode(k, (&reals, &cr(1, 3))));
            atoms.push(nm.mkNode(k, (&reals, &nm.mkNode(Kind::TO_REAL, &x))));
        }
        let mut normal = 0;
        for a in &atoms {
            for lit in [a.clone(), a.notNode()] {
                let rw = rr.rewrite(&lit);
                if rw.isConst() {
                    continue;
                }
                assert!(
                    Comparison::isNormalAtom(&rw),
                    "{} rewrites to {}",
                    lit.toString(),
                    rw.toString()
                );
                let cmp = Comparison::parseNormalForm(&rw);
                // The normalized variable part has a positive leading
                // coefficient, as the constraint database needs.
                assert!(cmp.normalizedVariablePart().leadingCoefficientIsPositive());
                normal += 1;
            }
        }
        assert!(normal > 20);
    });
}

#[test]
fn comparisons_and_delta_rationals() {
    with_rewriter(|nm, _rr| {
        let int = nm.integerType();
        let x = NodeManager::mkBoundVar("x", &int);
        let px = Polynomial::mkPolynomial_v(&Variable::new(x.clone()));
        let five = Polynomial::mkPolynomial(&Constant::mkConstant_rat(nm, &Rational::from(5)));
        // x > 5 over the integers is x >= 6.
        let gt = Comparison::mkComparison(nm, Kind::GT, &px, &five);
        assert_eq!(gt.getNode().getKind(), Kind::GEQ);
        assert_eq!(*gt.getNode()[1].getConst::<Rational>(), Rational::from(6));
        assert_eq!(
            gt.normalizedDeltaRational(),
            DeltaRational::from(Rational::from(6))
        );
        // x < 5 is (not (x >= 5)): 5 - delta.
        let lt = Comparison::mkComparison(nm, Kind::LT, &px, &five);
        assert_eq!(lt.comparisonKind_self(), Kind::LT);
        assert_eq!(
            lt.normalizedDeltaRational(),
            DeltaRational::new(&Rational::from(5), &Rational::from(-1))
        );
        // x = x is true.
        let eq = Comparison::mkComparison(nm, Kind::EQUAL, &px, &px);
        assert!(eq.isBoolean());
    });
}

#[test]
fn dio_linear_forms() {
    let f = DioLinearForm::<Integer>::mkForm(
        vec![
            (3, Integer::from(4)),
            (1, Integer::from(6)),
            (3, Integer::from(-4)),
        ],
        &Integer::from(8),
    );
    assert_eq!(f.getTerms().len(), 1);
    assert_eq!(f.getCoefficient(1), Integer::from(6));
    assert_eq!(f.getCoefficient(3), Integer::from(0));
    assert_eq!(f.gcdWithConstant(), Integer::from(2));
    let g = f.exactDivide(&Integer::from(2));
    assert_eq!(*g.getConstant(), Integer::from(4));
    let (q, r) = f.computeQR(&Integer::from(4));
    assert_eq!(q.getCoefficient(1), Integer::from(1));
    assert_eq!(r.getCoefficient(1), Integer::from(2));
    assert_eq!(*q.getConstant(), Integer::from(2));
    assert!((&f - &f).isZero());
}
