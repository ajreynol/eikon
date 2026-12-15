//! Checks of the linear solver's tableau
//! (src/theory/arith/linear/{matrix,tableau,bound_counts}.rs); no upstream
//! test-file counterpart. They build small tableaux, pivot them, substitute
//! rows into one another, and check the rows and the callbacks' reports
//! against what the C++ code computes on the same steps.

use std::cell::RefCell;
use std::rc::Rc;

use eikon::Rational;
use eikon::theory::arith::linear::arithvar::ArithVar;
use eikon::theory::arith::linear::bound_counts::{BoundCounts, BoundsInfo};
use eikon::theory::arith::linear::matrix::{CoefficientChangeCallback, RowIndex};
use eikon::theory::arith::linear::tableau::Tableau;
use eikon::theory::arith::linear::tableau_sizes::TableauSizes;

/// Records each call, as `(row, var, old, new)` or `(row, MULT, sgn, 0)`.
#[derive(Default)]
struct Recorder {
    calls: RefCell<Vec<(RowIndex, ArithVar, i32, i32)>>,
}

const MULT: ArithVar = ArithVar::MAX;

impl CoefficientChangeCallback for Recorder {
    fn update(&self, ridx: RowIndex, nb: ArithVar, oldSgn: i32, currSgn: i32) {
        self.calls.borrow_mut().push((ridx, nb, oldSgn, currSgn));
    }
    fn multiplyRow(&self, ridx: RowIndex, sgn: i32) {
        self.calls.borrow_mut().push((ridx, MULT, sgn, 0));
    }
    fn canUseRow(&self, _ridx: RowIndex) -> bool {
        true
    }
}

fn q(n: i64) -> Rational {
    Rational::from(n)
}

/// The row of `basic`, as (variable, coefficient) sorted by variable.
fn row(t: &Tableau, basic: ArithVar) -> Vec<(ArithVar, Rational)> {
    let mut out = Vec::new();
    let mut i = t.basicRowIterator(basic);
    while !i.atEnd() {
        let e = i.star();
        out.push((e.getColVar(), e.getCoefficient().clone()));
        drop(e);
        i.inc();
    }
    out.sort_by_key(|(v, _)| *v);
    out
}

fn tableau(columns: usize) -> Rc<Tableau> {
    let t = Rc::new(Tableau::new());
    for _ in 0..columns {
        t.base.increaseSize();
    }
    t
}

#[test]
fn add_rows_and_pivot() {
    let t = tableau(4);
    // x3 = x0 + 2 x1
    t.addRow(3, &[q(1), q(2)], &[0, 1]);
    assert!(t.isBasic(3));
    assert_eq!(row(&t, 3), vec![(0, q(1)), (1, q(2)), (3, q(-1))]);

    // Pivot x0 in for x3: the row is multiplied by -1/1.
    let cb = Recorder::default();
    t.pivot(3, 0, &cb);
    assert!(t.isBasic(0) && !t.isBasic(3));
    assert_eq!(row(&t, 0), vec![(0, q(-1)), (1, q(-2)), (3, q(1))]);
    assert_eq!(*cb.calls.borrow(), vec![(0, MULT, -1, 0)]);
    assert_eq!(t.base.getColLength(0), 1);

    // x2 = x0 + x1, where x0 is basic: x0's row is substituted,
    // giving x2 = x3 - 2 x1 + x1 = x3 - x1.
    t.addRow(2, &[q(1), q(1)], &[0, 1]);
    assert_eq!(row(&t, 2), vec![(1, q(-1)), (2, q(-1)), (3, q(1))]);
    assert_eq!(t.base.getColLength(0), 1);
    assert_eq!(t.basicRowLength(2), 3);
    let sizes = TableauSizes::new(&t);
    assert_eq!(sizes.getRowLength(2), 3);
    assert_eq!(sizes.getColumnLength(1), 2);

    // Pivot x1 in for x2: every other row with x1 gets x1's new row.
    // x1 = x3 - x2; x0's row (-x0 - 2 x1 + x3) becomes -x0 + 2 x2 - x3.
    let cb = Recorder::default();
    t.pivot(2, 1, &cb);
    assert_eq!(row(&t, 1), vec![(1, q(-1)), (2, q(-1)), (3, q(1))]);
    assert_eq!(row(&t, 0), vec![(0, q(-1)), (2, q(2)), (3, q(-1))]);
    let calls = cb.calls.borrow();
    assert_eq!(calls[0], (1, MULT, 1, 0));
    // x0's row: x1 goes from - to 0, x3 from + to -, and x2 appears with +.
    let mut rest = calls[1..].to_vec();
    rest.sort();
    assert_eq!(rest, vec![(0, 1, -1, 0), (0, 2, 0, 1), (0, 3, 1, -1)]);
    drop(calls);
    assert_eq!(t.base.size(), 6);

    // Removing a row frees its entries for reuse.
    t.removeBasicRow(1);
    assert!(!t.isBasic(1));
    assert_eq!(t.base.size(), 3);
    assert_eq!(t.base.getColLength(3), 1);
    let entry = t.basicFindEntry(0, 2);
    assert_eq!(*entry.getCoefficient(), q(2));
    drop(entry);
    assert!(t.basicFindEntry(0, 1).blank());
}

#[test]
fn substitute_and_add_to_coefficients() {
    let t = tableau(5);
    t.addRow(3, &[q(1), q(1)], &[0, 1]);
    t.addRow(4, &[q(2), q(-1)], &[1, 2]);
    // x3's row += 3 * (x4 - x4's row): x3 = x0 + x1 + 3 (2 x1 - x2).
    let cb = Recorder::default();
    t.substitutePlusTimesConstant(3, 4, &q(3), &cb);
    assert_eq!(
        row(&t, 3),
        vec![(0, q(1)), (1, q(7)), (2, q(-3)), (3, q(-1))]
    );

    // Cancelling x0 removes its entry and reports the change of sign.
    let cb = Recorder::default();
    t.directlyAddToCoefficient(3, 0, &q(-1), &cb);
    assert_eq!(row(&t, 3), vec![(1, q(7)), (2, q(-3)), (3, q(-1))]);
    assert_eq!(*cb.calls.borrow(), vec![(0, 0, 1, 0)]);
    t.directlyAddToCoefficient(3, 0, &q(5), &cb);
    assert_eq!(row(&t, 3)[0], (0, q(5)));
}

#[test]
fn bound_counts() {
    let a = BoundCounts::new(2, 1);
    let b = BoundCounts::new(1, 1);
    assert_eq!(a + b, BoundCounts::new(3, 2));
    assert_eq!(a - b, BoundCounts::new(1, 0));
    assert!(a.geq(b) && !b.geq(a));
    assert_eq!(a.multiplyBySgn(-1), BoundCounts::new(1, 2));
    assert!(a.multiplyBySgn(0).isZero());

    let mut c = BoundCounts::new(3, 3);
    c.addInChange(-1, BoundCounts::new(1, 0), BoundCounts::new(0, 2));
    assert_eq!(c, BoundCounts::new(5, 2));
    c.addInSgn(BoundCounts::new(1, 0), 1, -1);
    assert_eq!(c, BoundCounts::new(4, 3));

    let mut i = BoundsInfo::new(a, b);
    i += BoundsInfo::new(b, b);
    assert_eq!(i.atBounds(), BoundCounts::new(3, 2));
    assert_eq!(i.hasBounds(), BoundCounts::new(2, 2));
}
