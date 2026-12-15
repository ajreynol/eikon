//! Port of src/theory/arith/linear/tableau.{h,cpp}.
//!
//! Tableau derives from `Matrix<Rational>` without virtual methods, so it
//! holds the matrix as `base`. Like the matrix, its methods take `&self`, and
//! its maps are in cells (docs/porting.md, "Mutual references").
//!
//! Left out: beginBasic and endBasic, debugPrintIsBasic, printBasicRow,
//! rowComplexity and avgRowComplexity, whose callers are all tracing, which
//! is omitted, as in the safe build, or are themselves not called.

use std::cell::{Ref, RefCell};

use crate::Assert;
use crate::theory::arith::linear::arithvar::{ArithVar, debugIsASet};
use crate::theory::arith::linear::matrix::{
    CoefficientChangeCallback, ColIterator, ENTRYID_SENTINEL, Matrix, MatrixEntry, NoEffectCCCB,
    RowIndex, RowIterator,
};
use crate::util::dense_map::DenseMap;
use crate::util::rational::Rational;

pub type Entry = MatrixEntry<Rational>;

type BasicToRowMap = DenseMap<RowIndex>;
type RowIndexToBasicMap = DenseMap<ArithVar>;

/// A Tableau is a Rational matrix that keeps its rows in solved form.
/// Each row has a basic variable with coefficient -1 that is solved.
/// Tableau is optimized for pivoting.
/// The tableau should only be updated via pivot calls.
#[derive(Default)]
pub struct Tableau {
    pub base: Matrix<Rational>,

    // Set of all of the basic variables in the tableau.
    // ArithVarMap<RowIndex> : ArithVar |-> RowIndex
    d_basic2RowIndex: RefCell<BasicToRowMap>,

    // RowIndex |-> Basic Variable
    d_rowIndex2basic: RefCell<RowIndexToBasicMap>,
}

impl Tableau {
    pub fn new() -> Tableau {
        Tableau {
            base: Matrix::new(),
            d_basic2RowIndex: RefCell::new(BasicToRowMap::default()),
            d_rowIndex2basic: RefCell::new(RowIndexToBasicMap::default()),
        }
    }

    pub fn isBasic(&self, v: ArithVar) -> bool {
        self.d_basic2RowIndex.borrow().isKey(v)
    }

    pub fn basicToRowIndex(&self, x: ArithVar) -> RowIndex {
        self.d_basic2RowIndex.borrow()[x]
    }

    pub fn rowIndexToBasic(&self, rid: RowIndex) -> ArithVar {
        Assert!(self.d_rowIndex2basic.borrow().isKey(rid));
        self.d_rowIndex2basic.borrow()[rid]
    }

    pub fn colIterator(&self, x: ArithVar) -> ColIterator<'_, Rational> {
        self.base.getColumn(x).begin(&self.base.d_entries)
    }

    pub fn ridRowIterator(&self, rid: RowIndex) -> RowIterator<'_, Rational> {
        self.base.getRow(rid).begin(&self.base.d_entries)
    }

    pub fn basicRowIterator(&self, basic: ArithVar) -> RowIterator<'_, Rational> {
        self.ridRowIterator(self.basicToRowIndex(basic))
    }

    pub fn basicFindEntry(&self, basic: ArithVar, col: ArithVar) -> Ref<'_, Entry> {
        self.base.findEntry(self.basicToRowIndex(basic), col)
    }

    /// Adds a row to the tableau.
    /// The new row is equivalent to:
    ///   basicVar = \sum_i coeffs[i] * variables[i]
    /// preconditions:
    ///   basicVar is already declared to be basic
    ///   basicVar does not have a row associated with it in the tableau.
    ///
    /// Note: each variables[i] does not have to be non-basic.
    /// Pivoting will be mimicked if it is basic.
    pub fn addRow(&self, basic: ArithVar, coefficients: &[Rational], variables: &[ArithVar]) {
        Assert!((basic as usize) < self.base.getNumColumns());
        Assert!(debugIsASet(variables));
        Assert!(coefficients.len() == variables.len());
        Assert!(!self.isBasic(basic));

        let newRow = self.base.addRow(coefficients, variables);
        self.base.addEntry(newRow, basic, &Rational::from(-1));

        Assert!(!self.d_basic2RowIndex.borrow().isKey(basic));
        Assert!(!self.d_rowIndex2basic.borrow().isKey(newRow));

        self.d_basic2RowIndex.borrow_mut().set(basic, &newRow);
        self.d_rowIndex2basic.borrow_mut().set(newRow, &basic);

        let noeffect = NoEffectCCCB;
        let cccb: &dyn CoefficientChangeCallback = &noeffect;

        for (coeff, &var) in coefficients.iter().zip(variables) {
            if self.isBasic(var) {
                let ri = self.basicToRowIndex(var);

                self.base.loadRowIntoBuffer(ri);
                self.base
                    .rowPlusBufferTimesConstant(newRow, coeff, Some(cccb));
                self.base.clearBuffer();
            }
        }

        Assert!(self.base.debugNoZeroCoefficients(newRow));
        Assert!(self.base.debugMatchingCountsForRow(newRow));
        Assert!(self.base.getColLength(basic) == 1);
    }

    /// preconditions:
    ///   x_r is basic,
    ///   x_s is non-basic, and
    ///   a_rs != 0.
    pub fn pivot(
        &self,
        oldBasic: ArithVar,
        newBasic: ArithVar,
        cb: &dyn CoefficientChangeCallback,
    ) {
        Assert!(self.isBasic(oldBasic));
        Assert!(!self.isBasic(newBasic));
        Assert!(self.base.d_mergeBuffer.borrow().empty());

        let ridx = self.basicToRowIndex(oldBasic);

        self.rowPivot(oldBasic, newBasic, cb);
        Assert!(ridx == self.basicToRowIndex(newBasic));

        self.base.loadRowIntoBuffer(ridx);

        let mut colIter = self.colIterator(newBasic);
        while !colIter.atEnd() {
            let (entryRow, coeff) = {
                let entry = colIter.star();
                (entry.getRowIndex(), entry.getCoefficient().clone())
            };

            colIter.inc(); // needs to be incremented before the variable is removed
            if entryRow == ridx {
                continue;
            }

            let to = entryRow;
            if cb.canUseRow(to) {
                self.base.rowPlusBufferTimesConstant(to, &coeff, Some(cb));
            } else {
                self.base.rowPlusBufferTimesConstant(to, &coeff, None);
            }
        }
        self.base.clearBuffer();

        // Clear the column for used for this variable

        Assert!(self.base.d_mergeBuffer.borrow().empty());
        Assert!(!self.isBasic(oldBasic));
        Assert!(self.isBasic(newBasic));
        Assert!(self.base.getColLength(newBasic) == 1);
    }

    pub fn removeBasicRow(&self, basic: ArithVar) {
        let rid = self.basicToRowIndex(basic);

        self.base.removeRow(rid);
        self.d_basic2RowIndex.borrow_mut().remove(basic);
        self.d_rowIndex2basic.borrow_mut().remove(rid);
    }

    pub fn basicRowLength(&self, basic: ArithVar) -> u32 {
        let ridx = self.basicToRowIndex(basic);
        self.base.getRowLength(ridx)
    }

    ///  to += mult * from
    /// replacing from with its row.
    pub fn substitutePlusTimesConstant(
        &self,
        to: ArithVar,
        from: ArithVar,
        mult: &Rational,
        cb: &dyn CoefficientChangeCallback,
    ) {
        if !mult.isZero() {
            let to_idx = self.basicToRowIndex(to);
            self.base.addEntry(to_idx, from, mult); // Add an entry to be cancelled out
            let from_idx = self.basicToRowIndex(from);

            cb.update(to_idx, from, 0, mult.sgn());

            self.base.loadRowIntoBuffer(from_idx);
            self.base.rowPlusBufferTimesConstant(to_idx, mult, Some(cb));
            self.base.clearBuffer();
        }
    }

    pub fn directlyAddToCoefficient(
        &self,
        rowVar: ArithVar,
        col: ArithVar,
        mult: &Rational,
        cb: &dyn CoefficientChangeCallback,
    ) {
        let ridx = self.basicToRowIndex(rowVar);
        self.base.manipulateRowEntry(ridx, col, mult, cb);
    }

    /// Changes basic to newbasic (a variable on the row).
    fn rowPivot(&self, basicOld: ArithVar, basicNew: ArithVar, cb: &dyn CoefficientChangeCallback) {
        Assert!(self.isBasic(basicOld));
        Assert!(!self.isBasic(basicNew));

        let rid = self.basicToRowIndex(basicOld);

        let newBasicID = self.base.findOnRow(rid, basicNew);

        Assert!(newBasicID != ENTRYID_SENTINEL);

        let (a_rs_sgn, negInverseA_rs) = {
            let d_entries = self.base.d_entries.borrow();
            let a_rs = d_entries.at(newBasicID).getCoefficient();
            (a_rs.sgn(), -(a_rs.inverse()))
        };

        let mut i = self.basicRowIterator(basicOld);
        while !i.atEnd() {
            let id = i.getID();
            *self
                .base
                .d_entries
                .borrow_mut()
                .get(id)
                .getCoefficient_mut() *= &negInverseA_rs;
            i.inc();
        }

        self.d_basic2RowIndex.borrow_mut().remove(basicOld);
        self.d_basic2RowIndex.borrow_mut().set(basicNew, &rid);
        self.d_rowIndex2basic.borrow_mut().set(rid, &basicNew);

        cb.multiplyRow(rid, -a_rs_sgn);
    }
}
