//! Port of src/theory/arith/linear/matrix.{h,cpp}: a sparse matrix whose
//! entries are linked in rows and columns.
//!
//! cvc5 instantiates Matrix only with Rational, so its methods are those of
//! `Matrix<Rational>`. The tableau, a Matrix, is shared by the linear
//! solver's modules, so the matrix's methods take `&self` and what they
//! change is in cells (docs/porting.md, "Mutual references"); no borrow is
//! held across a call to a CoefficientChangeCallback, whose methods take
//! `&self` too. A MatrixVector (a row or a column) points to the entry vector
//! of the matrix that holds it; in eikon that vector is an argument of the
//! methods that follow the pointer (`insert`, `remove`, `begin`), always the
//! holding matrix's. The iterators are C++'s: `getID`, `star` (unary `*`,
//! which returns a `Ref`), `inc` (`++`) and `atEnd`. The two
//! `rowPlusBufferTimesConstant` overloads are one function whose callback is
//! an `Option`, each case doing what its overload does.
//!
//! Left out: multiplyRowByConstant, rowPlusRowTimesConstant and
//! increaseSizeTo, which only the approximate simplex calls, and it needs
//! GLPK, which the safe build does not link; loadSignQueries,
//! densityMeasure with the numNonZeroEntries functions it alone calls,
//! getEntryCapacity, getNumEntriesInTableau and debugCountRowLength, which
//! nothing calls; `d_zero`, which nothing reads, and with it the argument of
//! the constructor that sets it; the copy constructor and assignment, as
//! nothing copies a matrix; and the printing functions, which serve only
//! tracing, omitted as in the safe build.

use std::cell::{Cell, Ref, RefCell};
use std::collections::VecDeque;
use std::marker::PhantomData;

use crate::Assert;
use crate::theory::arith::linear::arithvar::{ARITHVAR_SENTINEL, ArithVar};
use crate::util::dense_map::DenseMap;
use crate::util::index::Index;
use crate::util::rational::Rational;

pub type EntryID = Index;
pub const ENTRYID_SENTINEL: EntryID = EntryID::MAX;

pub type RowIndex = Index;
pub const ROW_INDEX_SENTINEL: RowIndex = RowIndex::MAX;

pub trait CoefficientChangeCallback {
    fn update(&self, ridx: RowIndex, nb: ArithVar, oldSgn: i32, currSgn: i32);
    fn multiplyRow(&self, ridx: RowIndex, Sgn: i32);
    fn canUseRow(&self, ridx: RowIndex) -> bool;
}

pub struct NoEffectCCCB;

impl CoefficientChangeCallback for NoEffectCCCB {
    fn update(&self, _ridx: RowIndex, _nb: ArithVar, _oldSgn: i32, _currSgn: i32) {}
    fn multiplyRow(&self, _ridx: RowIndex, _sgn: i32) {}
    fn canUseRow(&self, _ridx: RowIndex) -> bool {
        false
    }
}

#[derive(Clone, Debug)]
pub struct MatrixEntry<T> {
    d_rowIndex: RowIndex,
    d_colVar: ArithVar,

    d_nextRow: EntryID,
    d_nextCol: EntryID,

    d_prevRow: EntryID,
    d_prevCol: EntryID,

    d_coefficient: T,
}

impl<T: Default> Default for MatrixEntry<T> {
    fn default() -> MatrixEntry<T> {
        MatrixEntry {
            d_rowIndex: ROW_INDEX_SENTINEL,
            d_colVar: ARITHVAR_SENTINEL,
            d_nextRow: ENTRYID_SENTINEL,
            d_nextCol: ENTRYID_SENTINEL,
            d_prevRow: ENTRYID_SENTINEL,
            d_prevCol: ENTRYID_SENTINEL,
            d_coefficient: T::default(),
        }
    }
}

impl<T> MatrixEntry<T> {
    pub fn new(row: RowIndex, col: ArithVar, coeff: T) -> MatrixEntry<T> {
        MatrixEntry {
            d_rowIndex: row,
            d_colVar: col,
            d_nextRow: ENTRYID_SENTINEL,
            d_nextCol: ENTRYID_SENTINEL,
            d_prevRow: ENTRYID_SENTINEL,
            d_prevCol: ENTRYID_SENTINEL,
            d_coefficient: coeff,
        }
    }

    fn unusedConsistent(&self) -> bool {
        (self.d_rowIndex == ROW_INDEX_SENTINEL && self.d_colVar == ARITHVAR_SENTINEL)
            || (self.d_rowIndex != ROW_INDEX_SENTINEL && self.d_colVar != ARITHVAR_SENTINEL)
    }

    pub fn getNextRowEntryID(&self) -> EntryID {
        self.d_nextRow
    }

    pub fn getNextColEntryID(&self) -> EntryID {
        self.d_nextCol
    }
    pub fn getPrevRowEntryID(&self) -> EntryID {
        self.d_prevRow
    }

    pub fn getPrevColEntryID(&self) -> EntryID {
        self.d_prevCol
    }

    pub fn setNextRowEntryID(&mut self, id: EntryID) {
        self.d_nextRow = id;
    }
    pub fn setNextColEntryID(&mut self, id: EntryID) {
        self.d_nextCol = id;
    }
    pub fn setPrevRowEntryID(&mut self, id: EntryID) {
        self.d_prevRow = id;
    }
    pub fn setPrevColEntryID(&mut self, id: EntryID) {
        self.d_prevCol = id;
    }

    pub fn getRowIndex(&self) -> RowIndex {
        self.d_rowIndex
    }

    pub fn getColVar(&self) -> ArithVar {
        self.d_colVar
    }

    pub fn getCoefficient(&self) -> &T {
        &self.d_coefficient
    }

    /// The non-`const` `getCoefficient()`.
    pub fn getCoefficient_mut(&mut self) -> &mut T {
        &mut self.d_coefficient
    }

    pub fn setCoefficient(&mut self, t: T) {
        self.d_coefficient = t;
    }

    pub fn markBlank(&mut self) {
        self.d_rowIndex = ROW_INDEX_SENTINEL;
        self.d_colVar = ARITHVAR_SENTINEL;
    }

    pub fn blank(&self) -> bool {
        Assert!(self.unusedConsistent());

        self.d_rowIndex == ROW_INDEX_SENTINEL
    }
}

#[derive(Debug)]
pub struct MatrixEntryVector<T> {
    d_entries: Vec<MatrixEntry<T>>,
    d_freedEntries: VecDeque<EntryID>,

    d_size: u32,
}

impl<T> Default for MatrixEntryVector<T> {
    fn default() -> MatrixEntryVector<T> {
        MatrixEntryVector {
            d_entries: Vec::new(),
            d_freedEntries: VecDeque::new(),
            d_size: 0,
        }
    }
}

impl<T: Default> MatrixEntryVector<T> {
    /// `operator[]`
    pub fn at(&self, id: EntryID) -> &MatrixEntry<T> {
        Assert!(self.inBounds(id));
        &self.d_entries[id as usize]
    }

    pub fn get(&mut self, id: EntryID) -> &mut MatrixEntry<T> {
        Assert!(self.inBounds(id));
        &mut self.d_entries[id as usize]
    }

    pub fn freeEntry(&mut self, id: EntryID) {
        Assert!(self.get(id).blank());
        Assert!(self.d_size > 0);

        self.d_freedEntries.push_back(id);
        self.d_size -= 1;
    }

    pub fn newEntry(&mut self) -> EntryID {
        let newId = match self.d_freedEntries.pop_front() {
            None => {
                let newId = self.d_entries.len() as EntryID;
                self.d_entries.push(MatrixEntry::default());
                newId
            }
            Some(newId) => newId,
        };
        self.d_size += 1;
        newId
    }

    pub fn size(&self) -> u32 {
        self.d_size
    }

    fn inBounds(&self, id: EntryID) -> bool {
        (id as usize) < self.d_entries.len()
    }
}

/// `MatrixVector<T, isRow>::Iterator`
pub struct MatrixVectorIterator<'a, T, const isRow: bool> {
    d_curr: EntryID,
    d_entries: &'a RefCell<MatrixEntryVector<T>>,
}

impl<'a, T: Default, const isRow: bool> MatrixVectorIterator<'a, T, isRow> {
    pub fn new(start: EntryID, entries: &'a RefCell<MatrixEntryVector<T>>) -> Self {
        MatrixVectorIterator {
            d_curr: start,
            d_entries: entries,
        }
    }

    pub fn getID(&self) -> EntryID {
        self.d_curr
    }

    /// `operator*`
    pub fn star(&self) -> Ref<'a, MatrixEntry<T>> {
        Assert!(!self.atEnd());
        let d_curr = self.d_curr;
        Ref::map(self.d_entries.borrow(), |entries| entries.at(d_curr))
    }

    /// `operator++`
    pub fn inc(&mut self) {
        Assert!(!self.atEnd());
        let entries = self.d_entries.borrow();
        let entry = entries.at(self.d_curr);
        self.d_curr = if isRow {
            entry.getNextRowEntryID()
        } else {
            entry.getNextColEntryID()
        };
    }

    pub fn atEnd(&self) -> bool {
        self.d_curr == ENTRYID_SENTINEL
    }
}

#[derive(Clone, Debug)]
pub struct MatrixVector<T, const isRow: bool> {
    d_head: EntryID,
    d_size: u32,
    d_entries: PhantomData<T>,
}

impl<T: Default, const isRow: bool> Default for MatrixVector<T, isRow> {
    fn default() -> Self {
        MatrixVector::new()
    }
}

impl<T: Default, const isRow: bool> MatrixVector<T, isRow> {
    pub fn new() -> Self {
        MatrixVector {
            d_head: ENTRYID_SENTINEL,
            d_size: 0,
            d_entries: PhantomData,
        }
    }

    /// `begin()`
    pub fn begin<'a>(
        &self,
        entries: &'a RefCell<MatrixEntryVector<T>>,
    ) -> MatrixVectorIterator<'a, T, isRow> {
        MatrixVectorIterator::new(self.d_head, entries)
    }

    pub fn getHead(&self) -> EntryID {
        self.d_head
    }

    pub fn getSize(&self) -> u32 {
        self.d_size
    }

    pub fn insert(&mut self, entries: &mut MatrixEntryVector<T>, newId: EntryID) {
        if isRow {
            entries.get(newId).setNextRowEntryID(self.d_head);

            if self.d_head != ENTRYID_SENTINEL {
                entries.get(self.d_head).setPrevRowEntryID(newId);
            }
        } else {
            entries.get(newId).setNextColEntryID(self.d_head);

            if self.d_head != ENTRYID_SENTINEL {
                entries.get(self.d_head).setPrevColEntryID(newId);
            }
        }

        self.d_head = newId;
        self.d_size += 1;
    }
    pub fn remove(&mut self, entries: &mut MatrixEntryVector<T>, id: EntryID) {
        Assert!(self.d_size > 0);
        self.d_size -= 1;
        if isRow {
            let prevRow = entries.get(id).getPrevRowEntryID();
            let nextRow = entries.get(id).getNextRowEntryID();

            if self.d_head == id {
                self.d_head = nextRow;
            }
            if prevRow != ENTRYID_SENTINEL {
                entries.get(prevRow).setNextRowEntryID(nextRow);
            }
            if nextRow != ENTRYID_SENTINEL {
                entries.get(nextRow).setPrevRowEntryID(prevRow);
            }
        } else {
            let prevCol = entries.get(id).getPrevColEntryID();
            let nextCol = entries.get(id).getNextColEntryID();

            if self.d_head == id {
                self.d_head = nextCol;
            }

            if prevCol != ENTRYID_SENTINEL {
                entries.get(prevCol).setNextColEntryID(nextCol);
            }
            if nextCol != ENTRYID_SENTINEL {
                entries.get(nextCol).setPrevColEntryID(prevCol);
            }
        }
    }
}

pub type RowVector<T> = MatrixVector<T, true>;
pub type ColumnVector<T> = MatrixVector<T, false>;

pub type RowIterator<'a, T> = MatrixVectorIterator<'a, T, true>;
pub type ColIterator<'a, T> = MatrixVectorIterator<'a, T, false>;

type PosUsedPair = (EntryID, bool);
type RowToPosUsedPairMap = DenseMap<PosUsedPair>;

pub struct Matrix<T> {
    // RowTable : RowID |-> RowVector
    pub(crate) d_rows: RefCell<Vec<RowVector<T>>>,

    // ColumnTable : ArithVar |-> ColumnVector
    pub(crate) d_columns: RefCell<Vec<ColumnVector<T>>>,

    /// The merge buffer is used to store a row in order to optimize row
    /// addition.
    pub(crate) d_mergeBuffer: RefCell<RowToPosUsedPairMap>,

    /// The row that is in the merge buffer.
    pub(crate) d_rowInMergeBuffer: Cell<RowIndex>,

    pub(crate) d_entriesInUse: Cell<u32>,
    pub(crate) d_entries: RefCell<MatrixEntryVector<T>>,

    pub(crate) d_pool: RefCell<Vec<RowIndex>>,

    /// Never changed; in a RefCell so that findEntry can return a `Ref` to it.
    d_failedFind: RefCell<MatrixEntry<T>>,
}

impl Default for Matrix<Rational> {
    fn default() -> Matrix<Rational> {
        Matrix::new()
    }
}

impl Matrix<Rational> {
    /// Constructs an empty Matrix.
    pub fn new() -> Matrix<Rational> {
        Matrix {
            d_rows: RefCell::new(Vec::new()),
            d_columns: RefCell::new(Vec::new()),
            d_mergeBuffer: RefCell::new(RowToPosUsedPairMap::default()),
            d_rowInMergeBuffer: Cell::new(ROW_INDEX_SENTINEL),
            d_entriesInUse: Cell::new(0),
            d_entries: RefCell::new(MatrixEntryVector::default()),
            d_pool: RefCell::new(Vec::new()),
            d_failedFind: RefCell::new(MatrixEntry::default()),
        }
    }

    pub(crate) fn addEntry(&self, row: RowIndex, col: ArithVar, coeff: &Rational) {
        Assert!(*coeff != 0);
        Assert!((row as usize) < self.d_rows.borrow().len());
        Assert!((col as usize) < self.d_columns.borrow().len());

        let mut d_entries = self.d_entries.borrow_mut();
        let newId = d_entries.newEntry();
        let newEntry = d_entries.get(newId);
        *newEntry = MatrixEntry::new(row, col, coeff.clone());

        Assert!(*newEntry.getCoefficient() != 0);

        self.d_entriesInUse.set(self.d_entriesInUse.get() + 1);

        self.d_rows.borrow_mut()[row as usize].insert(&mut d_entries, newId);
        self.d_columns.borrow_mut()[col as usize].insert(&mut d_entries, newId);
    }

    pub(crate) fn removeEntry(&self, id: EntryID) {
        Assert!(self.d_entriesInUse.get() > 0);
        self.d_entriesInUse.set(self.d_entriesInUse.get() - 1);

        let mut d_entries = self.d_entries.borrow_mut();
        let entry = d_entries.get(id);

        let ridx = entry.getRowIndex();
        let col = entry.getColVar();

        Assert!(self.d_rows.borrow()[ridx as usize].getSize() > 0);
        Assert!(self.d_columns.borrow()[col as usize].getSize() > 0);

        self.d_rows.borrow_mut()[ridx as usize].remove(&mut d_entries, id);
        self.d_columns.borrow_mut()[col as usize].remove(&mut d_entries, id);

        d_entries.get(id).markBlank();

        d_entries.freeEntry(id);
    }

    fn requestRowIndex(&self) -> RowIndex {
        let pooled = self.d_pool.borrow_mut().pop();
        match pooled {
            None => {
                let mut d_rows = self.d_rows.borrow_mut();
                let ridx = d_rows.len() as RowIndex;
                d_rows.push(RowVector::new());
                ridx
            }
            Some(rid) => rid,
        }
    }

    fn releaseRowIndex(&self, rid: RowIndex) {
        self.d_pool.borrow_mut().push(rid);
    }

    pub fn getNumRows(&self) -> usize {
        self.d_rows.borrow().len()
    }

    pub fn getNumColumns(&self) -> usize {
        self.d_columns.borrow().len()
    }

    pub fn increaseSize(&self) {
        self.d_columns.borrow_mut().push(ColumnVector::new());
    }

    pub fn getRow(&self, r: RowIndex) -> Ref<'_, RowVector<Rational>> {
        Assert!((r as usize) < self.d_rows.borrow().len());
        Ref::map(self.d_rows.borrow(), |d_rows| &d_rows[r as usize])
    }

    pub fn getColumn(&self, v: ArithVar) -> Ref<'_, ColumnVector<Rational>> {
        Assert!((v as usize) < self.d_columns.borrow().len());
        Ref::map(self.d_columns.borrow(), |d_columns| &d_columns[v as usize])
    }

    pub fn getRowLength(&self, r: RowIndex) -> u32 {
        self.getRow(r).getSize()
    }

    pub fn getColLength(&self, x: ArithVar) -> u32 {
        self.getColumn(x).getSize()
    }

    /// Adds a row to the matrix.
    /// The new row is equivalent to:
    ///   \sum_i coeffs[i] * variables[i]
    pub fn addRow(&self, coeffs: &[Rational], variables: &[ArithVar]) -> RowIndex {
        let ridx = self.requestRowIndex();

        // RowIndex ridx = d_rows.size();
        // d_rows.push_back(RowVectorT(&d_entries));

        for (coeff, &var_i) in coeffs.iter().zip(variables) {
            Assert!((var_i as usize) < self.getNumColumns());
            self.addEntry(ridx, var_i, coeff);
        }

        ridx
    }

    pub fn loadRowIntoBuffer(&self, rid: RowIndex) {
        Assert!(self.d_mergeBuffer.borrow().empty());
        Assert!(self.d_rowInMergeBuffer.get() == ROW_INDEX_SENTINEL);

        let mut i = self.getRow(rid).begin(&self.d_entries);
        while !i.atEnd() {
            let id = i.getID();
            let colVar = i.star().getColVar();
            self.d_mergeBuffer.borrow_mut().set(colVar, &(id, false));
            i.inc();
        }

        self.d_rowInMergeBuffer.set(rid);
    }

    pub fn clearBuffer(&self) {
        Assert!(self.d_rowInMergeBuffer.get() != ROW_INDEX_SENTINEL);

        self.d_rowInMergeBuffer.set(ROW_INDEX_SENTINEL);
        self.d_mergeBuffer.borrow_mut().purge();
    }

    /// to += mult * buffer.
    /// Invalidates coefficients on the row.
    /// (mult should never be a direct copy of a coefficient!)
    ///
    /// eikon: with `cb`, the overload that reports each change of sign of a
    /// coefficient to it.
    pub fn rowPlusBufferTimesConstant(
        &self,
        to: RowIndex,
        mult: &Rational,
        cb: Option<&dyn CoefficientChangeCallback>,
    ) {
        let d_rowInMergeBuffer = self.d_rowInMergeBuffer.get();
        Assert!(d_rowInMergeBuffer != ROW_INDEX_SENTINEL);
        Assert!(to != ROW_INDEX_SENTINEL);

        Assert!(self.debugNoZeroCoefficients(to));
        Assert!(self.debugNoZeroCoefficients(d_rowInMergeBuffer));

        Assert!(*mult != 0);

        let mut i = self.getRow(to).begin(&self.d_entries);
        while !i.atEnd() {
            let id = i.getID();
            let colVar = i.star().getColVar();

            i.inc();

            if self.d_mergeBuffer.borrow().isKey(colVar) {
                let bufferEntry = self.d_mergeBuffer.borrow()[colVar].0;
                Assert!(!self.d_mergeBuffer.borrow()[colVar].1);
                self.d_mergeBuffer.borrow_mut().get(colVar).1 = true;

                let (coeffOldSgn, coeffNewSgn) = {
                    let mut d_entries = self.d_entries.borrow_mut();
                    let add = mult * d_entries.at(bufferEntry).getCoefficient();
                    let coeff = d_entries.get(id).getCoefficient_mut();
                    let coeffOldSgn = coeff.sgn();
                    *coeff += add;
                    (coeffOldSgn, coeff.sgn())
                };
                match cb {
                    None => {
                        if coeffNewSgn == 0 {
                            self.removeEntry(id);
                        }
                    }
                    Some(cb) => {
                        if coeffOldSgn != coeffNewSgn {
                            cb.update(to, colVar, coeffOldSgn, coeffNewSgn);

                            if coeffNewSgn == 0 {
                                self.removeEntry(id);
                            }
                        }
                    }
                }
            }
        }

        let mut i = self.getRow(d_rowInMergeBuffer).begin(&self.d_entries);
        while !i.atEnd() {
            let (colVar, newCoeff) = {
                let entry = i.star();
                (entry.getColVar(), mult * entry.getCoefficient())
            };

            if self.d_mergeBuffer.borrow()[colVar].1 {
                self.d_mergeBuffer.borrow_mut().get(colVar).1 = false;
            } else {
                Assert!(!self.d_mergeBuffer.borrow()[colVar].1);
                self.addEntry(to, colVar, &newCoeff);

                if let Some(cb) = cb {
                    cb.update(to, colVar, 0, newCoeff.sgn());
                }
            }
            i.inc();
        }

        Assert!(self.mergeBufferIsClear());
    }

    pub fn mergeBufferIsClear(&self) -> bool {
        let d_mergeBuffer = self.d_mergeBuffer.borrow();
        for &rid in d_mergeBuffer.begin() {
            if d_mergeBuffer[rid].1 {
                return false;
            }
        }
        true
    }

    pub(crate) fn findOnRow(&self, rid: RowIndex, column: ArithVar) -> EntryID {
        let mut i = self.getRow(rid).begin(&self.d_entries);
        while !i.atEnd() {
            let id = i.getID();
            let colVar = i.star().getColVar();

            if colVar == column {
                return id;
            }
            i.inc();
        }
        ENTRYID_SENTINEL
    }

    pub(crate) fn findOnCol(&self, rid: RowIndex, column: ArithVar) -> EntryID {
        let mut i = self.getColumn(column).begin(&self.d_entries);
        while !i.atEnd() {
            let id = i.getID();
            let currRow = i.star().getRowIndex();

            if currRow == rid {
                return id;
            }
            i.inc();
        }
        ENTRYID_SENTINEL
    }

    pub(crate) fn findEntryID(&self, rid: RowIndex, col: ArithVar) -> EntryID {
        let colIsShorter = self.getColLength(col) < self.getRowLength(rid);
        if colIsShorter {
            self.findOnCol(rid, col)
        } else {
            self.findOnRow(rid, col)
        }
    }

    /// If the find fails, isUnused is true on the entry.
    pub fn findEntry(&self, rid: RowIndex, col: ArithVar) -> Ref<'_, MatrixEntry<Rational>> {
        let id = self.findEntryID(rid, col);
        if id == ENTRYID_SENTINEL {
            self.d_failedFind.borrow()
        } else {
            Ref::map(self.d_entries.borrow(), |d_entries| d_entries.at(id))
        }
    }

    pub fn size(&self) -> u32 {
        self.d_entriesInUse.get()
    }

    pub fn manipulateRowEntry(
        &self,
        row: RowIndex,
        col: ArithVar,
        c: &Rational,
        cb: &dyn CoefficientChangeCallback,
    ) {
        let id = self.findEntryID(row, col);
        let (coeffOldSgn, coeffNewSgn) = if id == ENTRYID_SENTINEL {
            self.addEntry(row, col, c);
            (0, c.sgn())
        } else {
            let mut d_entries = self.d_entries.borrow_mut();
            let t = d_entries.get(id).getCoefficient_mut();
            let coeffOldSgn = t.sgn();
            *t += c;
            (coeffOldSgn, t.sgn())
        };

        if coeffOldSgn != coeffNewSgn {
            cb.update(row, col, coeffOldSgn, coeffNewSgn);
        }
        if coeffNewSgn == 0 {
            self.removeEntry(id);
        }
    }

    pub fn removeRow(&self, rid: RowIndex) {
        let mut i = self.getRow(rid).begin(&self.d_entries);
        while !i.atEnd() {
            let id = i.getID();
            self.removeEntry(id);
            i.inc();
        }
        self.releaseRowIndex(rid);
    }

    pub(crate) fn debugNoZeroCoefficients(&self, ridx: RowIndex) -> bool {
        let mut i = self.getRow(ridx).begin(&self.d_entries);
        while !i.atEnd() {
            if *i.star().getCoefficient() == 0 {
                return false;
            }
            i.inc();
        }
        true
    }
    pub(crate) fn debugMatchingCountsForRow(&self, ridx: RowIndex) -> bool {
        let mut i = self.getRow(ridx).begin(&self.d_entries);
        while !i.atEnd() {
            let colVar = i.star().getColVar();
            let count = self.debugCountColLength(colVar);
            if count != self.getColLength(colVar) {
                return false;
            }
            i.inc();
        }
        true
    }

    pub(crate) fn debugCountColLength(&self, var: ArithVar) -> u32 {
        let mut count = 0;
        let mut i = self.getColumn(var).begin(&self.d_entries);
        while !i.atEnd() {
            count += 1;
            i.inc();
        }
        count
    }
}
