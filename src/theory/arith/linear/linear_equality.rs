//! Port of src/theory/arith/linear/linear_equality.{h,cpp}.
//!
//! This module maintains the relationship between a Tableau and
//! PartialModel.
//!
//! This shares with the theory a Tableau, and a PartialModel that:
//!  - satisfies the equalities in the Tableau, and
//!  - the assignment for the non-basic variables satisfies their bounds.
//!
//! This maintains the relationship needed by the SimplexDecisionProcedure.
//!
//! In the language of Simplex for DPLL(T), this provides:
//! - update()
//! - pivotAndUpdate()
//!
//! This class also provides utility functions that require
//! using both the Tableau and PartialModel.
//!
//! The module is shared (`Rc`), built with `Rc::new_cyclic` as its tracking
//! callback points back to it; it points to the partial model, the tableau
//! and the bound tracking of its TheoryArithPrivate with a `Weak`, and its
//! own state is in cells (docs/porting.md, "Mutual references"). A
//! `VarPreferenceFunction`, a pointer to a member, is a function pointer
//! taking the module. A `bool` template parameter is a const generic.
//! `rowLacksBound` returns a copy of the entry that cvc5 points to, which
//! its callers read at once. The debugging routines that only tracing runs
//! (`debugCheckTableau`, `debugCheckTracking`, `debugPivot`) are not
//! ported, nor is the printing of a Border.
//!
//! Left out, as only what safe mode never runs uses them (docs/porting.md,
//! "Safe mode decides the scope"): the update selection of the FC and SOI
//! simplex procedures (Border, BorderHeap, Cand, CompPenaltyColLength, the
//! UpdatePreferenceFunctions from `updateProduct` to `preferWitness`,
//! `basicsAtBounds`, `minBy`, `minRowLength`, `selectSlackEntry`,
//! `debugBasicAtBoundCount`, `willBeInConflictAfterPivot`,
//! `mkConflictUpdate`, `speculativeUpdate` and its helpers, the members
//! `d_increasing` to `d_lowerBoundDifference`, and the infeasibility
//! functions' `substitutePlusTimesConstant`, `directlyAddToCoefficient` and
//! `stopTrackingRowIndex`); and what the approximate simplex and the
//! attempt-solution simplex use (`updateMany`, `forceNewBasis`,
//! `applySolution`, and the statistic `d_forceTime`). Left out as nothing
//! calls it (docs/cvc5-changes.md, "Code that nothing reaches"):
//! `noPreference`.

use std::cell::{Cell, RefCell};
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::base::pointer::Pointer;
use crate::expr::node_manager::NodeManager;
use crate::theory::arith::delta_rational::DeltaRational;
use crate::theory::arith::linear::arithvar::{ARITHVAR_SENTINEL, ArithVar};
use crate::theory::arith::linear::bound_counts::{
    BoundCounts, BoundInfoMap, BoundUpdateCallback, BoundsInfo,
};
use crate::theory::arith::linear::callbacks::{
    ArithVarCallBack, BasicVarModelUpdateCallBack, FarkasConflictBuilder,
};
use crate::theory::arith::linear::constraint_forward::{
    ConstraintCP, ConstraintCPVec, ConstraintP, NullConstraint, RationalVector,
};
use crate::theory::arith::linear::matrix::{CoefficientChangeCallback, RowIndex};
use crate::theory::arith::linear::partial_model::ArithVariables;
use crate::theory::arith::linear::tableau::{Entry, Tableau};
use crate::util::rational::Rational;
use crate::util::statistics_registry::StatisticsRegistry;
use crate::util::statistics_stats::{CodeTimer, IntStat, TimerStat};

/// `ArithVar (LinearEqualityModule::*)(ArithVar, ArithVar) const`
pub type VarPreferenceFunction = fn(&LinearEqualityModule, ArithVar, ArithVar) -> ArithVar;

pub struct LinearEqualityModule {
    /// Manages information about the assignment and upper and lower bounds
    /// on the variables.
    d_variables: Weak<ArithVariables>,

    /// Reference to the Tableau to operate upon.
    d_tableau: Weak<Tableau>,

    /// Called whenever the value of a basic variable is updated.
    d_basicVariableUpdates: BasicVarModelUpdateCallBack,

    d_one: Rational,
    d_negOne: Rational,

    /// This maps each row index to its relevant bounds info.
    /// This tracks the count for how many variables on a row have bounds
    /// and how many are assigned at their bounds.
    d_btracking: Weak<RefCell<BoundInfoMap>>,
    d_areTracking: Cell<bool>,

    d_trackCallback: TrackingCallback,

    d_statistics: Statistics,
}

impl LinearEqualityModule {
    /// Initializes a LinearEqualityModule with a partial model, a tableau,
    /// and a callback function for when basic variables update their values.
    pub fn new(
        sr: &StatisticsRegistry,
        vars: &Rc<ArithVariables>,
        t: &Rc<Tableau>,
        boundsTracking: &Rc<RefCell<BoundInfoMap>>,
        f: BasicVarModelUpdateCallBack,
    ) -> Rc<LinearEqualityModule> {
        Rc::new_cyclic(|this: &Weak<LinearEqualityModule>| LinearEqualityModule {
            d_variables: Rc::downgrade(vars),
            d_tableau: Rc::downgrade(t),
            d_basicVariableUpdates: f,
            d_one: Rational::from(1),
            d_negOne: Rational::from(-1),
            d_btracking: Rc::downgrade(boundsTracking),
            d_areTracking: Cell::new(false),
            d_trackCallback: TrackingCallback::new(this),
            d_statistics: Statistics::new(sr),
        })
    }

    /// Updates the assignment of a nonbasic variable x_i to v.
    /// Also updates the assignment of basic variables accordingly.
    pub fn update(&self, x_i: ArithVar, v: &DeltaRational) {
        if self.d_areTracking.get() {
            self.updateTracked(x_i, v);
        } else {
            self.updateUntracked(x_i, v);
        }
    }

    /// Specialization of update if the module is not tracking yet (for
    /// Assert*).
    pub fn updateUntracked(&self, x_i: ArithVar, v: &DeltaRational) {
        let d_tableau = self.getTableau();
        let d_variables = self.getVariables();
        Assert!(!d_tableau.isBasic(x_i));
        Assert!(!self.d_areTracking.get());
        let assignment_x_i = d_variables.getAssignment(x_i, None).clone();
        self.d_statistics.d_statUpdates.inc();

        let diff = v - &assignment_x_i;

        let mut colIter = d_tableau.colIterator(x_i);
        while !colIter.atEnd() {
            let (x_j, a_ji) = {
                let entry = colIter.star();
                Assert!(entry.getColVar() == x_i);
                (
                    d_tableau.rowIndexToBasic(entry.getRowIndex()),
                    entry.getCoefficient().clone(),
                )
            };

            let nAssignment = &d_variables.getAssignment(x_j, None).clone() + &(&diff * &a_ji);
            d_variables.setAssignment(x_j, &nAssignment);

            self.d_basicVariableUpdates.call(x_j);
            colIter.inc();
        }

        d_variables.setAssignment(x_i, v);
    }

    /// Specialization of update if the module is not tracking yet (for
    /// Simplex).
    pub fn updateTracked(&self, x_i: ArithVar, v: &DeltaRational) {
        let _codeTimer = CodeTimer::new(&self.d_statistics.d_adjTime, None);

        let d_tableau = self.getTableau();
        let d_variables = self.getVariables();
        Assert!(!d_tableau.isBasic(x_i));
        Assert!(self.d_areTracking.get());

        self.d_statistics.d_statUpdates.inc();

        let diff = v - &d_variables.getAssignment(x_i, None).clone();

        let before = d_variables.atBoundCounts(x_i);
        d_variables.setAssignment(x_i, v);
        let after = d_variables.atBoundCounts(x_i);

        let anyChange = before != after;

        let mut colIter = d_tableau.colIterator(x_i);
        while !colIter.atEnd() {
            let (ridx, a_ji) = {
                let entry = colIter.star();
                Assert!(entry.getColVar() == x_i);
                (entry.getRowIndex(), entry.getCoefficient().clone())
            };
            let x_j = d_tableau.rowIndexToBasic(ridx);

            let nAssignment = &d_variables.getAssignment(x_j, None).clone() + &(&diff * &a_ji);
            let xjBefore = d_variables.atBoundCounts(x_j);
            d_variables.setAssignment(x_j, &nAssignment);
            let xjAfter = d_variables.atBoundCounts(x_j);

            Assert!(self.rowIndexIsTracked(ridx));
            {
                let btracking = self.d_btracking.get();
                let mut btracking = btracking.borrow_mut();
                let next_bc_k = btracking.get(ridx);
                if anyChange {
                    next_bc_k.addInAtBoundChange(a_ji.sgn(), before, after);
                }
                if xjBefore != xjAfter {
                    next_bc_k.addInAtBoundChange(-1, xjBefore, xjAfter);
                }
            }

            self.d_basicVariableUpdates.call(x_j);
            colIter.inc();
        }
    }

    /// Updates the value of a basic variable x_i to v,
    /// and then pivots x_i with the nonbasic variable in its row x_j.
    /// Updates the assignment of the other basic variables accordingly.
    pub fn pivotAndUpdate(&self, x_i: ArithVar, x_j: ArithVar, x_i_value: &DeltaRational) {
        Assert!(x_i != x_j);

        let _codeTimer = CodeTimer::new(&self.d_statistics.d_pivotTime, None);

        let d_tableau = self.getTableau();
        let d_variables = self.getVariables();
        let ridx = d_tableau.basicToRowIndex(x_i);
        let a_ij = {
            let entry_ij = d_tableau.base.findEntry(ridx, x_j);
            Assert!(!entry_ij.blank());
            entry_ij.getCoefficient().clone()
        };

        let betaX_i = d_variables.getAssignment(x_i, None).clone();
        let theta = &(x_i_value - &betaX_i) / &a_ij;
        let x_j_value = &d_variables.getAssignment(x_j, None).clone() + &theta;

        self.updateTracked(x_j, &x_j_value);

        // Pivots
        self.d_statistics.d_statPivots.inc();

        d_tableau.pivot(x_i, x_j, &self.d_trackCallback);

        self.d_basicVariableUpdates.call(x_j);
    }

    pub fn getVariables(&self) -> Rc<ArithVariables> {
        self.d_variables.get()
    }
    pub fn getTableau(&self) -> Rc<Tableau> {
        self.d_tableau.get()
    }

    /// Returns a pointer to the first Tableau entry on the row ridx that
    /// does not have an either a lower bound/upper bound for proving a bound
    /// on skip. The variable skip is always excluded. Returns NULL if there
    /// is no such element.
    ///
    /// If skip == ARITHVAR_SENTINEL, this is equivalent to considering the
    /// whole row.
    pub fn rowLacksBound(&self, ridx: RowIndex, rowUb: bool, skip: ArithVar) -> Option<Entry> {
        let d_tableau = self.getTableau();
        let d_variables = self.getVariables();
        let mut iter = d_tableau.ridRowIterator(ridx);
        while !iter.atEnd() {
            let entry = iter.star();

            let var = entry.getColVar();
            if var != skip {
                let sgn = entry.getCoefficient().sgn();
                let selectUb = rowUb == (sgn > 0);
                let hasBound = if selectUb {
                    d_variables.hasUpperBound(var)
                } else {
                    d_variables.hasLowerBound(var)
                };
                if !hasBound {
                    return Some(entry.clone());
                }
            }
            drop(entry);
            iter.inc();
        }
        None
    }

    pub fn startTrackingBoundCounts(&self) {
        Assert!(!self.d_areTracking.get());
        self.d_areTracking.set(true);
        Assert!(self.d_areTracking.get());
    }

    pub fn stopTrackingBoundCounts(&self) {
        Assert!(self.d_areTracking.get());
        self.d_areTracking.set(false);
        Assert!(!self.d_areTracking.get());
    }

    pub fn includeBoundUpdate(&self, v: ArithVar, prev: &BoundsInfo) {
        Assert!(!self.d_areTracking.get());

        let d_tableau = self.getTableau();
        let curr = self.getVariables().boundsInfo(v);

        Assert!(*prev != curr);
        let mut basicIter = d_tableau.colIterator(v);
        while !basicIter.atEnd() {
            let (a_ijSgn, ridx) = {
                let entry = basicIter.star();
                Assert!(entry.getColVar() == v);
                (entry.getCoefficient().sgn(), entry.getRowIndex())
            };

            let btracking = self.d_btracking.get();
            btracking
                .borrow_mut()
                .get(ridx)
                .addInChange(a_ijSgn, prev, &curr);
            basicIter.inc();
        }
    }

    /// The constraint on a basic variable b is implied by the constraints
    /// on its row.  This is a wrapper for propagateRow().
    pub fn propagateBasicFromRow(&self, nm: &NodeManager, c: &ConstraintP, produceProofs: bool) {
        Assert!(*c != NullConstraint);
        let cc = c.get();
        Assert!(cc.isUpperBound() || cc.isLowerBound());
        Assert!(!cc.assertedToTheTheory());
        Assert!(!cc.hasProof());

        let upperBound = cc.isUpperBound();
        let basic = cc.getVariable();
        let ridx = self.getTableau().basicToRowIndex(basic);

        let mut bounds = ConstraintCPVec::new();
        let mut coeffs = if produceProofs {
            Some(RationalVector::new())
        } else {
            None
        };
        self.propagateRow(&mut bounds, ridx, upperBound, c, coeffs.as_mut());
        cc.impliedByFarkas(nm, &bounds, coeffs.as_ref(), false);
        cc.tryToPropagate();
    }

    /// Let v be the variable for the constraint c.
    /// Exports either the explanation of an upperbound or a lower bound
    /// of v using the other variables in the row.
    ///
    /// If farkas != RationalVectorPSentinel, this function additionally
    /// stores the farkas coefficients of the constraints stored in into.
    /// Position 0 is the coefficient of v.
    /// Position i > 0, corresponds to the order of the other constraints.
    ///
    /// An explanation of the farkas coefficients.
    ///
    /// We are proving c using the other variables on the row.
    /// The proof is in terms of the other constraints and the negation of c,
    /// ~c.
    ///
    /// A row has the form:
    ///   sum a_i * x_i  = 0
    /// or
    ///   sx + sum r y + sum q z = 0
    /// where r > 0 and q < 0.
    ///
    /// If rowUp, we are proving c
    ///   g = sum r u_y + sum q l_z
    ///   and c is entailed by -sx <= g
    /// If !rowUp, we are proving c
    ///   g = sum r l_y + sum q u_z
    ///   and c is entailed by -sx >= g
    ///
    /// ```text
    ///             | s     | c         | ~c       | u_i     | l_i
    ///   if  rowUp | s > 0 | x >= -g/s | x < -g/s | a_i > 0 | a_i < 0
    ///   if  rowUp | s < 0 | x <= -g/s | x > -g/s | a_i > 0 | a_i < 0
    ///   if !rowUp | s > 0 | x <= -g/s | x > -g/s | a_i < 0 | a_i > 0
    ///   if !rowUp | s < 0 | x >= -g/s | x < -g/s | a_i < 0 | a_i > 0
    /// ```
    ///
    /// Thus we treat !rowUp as multiplying the row by -1 and rowUp as 1
    /// for the entire row.
    pub fn propagateRow(
        &self,
        into: &mut ConstraintCPVec,
        ridx: RowIndex,
        rowUp: bool,
        c: &ConstraintP,
        mut farkas: Option<&mut RationalVector>,
    ) {
        let cc = c.get();
        Assert!(!cc.assertedToTheTheory());
        Assert!(cc.canBePropagated());
        Assert!(!cc.hasProof());

        if let Some(farkas) = farkas.as_deref_mut() {
            Assert!(farkas.is_empty());
            farkas.push(Rational::from(0));
        }

        let v = cc.getVariable();

        let multiple = if rowUp { &self.d_one } else { &self.d_negOne };

        let d_tableau = self.getTableau();
        let d_variables = self.getVariables();
        let mut iter = d_tableau.ridRowIterator(ridx);
        while !iter.atEnd() {
            let (nonbasic, a_ij) = {
                let entry = iter.star();
                (entry.getColVar(), entry.getCoefficient().clone())
            };
            let sgn = a_ij.sgn();
            Assert!(sgn != 0);
            let selectUb = if rowUp { sgn > 0 } else { sgn < 0 };

            Assert!(
                nonbasic != v
                    || (rowUp && a_ij.sgn() > 0 && cc.isLowerBound())
                    || (rowUp && a_ij.sgn() < 0 && cc.isUpperBound())
                    || (!rowUp && a_ij.sgn() > 0 && cc.isUpperBound())
                    || (!rowUp && a_ij.sgn() < 0 && cc.isLowerBound())
            );

            if nonbasic == v {
                if let Some(farkas) = farkas.as_deref_mut() {
                    Assert!(farkas[0].isZero());
                    let multAij = multiple * &a_ij;
                    farkas[0] = multAij;
                }
            } else {
                let bound = if selectUb {
                    d_variables.getUpperBoundConstraint(nonbasic)
                } else {
                    d_variables.getLowerBoundConstraint(nonbasic)
                };

                if let Some(farkas) = farkas.as_deref_mut() {
                    let multAij = multiple * &a_ij;
                    farkas.push(multAij);
                }
                Assert!(bound != NullConstraint);
                into.push(bound);
            }
            iter.inc();
        }
    }

    /// Computes the value of a basic variable using the assignments
    /// of the values of the variables in the basic variable's row tableau.
    /// This can compute the value using either:
    /// - the the current assignment (useSafe=false) or
    /// - the safe assignment (useSafe = true).
    pub fn computeRowValue(&self, x: ArithVar, useSafe: bool) -> DeltaRational {
        let d_tableau = self.getTableau();
        let d_variables = self.getVariables();
        Assert!(d_tableau.isBasic(x));
        let mut sum = DeltaRational::from(Rational::from(0));

        let mut i = d_tableau.basicRowIterator(x);
        while !i.atEnd() {
            let entry = i.star();
            let nonbasic = entry.getColVar();
            if nonbasic != x {
                let coeff = entry.getCoefficient();

                let assignment = d_variables.getAssignment(nonbasic, Some(useSafe));
                sum = &sum + &(&*assignment * coeff);
            }
            drop(entry);
            i.inc();
        }
        sum
    }

    /// minVarOrder is a PreferenceFunction for selecting the smaller of the
    /// 2 ArithVars. This PreferenceFunction is used during the VarOrder
    /// stage of findModel.
    pub fn minVarOrder(&self, x: ArithVar, y: ArithVar) -> ArithVar {
        Assert!(x != ARITHVAR_SENTINEL);
        Assert!(y != ARITHVAR_SENTINEL);
        if x <= y { x } else { y }
    }

    /// minColLength is a PreferenceFunction for selecting the variable with
    /// the smaller row count in the tableau.
    ///
    /// This is a heuristic rule and should not be used during the VarOrder
    /// stage of findModel.
    pub fn minColLength(&self, x: ArithVar, y: ArithVar) -> ArithVar {
        let d_tableau = self.getTableau();
        Assert!(x != ARITHVAR_SENTINEL);
        Assert!(y != ARITHVAR_SENTINEL);
        Assert!(!d_tableau.isBasic(x));
        Assert!(!d_tableau.isBasic(y));
        let xLen = d_tableau.base.getColLength(x);
        let yLen = d_tableau.base.getColLength(y);
        if xLen > yLen {
            y
        } else if xLen == yLen {
            self.minVarOrder(x, y)
        } else {
            x
        }
    }

    /// minBoundAndRowCount is a PreferenceFunction for preferring a variable
    /// without an asserted bound over variables with an asserted bound.
    /// If both have bounds or both do not have bounds,
    /// the rule falls back to minRowCount(...).
    ///
    /// This is a heuristic rule and should not be used during the VarOrder
    /// stage of findModel.
    pub fn minBoundAndColLength(&self, x: ArithVar, y: ArithVar) -> ArithVar {
        let d_variables = self.getVariables();
        Assert!(x != ARITHVAR_SENTINEL);
        Assert!(y != ARITHVAR_SENTINEL);
        Assert!(!self.getTableau().isBasic(x));
        Assert!(!self.getTableau().isBasic(y));
        if d_variables.hasEitherBound(x) && !d_variables.hasEitherBound(y) {
            y
        } else if !d_variables.hasEitherBound(x) && d_variables.hasEitherBound(y) {
            x
        } else {
            self.minColLength(x, y)
        }
    }

    pub fn isAcceptableSlack<const above: bool>(&self, sgn: i32, nonbasic: ArithVar) -> bool {
        let d_variables = self.getVariables();
        (above && sgn < 0 && d_variables.strictlyBelowUpperBound(nonbasic))
            || (above && sgn > 0 && d_variables.strictlyAboveLowerBound(nonbasic))
            || (!above && sgn > 0 && d_variables.strictlyBelowUpperBound(nonbasic))
            || (!above && sgn < 0 && d_variables.strictlyAboveLowerBound(nonbasic))
    }

    /// Given the basic variable x_i,
    /// this function finds the smallest nonbasic variable x_j in the row of
    /// x_i in the tableau that can "take up the slack" to let x_i satisfy
    /// its bounds. This returns ARITHVAR_SENTINEL if none exists.
    ///
    /// More formally one of the following conditions must be satisfied:
    /// -  lowerBound && a_ij < 0 && assignment(x_j) < upperbound(x_j)
    /// -  lowerBound && a_ij > 0 && assignment(x_j) > lowerbound(x_j)
    /// - !lowerBound && a_ij > 0 && assignment(x_j) < upperbound(x_j)
    /// - !lowerBound && a_ij < 0 && assignment(x_j) > lowerbound(x_j)
    pub fn selectSlack<const above: bool>(
        &self,
        x_i: ArithVar,
        pref: VarPreferenceFunction,
    ) -> ArithVar {
        let mut slack = ARITHVAR_SENTINEL;

        let d_tableau = self.getTableau();
        let mut iter = d_tableau.basicRowIterator(x_i);
        while !iter.atEnd() {
            let (nonbasic, sgn) = {
                let entry = iter.star();
                (entry.getColVar(), entry.getCoefficient().sgn())
            };
            if nonbasic != x_i && self.isAcceptableSlack::<above>(sgn, nonbasic) {
                // If one of the above conditions is met, we have found an
                // acceptable nonbasic variable to pivot x_i with.  We can now
                // choose which one we prefer the most.
                slack = if slack == ARITHVAR_SENTINEL {
                    nonbasic
                } else {
                    pref(self, slack, nonbasic)
                };
            }
            iter.inc();
        }

        slack
    }

    pub fn selectSlackLowerBound(&self, x_i: ArithVar, pf: VarPreferenceFunction) -> ArithVar {
        self.selectSlack::<true>(x_i, pf)
    }
    pub fn selectSlackUpperBound(&self, x_i: ArithVar, pf: VarPreferenceFunction) -> ArithVar {
        self.selectSlack::<false>(x_i, pf)
    }

    pub fn rowIndexIsTracked(&self, ridx: RowIndex) -> bool {
        self.d_btracking.get().borrow().isKey(ridx)
    }
    pub fn basicIsTracked(&self, v: ArithVar) -> bool {
        self.rowIndexIsTracked(self.getTableau().basicToRowIndex(v))
    }

    pub fn trackRowIndex(&self, ridx: RowIndex) {
        Assert!(!self.rowIndexIsTracked(ridx));
        let bi = self.computeRowBoundInfo(ridx, true);
        self.d_btracking.get().borrow_mut().set(ridx, &bi);
    }

    /// Recomputes the bound info for a row using either the information
    /// in the bounds queue or the current information.
    /// O(row length of ridx)
    fn computeRowBoundInfo(&self, ridx: RowIndex, inQueue: bool) -> BoundsInfo {
        let mut bi = BoundsInfo::default();

        let d_tableau = self.getTableau();
        let d_variables = self.getVariables();
        let mut iter = d_tableau.ridRowIterator(ridx);
        while !iter.atEnd() {
            let (v, sgn) = {
                let entry = iter.star();
                (entry.getColVar(), entry.getCoefficient().sgn())
            };
            bi += d_variables.selectBoundsInfo(v, inQueue).multiplyBySgn(sgn);
            iter.inc();
        }
        bi
    }

    /// Track the effect of the change of coefficient for bound counting.
    pub fn trackingCoefficientChange(
        &self,
        ridx: RowIndex,
        nb: ArithVar,
        oldSgn: i32,
        currSgn: i32,
    ) {
        Assert!(oldSgn != currSgn);
        let nb_inf = self.getVariables().boundsInfo(nb);

        Assert!(self.rowIndexIsTracked(ridx));

        let btracking = self.d_btracking.get();
        btracking
            .borrow_mut()
            .get(ridx)
            .addInSgn(&nb_inf, oldSgn, currSgn);
    }

    /// Track the effect of multiplying a row by a sign for bound counting.
    pub fn trackingMultiplyRow(&self, ridx: RowIndex, sgn: i32) {
        Assert!(self.rowIndexIsTracked(ridx));
        Assert!(sgn != 0);
        if sgn < 0 {
            let btracking = self.d_btracking.get();
            let mut btracking = btracking.borrow_mut();
            let bi = btracking.get(ridx);
            *bi = bi.multiplyBySgn(sgn);
        }
    }

    /// Count for how many on a row have *an* upper/lower bounds.
    pub fn hasBoundCount(&self, ri: RowIndex) -> BoundCounts {
        Assert!(self.getVariables().boundsQueueEmpty());
        self.d_btracking.get().borrow()[ri].hasBounds()
    }

    /// Are there any non-basics on x_i's row that are not at
    /// their respective lower bounds (mod sgns).
    /// O(1) time due to the atBound() count.
    pub fn nonbasicsAtLowerBounds(&self, basic: ArithVar) -> bool {
        Assert!(self.basicIsTracked(basic));
        let d_tableau = self.getTableau();
        let ridx = d_tableau.basicToRowIndex(basic);

        let bcs = self.d_btracking.get().borrow()[ridx].atBounds();
        let length = d_tableau.basicRowLength(basic);

        // return true if excluding the basic is every element is at its
        // "lowerbound" The psuedo code is:
        //   bcs -= basic.count(basic, basic's sgn)
        //   return bcs.lowerBoundCount() + 1 == length
        // As basic's sign is always -1, we can pull out the pieces of the
        // count:
        //   bcs.lowerBoundCount() - basic.atUpperBoundInd() + 1 == length
        // basic.atUpperBoundInd() is either 0 or 1
        let lbc = bcs.lowerBoundCount();
        (lbc == length)
            || (lbc + 1 == length && self.getVariables().cmpAssignmentUpperBound(basic) != 0)
    }

    /// Are there any non-basics on x_i's row that are not at
    /// their respective upper bounds (mod sgns).
    /// O(1) time due to the atBound() count.
    pub fn nonbasicsAtUpperBounds(&self, basic: ArithVar) -> bool {
        Assert!(self.basicIsTracked(basic));
        let d_tableau = self.getTableau();
        let ridx = d_tableau.basicToRowIndex(basic);
        let bcs = self.d_btracking.get().borrow()[ridx].atBounds();
        let length = d_tableau.basicRowLength(basic);
        let ubc = bcs.upperBoundCount();
        // See the comment for nonbasicsAtLowerBounds()

        (ubc == length)
            || (ubc + 1 == length && self.getVariables().cmpAssignmentLowerBound(basic) != 0)
    }

    /// Selects the constraint for the variable v on the row for basic
    /// with the weakest possible constraint that is consistent with the
    /// surplus surplus.
    fn weakestExplanation(
        &self,
        aboveUpper: bool,
        surplus: &mut DeltaRational,
        v: ArithVar,
        coeff: &Rational,
        anyWeakening: &mut bool,
        _basic: ArithVar,
    ) -> ConstraintP {
        let sgn = coeff.sgn();
        let ub = if aboveUpper { sgn < 0 } else { sgn > 0 };

        let d_variables = self.getVariables();
        let mut c = if ub {
            d_variables.getUpperBoundConstraint(v)
        } else {
            d_variables.getLowerBoundConstraint(v)
        };

        loop {
            let bound = c.get().getValue().clone();

            let mut weakened = false;

            let weaker = if ub {
                c.get().getStrictlyWeakerUpperBound(true, true)
            } else {
                c.get().getStrictlyWeakerLowerBound(true, true)
            };

            if weaker != NullConstraint {
                let weakerBound = weaker.get().getValue().clone();

                let mut diff = if aboveUpper {
                    &bound - &weakerBound
                } else {
                    &weakerBound - &bound
                };
                // if var == basic,
                //   if aboveUpper, weakerBound > bound, multiply by -1
                //   if !aboveUpper, weakerBound < bound, multiply by -1
                diff = &diff * coeff;
                if *surplus > diff {
                    self.d_statistics.d_weakenings.inc();
                    weakened = true;
                    *anyWeakening = true;
                    *surplus = &*surplus - &diff;

                    Assert!(diff.sgn() > 0);
                    c = weaker;
                }
            }
            if !weakened {
                break;
            }
        }

        c
    }

    /// Constructs a minimally weak conflict for the basic variable basicVar.
    ///
    /// Returns a constraint that is now in conflict.
    ///
    /// An explanation of the farkas coefficients.
    ///
    /// We are proving a conflict on the basic variable x_b.
    /// If aboveUpper, then the conflict is with the constraint c : x_b <= u_b.
    /// If !aboveUpper, then the conflict is with the constraint c : x_b >= l_b.
    ///
    /// A row has the form:
    ///   -x_b sum a_i * x_i  = 0
    /// or
    ///   -x_b + sum r y + sum q z = 0,
    ///    x_b = sum r y + sum q z
    /// where r > 0 and q < 0.
    ///
    ///
    /// If !aboveUp, we are proving ~c: x_b < l_b
    ///   g = sum r u_y + sum q l_z
    ///   x_b <= g < l_b
    ///   and ~c is entailed by x_b <= g
    ///
    /// If aboveUp, we are proving ~c : x_b > u_b
    ///   g = sum r l_y + sum q u_z
    ///   x_b >= g > u_b
    ///   and ~c is entailed by x_b >= g
    ///
    /// ```text
    ///               | s     | c         | ~c       | u_i     | l_i
    ///   if !aboveUp | s > 0 | x >= -g/s | x < -g/s | a_i > 0 | a_i < 0
    ///   if !aboveUp | s < 0 | x <= -g/s | x > -g/s | a_i > 0 | a_i < 0
    ///   if  aboveUp | s > 0 | x <= -g/s | x > -g/s | a_i < 0 | a_i > 0
    ///   if  aboveUp | s < 0 | x >= -g/s | x < -g/s | a_i < 0 | a_i > 0
    /// ```
    ///
    /// Thus we treat aboveUp as multiplying the row by -1 and !aboveUp as 1
    /// for the entire row.
    pub fn minimallyWeakConflict(
        &self,
        nm: &NodeManager,
        aboveUpper: bool,
        basicVar: ArithVar,
        fcs: &mut FarkasConflictBuilder,
    ) -> ConstraintCP {
        Assert!(!fcs.underConstruction());
        let _codeTimer = CodeTimer::new(&self.d_statistics.d_weakenTime, None);

        let d_variables = self.getVariables();
        let adjustSgn = if aboveUpper {
            &self.d_negOne
        } else {
            &self.d_one
        };
        let assignment = d_variables.getAssignment(basicVar, None).clone();
        let mut surplus = if aboveUpper {
            Assert!(d_variables.hasUpperBound(basicVar));
            Assert!(assignment > d_variables.getUpperBound(basicVar));
            &assignment - &d_variables.getUpperBound(basicVar)
        } else {
            Assert!(d_variables.hasLowerBound(basicVar));
            Assert!(assignment < d_variables.getLowerBound(basicVar));
            &d_variables.getLowerBound(basicVar) - &assignment
        };

        let mut anyWeakenings = false;
        let d_tableau = self.getTableau();
        let mut i = d_tableau.basicRowIterator(basicVar);
        while !i.atEnd() {
            let (v, coeff) = {
                let entry = i.star();
                (entry.getColVar(), entry.getCoefficient().clone())
            };
            let mut weakening = false;
            let c = self.weakestExplanation(
                aboveUpper,
                &mut surplus,
                v,
                &coeff,
                &mut weakening,
                basicVar,
            );
            anyWeakenings = anyWeakenings || weakening;

            fcs.addConstraint(&c, &coeff, Some(adjustSgn));
            if basicVar == v {
                Assert!(!c.get().negationHasProof());
                fcs.makeLastConsequent();
            }
            i.inc();
        }
        Assert!(fcs.consequentIsSet());

        let conflicted = fcs.commitConflict(nm);

        self.d_statistics.d_weakeningAttempts.inc();
        if anyWeakenings {
            self.d_statistics.d_weakeningSuccesses.inc();
        }
        conflicted
    }

    /// Given a basic variable that is know to have a conflict on it,
    /// construct and return a conflict.
    /// Follows section 4.2 in the CAV06 paper.
    pub fn generateConflictAboveUpperBound(
        &self,
        nm: &NodeManager,
        conflictVar: ArithVar,
        rc: &mut FarkasConflictBuilder,
    ) -> ConstraintCP {
        self.minimallyWeakConflict(nm, true, conflictVar, rc)
    }

    pub fn generateConflictBelowLowerBound(
        &self,
        nm: &NodeManager,
        conflictVar: ArithVar,
        rc: &mut FarkasConflictBuilder,
    ) -> ConstraintCP {
        self.minimallyWeakConflict(nm, false, conflictVar, rc)
    }

    /// Computes the sum of the upper/lower bound of row.
    /// The variable skip is not included in the sum.
    pub fn computeRowBound(&self, ridx: RowIndex, rowUb: bool, skip: ArithVar) -> DeltaRational {
        let mut sum = DeltaRational::new(&Rational::from(0), &Rational::from(0));
        let d_tableau = self.getTableau();
        let d_variables = self.getVariables();
        let mut i = d_tableau.ridRowIterator(ridx);
        while !i.atEnd() {
            let (v, coeff) = {
                let entry = i.star();
                (entry.getColVar(), entry.getCoefficient().clone())
            };
            if v != skip {
                let vUb = rowUb == (coeff.sgn() > 0);

                let bound = if vUb {
                    d_variables.getUpperBound(v)
                } else {
                    d_variables.getLowerBound(v)
                };

                let diff = &bound * &coeff;
                sum = &sum + &diff;
            }
            i.inc();
        }
        sum
    }
}

/// `LinearEqualityModule::TrackingCallback`
struct TrackingCallback {
    d_linEq: Weak<LinearEqualityModule>,
}

impl TrackingCallback {
    fn new(le: &Weak<LinearEqualityModule>) -> TrackingCallback {
        TrackingCallback {
            d_linEq: le.clone(),
        }
    }
}

impl CoefficientChangeCallback for TrackingCallback {
    fn update(&self, ridx: RowIndex, nb: ArithVar, oldSgn: i32, currSgn: i32) {
        self.d_linEq
            .get()
            .trackingCoefficientChange(ridx, nb, oldSgn, currSgn);
    }
    fn multiplyRow(&self, ridx: RowIndex, sgn: i32) {
        self.d_linEq.get().trackingMultiplyRow(ridx, sgn);
    }
    fn canUseRow(&self, ridx: RowIndex) -> bool {
        let d_linEq = self.d_linEq.get();
        let basic = d_linEq.getTableau().rowIndexToBasic(ridx);
        d_linEq.basicIsTracked(basic)
    }
}

/// `LinearEqualityModule::Statistics`
struct Statistics {
    d_statPivots: IntStat,
    d_statUpdates: IntStat,
    d_pivotTime: TimerStat,
    d_adjTime: TimerStat,
    d_weakeningAttempts: IntStat,
    d_weakeningSuccesses: IntStat,
    d_weakenings: IntStat,
    d_weakenTime: TimerStat,
}

impl Statistics {
    fn new(sr: &StatisticsRegistry) -> Statistics {
        Statistics {
            d_statPivots: sr.registerInt("theory::arith::pivots", None),
            d_statUpdates: sr.registerInt("theory::arith::updates", None),
            d_pivotTime: sr.registerTimer("theory::arith::pivotTime", None),
            d_adjTime: sr.registerTimer("theory::arith::adjTime", None),
            d_weakeningAttempts: sr.registerInt("theory::arith::weakening::attempts", None),
            d_weakeningSuccesses: sr.registerInt("theory::arith::weakening::success", None),
            d_weakenings: sr.registerInt("theory::arith::weakening::total", None),
            d_weakenTime: sr.registerTimer("theory::arith::weakening::time", None),
        }
    }
}

pub struct UpdateTrackingCallback {
    d_mod: Weak<LinearEqualityModule>,
}

impl UpdateTrackingCallback {
    pub fn new(m: &Weak<LinearEqualityModule>) -> UpdateTrackingCallback {
        UpdateTrackingCallback { d_mod: m.clone() }
    }
}

impl BoundUpdateCallback for UpdateTrackingCallback {
    fn call(&self, v: ArithVar, bi: &BoundsInfo) {
        self.d_mod.get().includeBoundUpdate(v, bi);
    }
}
