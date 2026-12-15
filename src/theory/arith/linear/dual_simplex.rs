//! Port of src/theory/arith/linear/dual_simplex.{h,cpp}.
//!
//! This is an implementation of the Simplex Module for the Simplex for
//! DPLL(T) decision procedure.
//!
//! This implements the Simplex module for the Simpelx for DPLL(T) decision
//! procedure.
//! See the Simplex for DPLL(T) technical report for more
//! background.(citation?) This shares with the theory a Tableau, and a
//! PartialModel that:
//!  - satisfies the equalities in the Tableau, and
//!  - the assignment for the non-basic variables satisfies their bounds.
//! This is required to either produce a conflict or satisifying
//! PartialModel. Further, we require being told when a basic variable
//! updates its value.
//!
//! During the Simplex search we maintain a queue of variables.
//! The queue is required to contain all of the basic variables that voilate
//! their bounds.
//! As elimination from the queue is more efficient to be done lazily,
//! we do not maintain that the queue of variables needs to be only basic
//! variables or only variables that satisfy their bounds.
//!
//! The simplex procedure roughly follows Alberto's thesis. (citation?)
//! There is one round of selecting using a heuristic pivoting rule.
//! (See PreferenceFunction Documentation for the available options.)
//! The non-basic variable is the one that appears in the fewest pivots.
//! (Bruno says that Leonardo invented this first.)
//! After this, Bland's pivot rule is invoked.
//!
//! During this process, we periodically inspect the queue of variables to
//! 1) remove now extraneous extries,
//! 2) detect conflicts that are "waiting" on the queue but may not be
//!    detected by the current queue heuristics, and
//! 3) detect multiple conflicts.
//!
//! Conflicts are greedily slackened to use the weakest bounds that still
//! produce the conflict.
//!
//! Extra things tracked atm: (Subject to change at Tim's whims)
//! - A superset of all of the newly pivoted variables.
//! - A queue of additional conflicts that were discovered by Simplex.
//!   These are theory valid and are currently turned into lemmas
//!
//! The constructor's TempVarMalloc, which only the FC and SOI simplex
//! procedures use, is left out with them (simplex.rs).

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use crate::Assert;
use crate::Unreachable;
use crate::base::pointer::Pointer;
use crate::options::arith_options::ErrorSelectionRule;
use crate::smt::env::Env;
use crate::theory::arith::linear::arithvar::ARITHVAR_SENTINEL;
use crate::theory::arith::linear::callbacks::RaiseConflict;
use crate::theory::arith::linear::error_set::ErrorSet;
use crate::theory::arith::linear::linear_equality::{LinearEqualityModule, VarPreferenceFunction};
use crate::theory::arith::linear::simplex::{
    SimplexDecisionProcedure, SimplexDecisionProcedure_data,
};
use crate::util::dense_map::DenseMultiset;
use crate::util::result::Status;
use crate::util::statistics_registry::StatisticsRegistry;
use crate::util::statistics_stats::{CodeTimer, IntStat, ReferenceStat, TimerStat};

pub struct DualSimplexDecisionProcedure {
    pub base: SimplexDecisionProcedure_data,

    /// Maps a variable to how many times they have been used as a pivot in
    /// the simplex search.
    d_pivotsInRound: RefCell<DenseMultiset>,

    d_statistics: Statistics,
}

impl DualSimplexDecisionProcedure {
    pub fn new(
        env: &Rc<Env>,
        linEq: &Rc<LinearEqualityModule>,
        errors: &Rc<ErrorSet>,
        conflictChannel: RaiseConflict,
    ) -> DualSimplexDecisionProcedure {
        let base = SimplexDecisionProcedure_data::new(env, linEq, errors, conflictChannel);
        let d_statistics = Statistics::new(&base.base.statisticsRegistry(), &base.d_pivots);
        DualSimplexDecisionProcedure {
            base,
            d_pivotsInRound: RefCell::new(DenseMultiset::default()),
            d_statistics,
        }
    }

    fn dualFindModel(&self, mut exactResult: bool) -> Status {
        let d = &self.base;
        let d_errorSet = d.d_errorSet.get();
        Assert!(d.d_conflictVariables.borrow().empty());

        d.d_pivots.set(0);

        if d_errorSet.errorEmpty() && !d_errorSet.moreSignals() {
            return Status::SAT;
        }

        // We need to reduce this because of
        d_errorSet.reduceToSignals();
        d_errorSet.setSelectionRule(ErrorSelectionRule::VAR_ORDER);

        if self.processSignals() {
            d.d_conflictVariables.borrow_mut().purge();

            return Status::UNSAT;
        } else if d_errorSet.errorEmpty() {
            Assert!(!d_errorSet.moreSignals());
            return Status::SAT;
        }

        let mut result = Status::UNKNOWN;

        exactResult |= d.d_varOrderPivotLimit.get() < 0;

        let (checkPeriod, arithHeuristicPivots) = {
            let opts = d.base.options();
            let opts = opts.borrow();
            (
                opts.arith().arithSimplexCheckPeriod as u32,
                opts.arith().arithHeuristicPivots,
            )
        };
        let numDifferencePivots: u32 = if arithHeuristicPivots < 0 {
            d.d_numVariables.get() as u32 + 1
        } else {
            arithHeuristicPivots as u32
        };
        // The signed to unsigned conversion is safe.
        if numDifferencePivots > 0 {
            d_errorSet.setSelectionRule(d.d_heuristicRule);
            if self.searchForFeasibleSolution(numDifferencePivots) {
                result = Status::UNSAT;
            }
        }

        Assert!(!d_errorSet.moreSignals());
        if !d_errorSet.errorEmpty() && result != Status::UNSAT {
            if exactResult {
                d_errorSet.setSelectionRule(ErrorSelectionRule::VAR_ORDER);
                while !d_errorSet.errorEmpty() && result != Status::UNSAT {
                    Assert!(checkPeriod > 0);
                    if self.searchForFeasibleSolution(checkPeriod) {
                        result = Status::UNSAT;
                    }
                }
            } else if d.d_varOrderPivotLimit.get() > 0 {
                d_errorSet.setSelectionRule(ErrorSelectionRule::VAR_ORDER);
                if self.searchForFeasibleSolution(d.d_varOrderPivotLimit.get() as u32) {
                    result = Status::UNSAT;
                }
            }
        }

        Assert!(!d_errorSet.moreSignals());
        if result == Status::UNKNOWN && d_errorSet.errorEmpty() {
            result = Status::SAT;
        }

        self.d_pivotsInRound.borrow_mut().purge();
        // ensure that the conflict variable is still in the queue.
        d.d_conflictVariables.borrow_mut().purge();

        result
    }

    /// This is the main simplex for DPLL(T) loop.
    /// It runs for at most maxIterations.
    ///
    /// Returns true iff it has found a conflict.
    /// d_conflictVariable will be set and the conflict for this row is
    /// reported.
    ///
    /// corresponds to Check() in dM06
    fn searchForFeasibleSolution(&self, mut remainingIterations: u32) -> bool {
        let _codeTimer = CodeTimer::new(&self.d_statistics.d_searchTime, None);

        let d = &self.base;
        let d_errorSet = d.d_errorSet.get();
        let d_linEq = d.d_linEq.get();
        let d_variables = d.d_variables.get();
        Assert!(remainingIterations > 0);

        let arithPivotThreshold = d.base.options().borrow().arith().arithPivotThreshold;

        while remainingIterations > 0 && !d_errorSet.focusEmpty() {
            Assert!(d.d_conflictVariables.borrow().empty());
            let x_i = d_errorSet.topFocusVariable();

            if x_i == ARITHVAR_SENTINEL {
                return false; // sat
            }

            remainingIterations -= 1;

            let useVarOrderPivot =
                self.d_pivotsInRound.borrow().count(x_i) as u64 >= arithPivotThreshold;
            if !useVarOrderPivot {
                self.d_pivotsInRound.borrow_mut().add(x_i, None);
            }

            let pf: VarPreferenceFunction = if useVarOrderPivot {
                LinearEqualityModule::minVarOrder
            } else {
                LinearEqualityModule::minBoundAndColLength
            };

            // DeltaRational beta_i = d_variables.getAssignment(x_i);
            let mut x_j = ARITHVAR_SENTINEL;

            if d_variables.cmpAssignmentLowerBound(x_i) < 0 {
                x_j = d_linEq.selectSlackUpperBound(x_i, pf);
                if x_j == ARITHVAR_SENTINEL {
                    Unreachable!();
                } else {
                    let l_i = d_variables.getLowerBound(x_i);
                    d_linEq.pivotAndUpdate(x_i, x_j, &l_i);
                }
            } else if d_variables.cmpAssignmentUpperBound(x_i) > 0 {
                x_j = d_linEq.selectSlackLowerBound(x_i, pf);
                if x_j == ARITHVAR_SENTINEL {
                    Unreachable!();
                } else {
                    let u_i = d_variables.getUpperBound(x_i);
                    d_linEq.pivotAndUpdate(x_i, x_j, &u_i);
                }
            }
            Assert!(x_j != ARITHVAR_SENTINEL);

            let conflict = self.processSignals();
            d.d_pivots.set(d.d_pivots.get() + 1);

            if conflict {
                return true;
            }
        }
        Assert!(!d_errorSet.focusEmpty() || d_errorSet.errorEmpty());
        Assert!(remainingIterations == 0 || d_errorSet.focusEmpty());
        Assert!(d_errorSet.noSignals());

        false
    }

    fn processSignals(&self) -> bool {
        let timer = &self.d_statistics.d_processSignalsTime;
        let conflictStat = &self.d_statistics.d_recentViolationCatches;
        self.standardProcessSignals(timer, conflictStat)
    }
}

impl SimplexDecisionProcedure for DualSimplexDecisionProcedure {
    fn SimplexDecisionProcedure_data(&self) -> &SimplexDecisionProcedure_data {
        &self.base
    }

    fn findModel(&self, exactResult: bool) -> Status {
        self.dualFindModel(exactResult)
    }
}

/// These fields are designed to be accessible to TheoryArith methods.
struct Statistics {
    /// eikon: cvc5 increments this and `d_simplexConflicts` only in code it
    /// has commented out (docs/cvc5-changes.md, "Code that nothing
    /// reaches").
    #[allow(dead_code)]
    d_statUpdateConflicts: IntStat,
    d_processSignalsTime: TimerStat,
    #[allow(dead_code)]
    d_simplexConflicts: IntStat,
    d_recentViolationCatches: IntStat,
    d_searchTime: TimerStat,
    _d_finalCheckPivotCounter: ReferenceStat<u32>,
}

impl Statistics {
    fn new(sr: &StatisticsRegistry, pivots: &Rc<Cell<u32>>) -> Statistics {
        Statistics {
            d_statUpdateConflicts: sr.registerInt("theory::arith::dual::UpdateConflicts", None),
            d_processSignalsTime: sr
                .registerTimer("theory::arith::dual::findConflictOnTheQueueTime", None),
            d_simplexConflicts: sr.registerInt("theory::arith::dual::simplexConflicts", None),
            d_recentViolationCatches: sr
                .registerInt("theory::arith::dual::recentViolationCatches", None),
            d_searchTime: sr.registerTimer("theory::arith::dual::searchTime", None),
            _d_finalCheckPivotCounter: sr.registerReference(
                "theory::arith::dual::lastPivots",
                Some(pivots),
                None,
            ),
        }
    }
}
