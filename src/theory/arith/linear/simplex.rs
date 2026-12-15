//! Port of src/theory/arith/linear/simplex.{h,cpp}.
//!
//! This implements the Simplex module for the Simpelx for DPLL(T) decision
//! procedure.
//! See the Simplex for DPLL(T) technical report for more
//! background.(citation?) This shares with the theory a Tableau, and a
//! PartialModel that:
//!  - satisfies the equalities in the Tableau, and
//!  - the assignment for the non-basic variables satisfies their bounds.
//!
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
//! SimplexDecisionProcedure declares a virtual method, so it is a trait,
//! whose data is `SimplexDecisionProcedure_data` (docs/porting.md,
//! "Inheritance and virtual methods"). The data points to the modules it
//! shares with its TheoryArithPrivate with a `Weak` and keeps its state in
//! cells (docs/porting.md, "Mutual references"); `d_pivots` is shared with
//! the statistic that refers to it. The conflict builder, which cvc5 holds
//! by a pointer it deletes, is owned, and lent to the LinearEqualityModule
//! for the call that fills it.
//!
//! Left out, as only the FC and SOI simplex procedures use them, which safe
//! mode never runs (docs/porting.md, "Safe mode decides the scope"): the
//! infeasibility functions (`constructInfeasiblityFunction`,
//! `tearDownInfeasiblityFunction`, `adjustInfeasFunc`, `addToInfeasFunc`,
//! `removeFromInfeasFunc`, `shrinkInfeasFunc`, with `AVIntPairVec`), the
//! sign tables (`sgn_table` and its hash, `determinizeSgn`, `addSgn`,
//! `addRowSgns`, `find_basic_in_sgns`, `find_sgns`), `requestVariable` and
//! `releaseVariable` with the TempVarMalloc they use, and `d_errorSize`,
//! `d_zero`, `d_posOne` and `d_negOne`, which only they read. Left out as
//! nothing calls it (docs/cvc5-changes.md, "Code that nothing reaches"):
//! `maybeGenerateConflictForBasic`.

use std::cell::{Cell, RefCell};
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::options::arith_options::ErrorSelectionRule;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::arith::linear::arithvar::ArithVar;
use crate::theory::arith::linear::callbacks::{FarkasConflictBuilder, RaiseConflict};
use crate::theory::arith::linear::constraint_forward::{ConstraintCP, NullConstraint};
use crate::theory::arith::linear::error_set::ErrorSet;
use crate::theory::arith::linear::linear_equality::LinearEqualityModule;
use crate::theory::arith::linear::partial_model::ArithVariables;
use crate::theory::arith::linear::tableau::Tableau;
use crate::theory::inference_id::InferenceId;
use crate::util::dense_map::DenseSet;
use crate::util::result::Status;
use crate::util::statistics_stats::{CodeTimer, IntStat, TimerStat};
use crate::{Assert, Unreachable};

/// The data members of SimplexDecisionProcedure.
pub struct SimplexDecisionProcedure_data {
    pub base: EnvObj,

    /// Pivot count of the current round of pivoting.
    pub d_pivots: Rc<Cell<u32>>,

    /// The set of variables that are in conflict in this round.
    pub d_conflictVariables: RefCell<DenseSet>,

    /// The rule to use for heuristic selection mode.
    pub d_heuristicRule: ErrorSelectionRule,

    /// Linear equality module.
    pub d_linEq: Weak<LinearEqualityModule>,

    /// Manages information about the assignment and upper and lower bounds
    /// on variables.
    /// Partial model matches that in LinearEqualityModule.
    pub d_variables: Weak<ArithVariables>,

    /// Stores the linear equalities used by Simplex.
    /// Tableau from the LinearEquality module.
    pub d_tableau: Weak<Tableau>,

    /// Contains a superset of the basic variables in violation of their
    /// bounds.
    pub d_errorSet: Weak<ErrorSet>,

    /// Number of variables in the system. This is used for tuning
    /// heuristics.
    pub d_numVariables: Cell<ArithVar>,

    /// This is the call back channel for Simplex to report conflicts.
    pub d_conflictChannel: RaiseConflict,

    /// This is the call back channel for Simplex to report conflicts.
    pub d_conflictBuilder: RefCell<FarkasConflictBuilder>,

    /// Locally cached value of arithStandardCheckVarOrderPivots option. It
    /// is cached here to allow for single runs with a different (lower)
    /// limit.
    pub d_varOrderPivotLimit: Cell<i64>,
}

impl SimplexDecisionProcedure_data {
    pub fn new(
        env: &Rc<Env>,
        linEq: &Rc<LinearEqualityModule>,
        errors: &Rc<ErrorSet>,
        conflictChannel: RaiseConflict,
    ) -> SimplexDecisionProcedure_data {
        let base = EnvObj::new(env);
        let (d_heuristicRule, d_varOrderPivotLimit) = {
            let opts = base.options();
            let opts = opts.borrow();
            (
                opts.arith().arithErrorSelectionRule,
                opts.arith().arithStandardCheckVarOrderPivots,
            )
        };
        let d = SimplexDecisionProcedure_data {
            d_pivots: Rc::new(Cell::new(0)),
            d_conflictVariables: RefCell::new(DenseSet::default()),
            d_heuristicRule,
            d_linEq: Rc::downgrade(linEq),
            d_variables: Rc::downgrade(&linEq.getVariables()),
            d_tableau: Rc::downgrade(&linEq.getTableau()),
            d_errorSet: Rc::downgrade(errors),
            d_numVariables: Cell::new(0),
            d_conflictChannel: conflictChannel,
            d_conflictBuilder: RefCell::new(FarkasConflictBuilder::new(
                env.isTheoryProofProducing(),
            )),
            d_varOrderPivotLimit: Cell::new(d_varOrderPivotLimit),
            base,
        };
        errors.setSelectionRule(d.d_heuristicRule);
        d
    }
}

pub trait SimplexDecisionProcedure {
    /// The accessor of the data members.
    fn SimplexDecisionProcedure_data(&self) -> &SimplexDecisionProcedure_data;

    /// Tries to update the assignments of variables such that all of the
    /// assignments are consistent with their bounds.
    /// This is done by a simplex search through the possible bases of the
    /// tableau.
    ///
    /// If all of the variables can be made consistent with their bounds
    /// SAT is returned. Otherwise UNSAT is returned, and at least 1 conflict
    /// was reported on the conflictCallback passed to the Module.
    ///
    /// Tableau pivoting is performed so variables may switch from being
    /// basic to nonbasic and vice versa.
    ///
    /// Corresponds to the "check()" procedure in [Cav06].
    fn findModel(&self, exactResult: bool) -> Status;

    fn increaseMax(&self) {
        let d = self.SimplexDecisionProcedure_data();
        d.d_numVariables.set(d.d_numVariables.get() + 1);
    }

    fn getPivots(&self) -> u32 {
        self.SimplexDecisionProcedure_data().d_pivots.get()
    }

    /// Set the variable ordering pivot limit
    fn setVarOrderPivotLimit(&self, value: i64) {
        self.SimplexDecisionProcedure_data()
            .d_varOrderPivotLimit
            .set(value);
    }

    /// Reports a conflict to on the output channel.
    fn reportConflict(&self, basic: ArithVar) {
        let d = self.SimplexDecisionProcedure_data();
        Assert!(!d.d_conflictVariables.borrow().isMember(basic));
        Assert!(self.checkBasicForConflict(basic));

        let conflicted = self.generateConflictForBasic(basic);
        Assert!(conflicted != NullConstraint);
        d.d_conflictChannel
            .raiseConflict(&conflicted, InferenceId::ARITH_CONF_SIMPLEX);

        d.d_conflictVariables.borrow_mut().add(basic);
    }

    /// Returns true if a tracked basic variable has a conflict on it.
    fn checkBasicForConflict(&self, basic: ArithVar) -> bool {
        let d = self.SimplexDecisionProcedure_data();
        let d_linEq = d.d_linEq.get();
        let d_variables = d.d_variables.get();
        Assert!(d.d_tableau.get().isBasic(basic));
        Assert!(d_linEq.basicIsTracked(basic));

        if d_variables.cmpAssignmentLowerBound(basic) < 0 {
            if d_linEq.nonbasicsAtUpperBounds(basic) {
                return true;
            }
        } else if d_variables.cmpAssignmentUpperBound(basic) > 0
            && d_linEq.nonbasicsAtLowerBounds(basic)
        {
            return true;
        }
        false
    }

    /// If a basic variable has a conflict on its row,
    /// this produces a minimized row on the conflict channel.
    fn generateConflictForBasic(&self, basic: ArithVar) -> ConstraintCP {
        let d = self.SimplexDecisionProcedure_data();
        let d_linEq = d.d_linEq.get();
        let d_variables = d.d_variables.get();
        Assert!(d.d_tableau.get().isBasic(basic));
        Assert!(self.checkBasicForConflict(basic));

        let nm = d.base.nodeManager();
        if d_variables.cmpAssignmentLowerBound(basic) < 0 {
            Assert!(d_linEq.nonbasicsAtUpperBounds(basic));
            d_linEq.generateConflictBelowLowerBound(
                &nm,
                basic,
                &mut d.d_conflictBuilder.borrow_mut(),
            )
        } else if d_variables.cmpAssignmentUpperBound(basic) > 0 {
            Assert!(d_linEq.nonbasicsAtLowerBounds(basic));
            d_linEq.generateConflictAboveUpperBound(
                &nm,
                basic,
                &mut d.d_conflictBuilder.borrow_mut(),
            )
        } else {
            Unreachable!()
        }
    }

    /// Post condition: !d_queue.moreSignals()
    fn standardProcessSignals(&self, timer: &TimerStat, conflicts: &IntStat) -> bool {
        let _codeTimer = CodeTimer::new(timer, None);
        let d = self.SimplexDecisionProcedure_data();
        let d_errorSet = d.d_errorSet.get();
        let d_tableau = d.d_tableau.get();
        let d_variables = d.d_variables.get();
        Assert!(d.d_conflictVariables.borrow().empty());

        while d_errorSet.moreSignals() {
            let curr = d_errorSet.topSignal();
            if d_tableau.isBasic(curr) && !d_variables.assignmentIsConsistent(curr) {
                Assert!(d.d_linEq.get().basicIsTracked(curr));

                if !d.d_conflictVariables.borrow().isMember(curr)
                    && self.checkBasicForConflict(curr)
                {
                    self.reportConflict(curr);
                    conflicts.inc();
                }
            }
            // Pop signal afterwards in case d_linEq.trackVariable(curr);
            // is needed for for the ErrorSet
            d_errorSet.popSignal();
        }

        Assert!(d_errorSet.noSignals());
        !d.d_conflictVariables.borrow().empty()
    }
}
