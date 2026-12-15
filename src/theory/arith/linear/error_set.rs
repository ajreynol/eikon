//! Port of src/theory/arith/linear/error_set.{h,cpp}.
//!
//! The priority queue has 3 different modes of operation:
//! - Collection
//!   This passively collects arithmetic variables that may be inconsistent.
//!   This does not maintain any heap structure.
//!   dequeueInconsistentBasicVariable() does not work in this mode!
//!   Entering this mode requires the queue to be empty.
//!
//! - Difference Queue
//!   This mode uses the difference between a variables and its bound
//!   to determine which to dequeue first.
//!
//! - Variable Order Queue
//!   This mode uses the variable order to determine which ArithVar is
//!   dequeued first.
//!
//! The transitions between the modes of operation are:
//!  Collection => Difference Queue
//!  Difference Queue => Variable Order Queue
//!  Difference Queue => Collection (queue must be empty!)
//!  Variable Order Queue => Collection (queue must be empty!)
//!
//! The queue begins in Collection mode.
//!
//! The ErrorSet is shared (`Rc`), as the comparator of its focus set points
//! back to it, and the simplex procedures to it; its state is in cells
//! (docs/porting.md, "Mutual references"). The private methods that cvc5
//! gives an `ErrorInformation&` into `d_errInfo` (`recomputeAmount`,
//! `update`) take its variable, as the comparator reads `d_errInfo` while
//! the focus set changes. `errorBegin()` returns the variables in error,
//! copied, in the order of the map's keys, as its users change the set as
//! they go; `focusBegin()` is not ported, as only `pushFocusInto` uses it.
//!
//! In safe mode the selection rule is the minimum amount, the default of the
//! expert `--error-selection-rule`, or the variable order, which the dual
//! simplex sets. The rule of the sum metric, which only the FC and SOI
//! simplex procedures set, and the maximum amount, which only the option
//! sets, are left out with what serves them: `sumMetric`, `getMetric`, the
//! metric of an ErrorInformation, and the TableauSizes and
//! BoundCountingLookup that the constructor takes for it. So are the
//! members that only those procedures use (`blur`, `dropFromFocus`,
//! `dropFromFocusAll`, `addBackIntoFocus`, `focusDownToJust`, `clearFocus`,
//! `pushErrorInto`, `inFocus`, `focusSize`, `getViolated`, `d_outOfFocus`)
//! (docs/porting.md, "Safe mode decides the scope"). Left out as nothing
//! reaches them (docs/cvc5-changes.md, "Code that nothing reaches"): the
//! relaxed state of an ErrorInformation, which nothing sets, with the
//! branch of `transitionVariableOutOfError` that undoes it, and
//! `signalIfInconsistent` and `signalUnderCnd`, which nothing calls; and
//! the constructor of ComparatorPivotRule without arguments, which is
//! declared and never defined. The printing is omitted with tracing.

use std::cell::{Cell, Ref, RefCell};
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::options::arith_options::ErrorSelectionRule;
use crate::theory::arith::delta_rational::DeltaRational;
use crate::theory::arith::linear::arithvar::{ARITHVAR_SENTINEL, ArithVar, ArithVarVec};
use crate::theory::arith::linear::constraint_forward::{ConstraintP, NullConstraint};
use crate::theory::arith::linear::partial_model::ArithVariables;
use crate::util::bin_heap::{BinaryHeap, CmpFcn, handle};
use crate::util::dense_map::DenseMap;
use crate::util::statistics_registry::StatisticsRegistry;
use crate::util::statistics_stats::IntStat;
use crate::{Assert, Unreachable};

#[derive(Clone)]
pub struct ComparatorPivotRule {
    d_errorSet: Weak<ErrorSet>,
    d_rule: ErrorSelectionRule,
}

impl ComparatorPivotRule {
    pub fn new(es: &Weak<ErrorSet>, r: ErrorSelectionRule) -> ComparatorPivotRule {
        ComparatorPivotRule {
            d_errorSet: es.clone(),
            d_rule: r,
        }
    }

    pub fn getRule(&self) -> ErrorSelectionRule {
        self.d_rule
    }
}

impl CmpFcn<ArithVar> for ComparatorPivotRule {
    fn call(&self, v: &ArithVar, u: &ArithVar) -> bool {
        match self.d_rule {
            ErrorSelectionRule::VAR_ORDER => {
                // This needs to be the reverse of the minVariableOrder
                v > u
            }
            ErrorSelectionRule::MINIMUM_AMOUNT => {
                let es = self.d_errorSet.get();
                let vamt = es.getAmount(*v);
                let uamt = es.getAmount(*u);
                let cmp = vamt.cmp(&uamt);
                if cmp == 0 { v > u } else { cmp > 0 }
            }
            ErrorSelectionRule::MAXIMUM_AMOUNT | ErrorSelectionRule::SUM_METRIC => {
                // eikon: safe mode never has these rules.
                Unreachable!()
            }
        }
    }
}

pub type FocusSet = BinaryHeap<ArithVar, ComparatorPivotRule>;
pub type FocusSetHandle = handle<ArithVar>;

#[derive(Clone)]
pub struct ErrorInformation {
    /// The variable that is in error.
    d_variable: ArithVar,

    /// The constraint that was violated.
    /// This needs to be saved in case that the
    /// violated constraint
    d_violated: ConstraintP,

    /// This is the sgn of the first derivate the variable must move to
    /// satisfy the bound violated.
    /// If d_sgn > 0, then d_violated was a lowerbound.
    /// If d_sgn < 0, then d_violated was an upperbound.
    d_sgn: i32,

    /// If this is true, then the variable is in the focus set and the focus
    /// heap. d_handle is then a reasonable thing to interpret.
    /// If this is false, the variable is somewhere in
    d_inFocus: bool,
    d_handle: FocusSetHandle,

    /// Auxillary information for storing the difference between a variable
    /// and its bound. Only set on signals.
    d_amount: Option<DeltaRational>,
}

impl Default for ErrorInformation {
    fn default() -> ErrorInformation {
        ErrorInformation {
            d_variable: ARITHVAR_SENTINEL,
            d_violated: NullConstraint,
            d_sgn: 0,
            d_inFocus: false,
            d_handle: FocusSetHandle::default(),
            d_amount: None,
        }
    }
}

impl ErrorInformation {
    pub fn new(var: ArithVar, vio: &ConstraintP, sgn: i32) -> ErrorInformation {
        let ei = ErrorInformation {
            d_variable: var,
            d_violated: vio.clone(),
            d_sgn: sgn,
            d_inFocus: false,
            d_handle: FocusSetHandle::default(),
            d_amount: None,
        };
        Assert!(ei.debugInitialized());
        ei
    }

    pub fn reset(&mut self, c: &ConstraintP, sgn: i32) {
        Assert!(*c != NullConstraint);
        self.d_violated = c.clone();
        self.d_sgn = sgn;

        self.d_amount = None;
    }

    pub fn getVariable(&self) -> ArithVar {
        self.d_variable
    }

    pub fn sgn(&self) -> i32 {
        self.d_sgn
    }

    pub fn inFocus(&self) -> bool {
        self.d_inFocus
    }
    pub fn focusSgn(&self) -> i32 {
        if self.d_inFocus { self.sgn() } else { 0 }
    }

    pub fn setInFocus(&mut self, inFocus: bool) {
        self.d_inFocus = inFocus;
    }

    pub fn getAmount(&self) -> &DeltaRational {
        self.d_amount.as_ref().expect("no amount set")
    }

    pub fn setAmount(&mut self, am: &DeltaRational) {
        self.d_amount = Some(am.clone());
    }

    pub fn setHandle(&mut self, h: FocusSetHandle) {
        Assert!(self.d_inFocus);
        self.d_handle = h;
    }
    pub fn getHandle(&self) -> &FocusSetHandle {
        &self.d_handle
    }

    pub fn debugInitialized(&self) -> bool {
        self.d_variable != ARITHVAR_SENTINEL && self.d_violated != NullConstraint && self.d_sgn != 0
    }
}

pub type ErrorInfoMap = DenseMap<ErrorInformation>;

/// eikon: cvc5 registers these and never changes them (docs/cvc5-changes.md,
/// "Code that nothing reaches").
#[allow(dead_code)]
struct Statistics {
    d_enqueues: IntStat,
    d_enqueuesCollection: IntStat,
    d_enqueuesDiffMode: IntStat,
    d_enqueuesVarOrderMode: IntStat,
    d_enqueuesCollectionDuplicates: IntStat,
    d_enqueuesVarOrderModeDuplicates: IntStat,
}

impl Statistics {
    fn new(sr: &StatisticsRegistry) -> Statistics {
        Statistics {
            d_enqueues: sr.registerInt("theory::arith::pqueue::enqueues", None),
            d_enqueuesCollection: sr.registerInt("theory::arith::pqueue::enqueuesCollection", None),
            d_enqueuesDiffMode: sr.registerInt("theory::arith::pqueue::enqueuesDiffMode", None),
            d_enqueuesVarOrderMode: sr
                .registerInt("theory::arith::pqueue::enqueuesVarOrderMode", None),
            d_enqueuesCollectionDuplicates: sr
                .registerInt("theory::arith::pqueue::enqueuesCollectionDuplicates", None),
            d_enqueuesVarOrderModeDuplicates: sr.registerInt(
                "theory::arith::pqueue::enqueuesVarOrderModeDuplicates",
                None,
            ),
        }
    }
}

pub struct ErrorSet {
    d_this: Weak<ErrorSet>,

    /// Reference to the arithmetic partial model for checking if a variable
    /// is consistent with its upper and lower bounds.
    d_variables: Weak<ArithVariables>,

    /// The set of all variables that violate exactly one of their bounds.
    d_errInfo: RefCell<ErrorInfoMap>,

    d_selectionRule: Cell<ErrorSelectionRule>,
    /// The ordered heap for the variables that are in ErrorSet.
    d_focus: RefCell<FocusSet>,

    /// Before a variable is added to the error set, it is added to the
    /// signals list. A variable may appear on the list multiple times. This
    /// introduces a delay.
    d_signals: RefCell<ArithVarVec>,

    #[allow(dead_code)]
    d_statistics: Statistics,
}

impl ErrorSet {
    /// Computes the difference between the assignment and its bound for x.
    pub fn computeDiff(&self, v: ArithVar) -> DeltaRational {
        Assert!(self.inconsistent(v));
        let variables = self.d_variables.get();
        let beta = variables.getAssignment(v, None).clone();
        let diff = if variables.cmpAssignmentLowerBound(v) < 0 {
            &variables.getLowerBound(v) - &beta
        } else {
            &beta - &variables.getUpperBound(v)
        };

        Assert!(diff.sgn() > 0);
        diff
    }

    fn recomputeAmount(&self, v: ArithVar, rule: ErrorSelectionRule) {
        match rule {
            ErrorSelectionRule::MINIMUM_AMOUNT => {
                let diff = self.computeDiff(v);
                self.d_errInfo.borrow_mut().get(v).setAmount(&diff);
            }
            ErrorSelectionRule::VAR_ORDER => {
                // do nothing
            }
            ErrorSelectionRule::MAXIMUM_AMOUNT | ErrorSelectionRule::SUM_METRIC => {
                // eikon: safe mode never has these rules.
                Unreachable!()
            }
        }
    }

    fn update(&self, v: ArithVar) {
        let (inFocus, h) = {
            let errInfo = self.d_errInfo.borrow();
            (errInfo[v].inFocus(), errInfo[v].getHandle().clone())
        };
        if inFocus {
            match self.getSelectionRule() {
                ErrorSelectionRule::MINIMUM_AMOUNT => {
                    let diff = self.computeDiff(v);
                    self.d_errInfo.borrow_mut().get(v).setAmount(&diff);
                    self.d_focus.borrow_mut().update_val(&h, &v);
                }
                ErrorSelectionRule::VAR_ORDER => {
                    // do nothing
                }
                ErrorSelectionRule::MAXIMUM_AMOUNT | ErrorSelectionRule::SUM_METRIC => {
                    // eikon: safe mode never has these rules.
                    Unreachable!()
                }
            }
        }
    }

    /// A variable becomes satisfied.
    fn transitionVariableOutOfError(&self, v: ArithVar) {
        Assert!(!self.inconsistent(v));
        let (inFocus, h) = {
            let errInfo = self.d_errInfo.borrow();
            let ei = &errInfo[v];
            Assert!(ei.debugInitialized());
            (ei.inFocus(), ei.getHandle().clone())
        };
        if inFocus {
            self.d_focus.borrow_mut().erase(&h);
            self.d_errInfo.borrow_mut().get(v).setInFocus(false);
        }
        self.d_errInfo.borrow_mut().remove(v);
    }

    fn transitionVariableIntoError(&self, v: ArithVar) {
        Assert!(self.inconsistent(v));
        let variables = self.d_variables.get();
        let vilb = variables.cmpAssignmentLowerBound(v) < 0;
        let sgn = if vilb { 1 } else { -1 };
        let c = if vilb {
            variables.getLowerBoundConstraint(v)
        } else {
            variables.getUpperBoundConstraint(v)
        };
        self.d_errInfo
            .borrow_mut()
            .set(v, &ErrorInformation::new(v, &c, sgn));

        match self.getSelectionRule() {
            ErrorSelectionRule::MINIMUM_AMOUNT => {
                let diff = self.computeDiff(v);
                self.d_errInfo.borrow_mut().get(v).setAmount(&diff);
            }
            ErrorSelectionRule::VAR_ORDER => {
                // do nothing
            }
            ErrorSelectionRule::MAXIMUM_AMOUNT | ErrorSelectionRule::SUM_METRIC => {
                // eikon: safe mode never has these rules.
                Unreachable!()
            }
        }
        self.d_errInfo.borrow_mut().get(v).setInFocus(true);
        let handle = self.d_focus.borrow_mut().push(&v);
        self.d_errInfo.borrow_mut().get(v).setHandle(handle);
    }

    pub fn new(sr: &StatisticsRegistry, var: &Rc<ArithVariables>) -> Rc<ErrorSet> {
        Rc::new_cyclic(|this: &Weak<ErrorSet>| ErrorSet {
            d_this: this.clone(),
            d_variables: Rc::downgrade(var),
            d_errInfo: RefCell::new(ErrorInfoMap::default()),
            d_selectionRule: Cell::new(ErrorSelectionRule::VAR_ORDER),
            d_focus: RefCell::new(FocusSet::new(ComparatorPivotRule::new(
                this,
                ErrorSelectionRule::VAR_ORDER,
            ))),
            d_signals: RefCell::new(ArithVarVec::new()),
            d_statistics: Statistics::new(sr),
        })
    }

    /// eikon: the variables in error, in the order of `d_errInfo`'s keys.
    pub fn errorBegin(&self) -> Vec<ArithVar> {
        self.d_errInfo.borrow().begin().copied().collect()
    }

    pub fn inError(&self, v: ArithVar) -> bool {
        self.d_errInfo.borrow().isKey(v)
    }

    pub fn pushFocusInto(&self, vec: &mut ArithVarVec) {
        vec.extend(self.d_focus.borrow().begin());
    }

    pub fn getSelectionRule(&self) -> ErrorSelectionRule {
        self.d_selectionRule.get()
    }

    pub fn setSelectionRule(&self, rule: ErrorSelectionRule) {
        if rule != self.getSelectionRule() {
            let mut into = FocusSet::new(ComparatorPivotRule::new(&self.d_this, rule));
            let focus: Vec<ArithVar> = self.d_focus.borrow().begin().collect();
            for v in focus {
                let inFocus = self.d_errInfo.borrow()[v].inFocus();
                if inFocus {
                    self.recomputeAmount(v, rule);
                    let handle = into.push(&v);
                    self.d_errInfo.borrow_mut().get(v).setHandle(handle);
                }
            }
            self.d_focus.borrow_mut().swap(&mut into);
            self.d_selectionRule.set(rule);
        }
        Assert!(self.getSelectionRule() == rule);
    }

    pub fn topFocusVariable(&self) -> ArithVar {
        Assert!(!self.focusEmpty());
        *self.d_focus.borrow().top()
    }

    pub fn signalVariable(&self, var: ArithVar) {
        self.d_signals.borrow_mut().push(var);
    }

    pub fn inconsistent(&self, var: ArithVar) -> bool {
        !self.d_variables.get().assignmentIsConsistent(var)
    }

    pub fn errorEmpty(&self) -> bool {
        self.d_errInfo.borrow().empty()
    }
    pub fn errorSize(&self) -> u32 {
        self.d_errInfo.borrow().size() as u32
    }

    pub fn focusEmpty(&self) -> bool {
        self.d_focus.borrow().empty()
    }

    pub fn getSgn(&self, x: ArithVar) -> i32 {
        Assert!(self.inError(x));
        self.d_errInfo.borrow()[x].sgn()
    }
    pub fn focusSgn(&self, v: ArithVar) -> i32 {
        if self.inError(v) {
            self.d_errInfo.borrow()[v].focusSgn()
        } else {
            0
        }
    }

    /// Clears the set.
    pub fn clear(&self) {
        // Nothing should be relaxed!
        self.d_signals.borrow_mut().clear();
        self.d_errInfo.borrow_mut().purge();
        self.d_focus.borrow_mut().clear();
    }

    pub fn reduceToSignals(&self) {
        for curr in self.errorBegin() {
            self.signalVariable(curr);
        }

        self.d_errInfo.borrow_mut().purge();
        self.d_focus.borrow_mut().clear();
    }

    pub fn noSignals(&self) -> bool {
        self.d_signals.borrow().is_empty()
    }
    pub fn moreSignals(&self) -> bool {
        !self.noSignals()
    }
    pub fn topSignal(&self) -> ArithVar {
        Assert!(self.moreSignals());
        *self.d_signals.borrow().last().unwrap()
    }

    /// Moves a variable out of the signals.
    /// This moves it into the error set.
    /// Return the previous focus sign.
    pub fn popSignal(&self) -> i32 {
        let back = self.d_signals.borrow_mut().pop().unwrap();

        if self.inError(back) {
            let (prevSgn, focusSgn) = {
                let errInfo = self.d_errInfo.borrow();
                (errInfo[back].sgn(), errInfo[back].focusSgn())
            };
            let variables = self.d_variables.get();
            let vilb = variables.cmpAssignmentLowerBound(back) < 0;
            let viub = variables.cmpAssignmentUpperBound(back) > 0;
            if vilb || viub {
                Assert!(!vilb || !viub);
                let currSgn = if vilb { 1 } else { -1 };
                if currSgn != prevSgn {
                    let curr = if vilb {
                        variables.getLowerBoundConstraint(back)
                    } else {
                        variables.getUpperBoundConstraint(back)
                    };
                    self.d_errInfo.borrow_mut().get(back).reset(&curr, currSgn);
                }
                self.update(back);
            } else {
                self.transitionVariableOutOfError(back);
            }
            focusSgn
        } else {
            if self.inconsistent(back) {
                self.transitionVariableIntoError(back);
            }
            0
        }
    }

    pub fn getAmount(&self, v: ArithVar) -> Ref<'_, DeltaRational> {
        Ref::map(self.d_errInfo.borrow(), |m| m[v].getAmount())
    }
}
