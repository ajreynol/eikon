//! Port of src/theory/strings/strategy.{h,cpp}.
//!
//! Strategy of the theory of strings.
//!
//! What safe mode cannot reach is left out (docs/porting.md, "Safe mode
//! decides the scope"), and `InferStep` is numbered without it:
//! - The steps of the array-inspired solver for sequence updates,
//!   `CHECK_SEQUENCES_ARRAY_CONCAT`, `CHECK_SEQUENCES_ARRAY` and
//!   `CHECK_SEQUENCES_ARRAY_EAGER`: `initializeStrategy` adds them only when
//!   `--seq-array` is not `none`, and that option is expert and nothing sets
//!   it.
//! - `CHECK_REGISTER_TERMS_NF`, which `initializeStrategy` never adds
//!   (docs/cvc5-changes.md, "Code that nothing reaches").
//! - `CHECK_MEMBERSHIP_EAGER`: its step, `RegExpSolver::checkMembershipsEager`,
//!   does nothing unless `--strings-re-posc-eager` is on, and that option is
//!   expert and nothing sets it.
//! - The printing of steps (`operator<<`), which only tracing uses.
//!
//! `--strings-ff` and `--strings-len-norm` are expert and nothing sets them,
//! so they are always on: `CHECK_FLAT_FORMS` and `CHECK_LENGTH_EQC` are
//! always added.
//!
//! As the methods take `&self`, the members are in a `Cell` and `RefCell`s.
//! `stepBegin` and `stepEnd` return the index of the step in the list, as
//! StrategyBase's do (src/theory/strategy.rs), and `getStep` reads the step at
//! an index, where cvc5 dereferences the iterator.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::Rc;

use crate::Assert;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::theory::Effort;

/// inference steps
///
/// Corresponds to a step in the overall strategy of the strings solver. For
/// details on the individual steps, see documentation on the inference schemas
/// within Strategy.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum InferStep {
    // placeholder specfying no inference step
    NONE,

    // indicates that the strategy should break if lemmas or facts are added
    BREAK,
    // check initial
    CHECK_INIT,
    // check constant equivalence classes
    CHECK_CONST_EQC,
    // check extended function evaluation
    CHECK_EXTF_EVAL,
    // check cycles
    CHECK_CYCLES,
    // check flat forms
    CHECK_FLAT_FORMS,
    // check normal forms equalities, propagate only
    CHECK_NORMAL_FORMS_EQ_PROP,
    // check normal forms equalities
    CHECK_NORMAL_FORMS_EQ,
    // check normal forms disequalities
    CHECK_NORMAL_FORMS_DEQ,
    // check codes
    CHECK_CODES,
    // check lengths for equivalence classes
    CHECK_LENGTH_EQC,
    // check for eager extended function reductions
    CHECK_EXTF_REDUCTION_EAGER,
    // check extended function reductions
    CHECK_EXTF_REDUCTION,
    // check regular expression memberships
    CHECK_MEMBERSHIP,
    // check cardinality
    CHECK_CARDINALITY,

    // unknown inference step
    UNKNOWN,
}

/// The strategy of theory of strings.
///
/// This stores a sequence of the above enum that indicates the calls to
/// runInferStep to make on the theory of strings, given by parent.
pub struct Strategy {
    base: EnvObj,
    /// is strategy initialized
    d_strategy_init: Cell<bool>,
    /// the strategy
    d_infer_steps: RefCell<Vec<(InferStep, i32)>>,
    /// the range (begin, end) of steps to run at given efforts
    d_strat_steps: RefCell<BTreeMap<Effort, (usize, usize)>>,
}

impl Strategy {
    pub fn new(env: &Rc<Env>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_strategy_init: Cell::new(false),
            d_infer_steps: RefCell::new(Vec::new()),
            d_strat_steps: RefCell::new(BTreeMap::new()),
        }
    }

    /// is this strategy initialized?
    pub fn isStrategyInit(&self) -> bool {
        self.d_strategy_init.get()
    }

    /// do we have a strategy for effort e?
    pub fn hasStrategyEffort(&self, e: Effort) -> bool {
        self.d_strat_steps.borrow().contains_key(&e)
    }

    /// begin and end iterators for effort e
    ///
    /// eikon: the index of the step in the list.
    pub fn stepBegin(&self, e: Effort) -> usize {
        let strat_steps = self.d_strat_steps.borrow();
        let it = strat_steps.get(&e);
        Assert!(it.is_some());
        it.expect("a strategy for this effort").0
    }

    /// eikon: the index of the step in the list.
    pub fn stepEnd(&self, e: Effort) -> usize {
        let strat_steps = self.d_strat_steps.borrow();
        let it = strat_steps.get(&e);
        Assert!(it.is_some());
        it.expect("a strategy for this effort").1
    }

    /// eikon: the step at index i, which cvc5 reads through an iterator
    /// (above).
    pub fn getStep(&self, i: usize) -> (InferStep, i32) {
        self.d_infer_steps.borrow()[i]
    }

    /// add strategy step
    ///
    /// This adds (s,effort) as a strategy step to the vectors d_infer_steps and
    /// d_infer_step_effort. This indicates that a call to runInferStep should
    /// be run as the next step in the strategy. If addBreak is true, we add
    /// a BREAK to the strategy following this step.
    fn addStrategyStep(&self, s: InferStep, effort: Option<i32>, addBreak: Option<bool>) {
        let effort = effort.unwrap_or(0);
        let mut infer_steps = self.d_infer_steps.borrow_mut();
        // must run check init first
        Assert!((s == InferStep::CHECK_INIT) == infer_steps.is_empty());
        infer_steps.push((s, effort));
        if addBreak.unwrap_or(true) {
            infer_steps.push((InferStep::BREAK, 0));
        }
    }

    /// initialize the strategy
    ///
    /// This initializes the above information based on the options. This makes
    /// a series of calls to addStrategyStep above.
    pub fn initializeStrategy(&self) {
        // initialize the strategy if not already done so
        if !self.d_strategy_init.get() {
            let mut step_begin: BTreeMap<Effort, usize> = BTreeMap::new();
            let mut step_end: BTreeMap<Effort, usize> = BTreeMap::new();
            self.d_strategy_init.set(true);
            let opts = self.base.options();
            let opts = opts.borrow();
            let strings = opts.strings();
            // beginning indices
            step_begin.insert(Effort::EFFORT_FULL, 0);
            // add the inference steps
            self.addStrategyStep(InferStep::CHECK_INIT, None, None);
            self.addStrategyStep(InferStep::CHECK_CONST_EQC, None, None);
            self.addStrategyStep(InferStep::CHECK_EXTF_EVAL, Some(0), None);
            // eikon: no CHECK_SEQUENCES_ARRAY_EAGER, as --seq-array is none
            // (see the header).
            // we must check cycles before using flat forms
            self.addStrategyStep(InferStep::CHECK_CYCLES, None, None);
            // eikon: --strings-ff is always on (see the header).
            self.addStrategyStep(InferStep::CHECK_FLAT_FORMS, None, None);
            self.addStrategyStep(InferStep::CHECK_EXTF_REDUCTION_EAGER, None, None);
            // eikon: no CHECK_MEMBERSHIP_EAGER, as --strings-re-posc-eager is
            // off (see the header).
            self.addStrategyStep(InferStep::CHECK_NORMAL_FORMS_EQ_PROP, None, None);
            self.addStrategyStep(InferStep::CHECK_NORMAL_FORMS_EQ, None, None);
            self.addStrategyStep(InferStep::CHECK_EXTF_EVAL, Some(1), None);
            self.addStrategyStep(InferStep::CHECK_NORMAL_FORMS_DEQ, None, None);
            self.addStrategyStep(InferStep::CHECK_CODES, None, None);
            // eikon: --strings-len-norm is always on (see the header).
            self.addStrategyStep(InferStep::CHECK_LENGTH_EQC, None, None);
            // eikon: no CHECK_SEQUENCES_ARRAY_CONCAT or CHECK_SEQUENCES_ARRAY,
            // as --seq-array is none (see the header).
            if strings.stringExp {
                self.addStrategyStep(InferStep::CHECK_EXTF_REDUCTION, None, None);
            }
            self.addStrategyStep(InferStep::CHECK_MEMBERSHIP, None, None);
            self.addStrategyStep(InferStep::CHECK_CARDINALITY, None, None);
            step_end.insert(Effort::EFFORT_FULL, self.d_infer_steps.borrow().len() - 1);
            if strings.stringModelBasedReduction {
                step_begin.insert(Effort::EFFORT_LAST_CALL, self.d_infer_steps.borrow().len());
                self.addStrategyStep(InferStep::CHECK_EXTF_EVAL, Some(3), None);
                if strings.stringExp {
                    self.addStrategyStep(InferStep::CHECK_EXTF_REDUCTION, None, None);
                }
                self.addStrategyStep(InferStep::CHECK_MEMBERSHIP, None, None);
                step_end.insert(
                    Effort::EFFORT_LAST_CALL,
                    self.d_infer_steps.borrow().len() - 1,
                );
            }
            // set the beginning/ending ranges
            let mut strat_steps = self.d_strat_steps.borrow_mut();
            for (e, begin) in &step_begin {
                let it_end = step_end.get(e);
                Assert!(it_end.is_some());
                strat_steps.insert(*e, (*begin, *it_end.expect("an end for each effort")));
            }
        }
    }
}
