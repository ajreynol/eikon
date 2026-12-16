//! Port of src/theory/quantifiers/quantifiers_state.{h,cpp}.
//!
//! Utility for quantifiers state.
//!
//! QuantifiersState derives from TheoryState, so it holds that class's
//! members (`base`) and implements its trait (docs/porting.md, "Inheritance
//! and virtual methods"). Its counters, which cvc5 changes in `const`-free
//! methods, are `Cell`s, as the methods take `&self`. `debugPrintEqualityEngine`
//! writes only to the trace channel, which eikon does not have, so it does
//! nothing. `getInstWhenNeedsCheck` matches on every mode, so cvc5's final
//! `else`, which no mode reaches, is left out.

use std::cell::Cell;
use std::rc::Rc;

use crate::context::cdo::CDO;
use crate::options::InstWhenMode;
use crate::smt::env::Env;
use crate::theory::logic_info::LogicInfo;
use crate::theory::quantifiers::quantifiers_statistics::QuantifiersStatistics;
use crate::theory::theory::{EFFORT_FULL, EFFORT_LAST_CALL, Effort};
use crate::theory::theory_state::{TheoryState, TheoryState_data};
use crate::theory::valuation::Valuation;

/// The quantifiers state.
pub struct QuantifiersState {
    pub base: TheoryState_data,
    /// The number of instantiation rounds in this SAT context
    d_ierCounterc: CDO<u64>,
    /// Conflicting instantiation in this SAT context
    d_conflictInst: CDO<bool>,
    /// The number of total instantiation rounds (full effort)
    d_ierCounter: Cell<u64>,
    /// The number of total instantiation rounds (last call effort)
    d_ierCounterLc: Cell<u64>,
    /// A counter to remember the last value of d_ierCounterLc where we a
    /// full effort check. This is used for interleaving theory combination
    /// and quantifier instantiation rounds.
    d_ierCounterLastLc: Cell<u64>,
    /// The number of instantiation rounds we run for each call to theory
    /// combination.
    d_instWhenPhase: u64,
    /// Information about the logic we're operating within.
    d_logicInfo: Rc<LogicInfo>,
    /// The statistics
    d_statistics: QuantifiersStatistics,
}

impl QuantifiersState {
    pub fn new(env: &Rc<Env>, val: &Valuation, logicInfo: &Rc<LogicInfo>) -> Self {
        let base = TheoryState_data::new(env, val);
        let context = base.base.context();
        let d_statistics = QuantifiersStatistics::new(&base.base.statisticsRegistry());
        // eikon: --inst-when-phase is expert, so its value is its default.
        let instWhenPhase: i64 = 2;
        // allow theory combination to go first, once initially
        let d_ierCounter = 0;
        let this = Self {
            d_ierCounterc: CDO::new(&context, Some(&0)),
            d_conflictInst: CDO::new(&context, Some(&false)),
            d_ierCounter: Cell::new(d_ierCounter),
            d_ierCounterLc: Cell::new(0),
            d_ierCounterLastLc: Cell::new(0),
            d_instWhenPhase: 1 + if instWhenPhase < 1 {
                1
            } else {
                instWhenPhase as u64
            },
            d_logicInfo: logicInfo.clone(),
            d_statistics,
            base,
        };
        this.d_ierCounterc.set(&d_ierCounter);
        this
    }

    /// Increment the instantiation counters, called once at the beginning of
    /// when we perform a check with quantifiers engine for the given effort.
    pub fn incrementInstRoundCounters(&self, e: Effort) {
        if e == EFFORT_FULL {
            // increment if a last call happened, or already were in phase
            if self.d_ierCounterLastLc.get() != self.d_ierCounterLc.get()
                || !self.d_ierCounter.get().is_multiple_of(self.d_instWhenPhase)
            {
                self.d_ierCounter.set(self.d_ierCounter.get() + 1);
                self.d_ierCounterLastLc.set(self.d_ierCounterLc.get());
                let c = *self.d_ierCounterc.get();
                self.d_ierCounterc.set(&(c + 1));
            }
        } else if e == EFFORT_LAST_CALL {
            self.d_ierCounterLc.set(self.d_ierCounterLc.get() + 1);
        }
    }

    /// Get whether we need to check at effort e based on the inst-when mode.
    /// This option determines the policy of quantifier instantiation and
    /// theory combination, e.g. does it run before, after, or interleaved with
    /// theory combination. This is based on the state of the counters
    /// maintained by this class.
    pub fn getInstWhenNeedsCheck(&self, e: Effort) -> bool {
        let mode = self.base.base.options().borrow().quantifiers().instWhenMode;
        let d_valuation = &self.base.d_valuation;
        // determine if we should perform check, based on instWhenMode
        match mode {
            InstWhenMode::FULL => e >= EFFORT_FULL,
            InstWhenMode::FULL_DELAY => e >= EFFORT_FULL && !d_valuation.needCheck(),
            InstWhenMode::FULL_LAST_CALL => {
                (e == EFFORT_FULL && !self.d_ierCounter.get().is_multiple_of(self.d_instWhenPhase))
                    || e == EFFORT_LAST_CALL
            }
            InstWhenMode::FULL_DELAY_LAST_CALL => {
                (e == EFFORT_FULL
                    && !d_valuation.needCheck()
                    && !self.d_ierCounter.get().is_multiple_of(self.d_instWhenPhase))
                    || e == EFFORT_LAST_CALL
            }
            InstWhenMode::LAST_CALL => e >= EFFORT_LAST_CALL,
            InstWhenMode::LAST_CALL_DELAY => e >= EFFORT_LAST_CALL && !d_valuation.needCheck(),
        }
    }

    /// Get the number of instantiation rounds performed in this SAT context
    pub fn getInstRoundDepth(&self) -> u64 {
        *self.d_ierCounterc.get()
    }

    /// Get the total number of instantiation rounds performed
    pub fn getInstRounds(&self) -> u64 {
        self.d_ierCounter.get()
    }

    /// debug print equality engine on trace c
    pub fn debugPrintEqualityEngine(&self, _c: &str) {
        // eikon: tracing is not ported, so the trace channel is never on.
    }

    /// get the logic info
    pub fn getLogicInfo(&self) -> &LogicInfo {
        &self.d_logicInfo
    }

    /// get the stats
    pub fn getStats(&self) -> &QuantifiersStatistics {
        &self.d_statistics
    }

    /// Mark conflicting instance
    pub fn notifyConflictingInst(&self) {
        self.d_conflictInst.set(&true);
    }

    /// Is conflicting instance?
    pub fn isConflictingInst(&self) -> bool {
        *self.d_conflictInst.get()
    }
}

impl TheoryState for QuantifiersState {
    fn TheoryState_data(&self) -> &TheoryState_data {
        &self.base
    }
}
