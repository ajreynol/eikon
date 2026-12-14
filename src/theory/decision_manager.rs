//! Port of src/theory/decision_manager.{h,cpp}.
//!
//! eikon: without `STRAT_ORACLE_ARG_VALUE` and `STRAT_SEP_NEG_GUARD`, whose
//! strategies belong to oracles and separation logic, which safe mode
//! excludes. The theories own their strategies; the manager keeps a `Weak` to
//! each, and its sets of strategies compare them by identity.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::ops::Bound::{Excluded, Unbounded};
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::Node;
use crate::base::pointer::Pointer;
use crate::context::cdlist::CDList;
use crate::context::context::Context;
use crate::theory::decision_strategy::DecisionStrategy;

/// The order of the global decision strategy used by the TheoryEngine
/// for getNextDecision.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum StrategyId {
    //----- assume-feasibile strategies
    //  These are required to go first for the sake of model-soundness. In
    //  other words, if these strategies did not go first, we might answer
    //  "sat" for problems that are unsat.
    STRAT_QUANT_CEGQI_FEASIBLE,
    STRAT_QUANT_SYGUS_FEASIBLE,
    // placeholder for last model-sound required strategy
    STRAT_LAST_M_SOUND,
    //----- finite model finding strategies
    //  We require these go here for the sake of finite-model completeness. In
    //  other words, if these strategies did not go before other decisions, we
    //  might be non-terminating instead of answering "sat" with a solution
    //  within a given a bound.
    STRAT_UF_COMBINED_CARD,
    STRAT_UF_CARD,
    STRAT_DT_SYGUS_ENUM_ACTIVE,
    STRAT_DT_SYGUS_ENUM_SIZE,
    STRAT_STRINGS_SUM_LENGTHS,
    STRAT_QUANT_BOUND_INT_SIZE,
    STRAT_QUANT_CEGIS_UNIF_NUM_ENUMS,
    // placeholder for last finite-model-complete required strategy
    STRAT_LAST_FM_COMPLETE,
    //----- decision strategies that are optimizations
    STRAT_ARRAYS,
    STRAT_LAST,
}

/// The scope of a strategy, used in registerStrategy below
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StrategyScope {
    // The strategy is user-context dependent, that is, it is cleared when
    // the user context is popped.
    STRAT_SCOPE_USER_CTX_DEPENDENT,
    // The strategy is local to a check-sat call, that is, it is cleared on
    // a call to presolve.
    STRAT_SCOPE_LOCAL_SOLVE,
    // The strategy is context-independent.
    STRAT_SCOPE_CTX_INDEPENDENT,
}

/// DecisionManager
///
/// This class manages all "decision strategies" for theory solvers in
/// TheoryEngine. A decision strategy is a callback in the SAT solver for
/// imposing its next decision. This is useful, for instance, in
/// branch-and-bound algorithms where we require that the first decision
/// is a bound on some quantity. For instance, finite model finding may impose
/// a bound on the cardinality of an uninterpreted sort as the first decision.
///
/// This class maintains a user-context-dependent set of pointers to
/// DecisionStrategy objects, which implement indivdual decision strategies.
///
/// Decision strategies may be registered to this class via registerStrategy
/// at any time during solving. They are cleared via a call to reset during
/// TheoryEngine's postSolve method.
///
/// Decision strategies have a fixed order, which is managed by the enumeration
/// type StrategyId, where strategies with smaller id have higher precedence
/// in our global decision strategy.
pub struct DecisionManager {
    /// Map containing all strategies registered to this manager
    d_reg_strategy: RefCell<BTreeMap<StrategyId, Vec<Weak<dyn DecisionStrategy>>>>,
    /// Set of decision strategies in this user context
    d_strategyCacheC: CDList<Weak<dyn DecisionStrategy>>,
    /// Set of decision strategies that are context independent
    d_strategyCache: RefCell<Vec<Weak<dyn DecisionStrategy>>>,
}

impl DecisionManager {
    pub fn new(userContext: &Context) -> Self {
        Self {
            d_reg_strategy: RefCell::new(BTreeMap::new()),
            d_strategyCacheC: CDList::new(userContext, None, None),
            d_strategyCache: RefCell::new(Vec::new()),
        }
    }

    /// presolve
    ///
    /// This clears all decision strategies that are registered to this manager
    /// that no longer exist in the current user context.
    /// We require that each satisfiability check beyond the first calls this
    /// function exactly once. It is called during TheoryEngine::presolve.
    pub fn presolve(&self) {
        // remove the strategies that are not in this user context
        let mut active: Vec<Weak<dyn DecisionStrategy>> = Vec::new();
        for i in self.d_strategyCacheC.begin() {
            insert(&mut active, &i);
        }
        for ds in self.d_strategyCache.borrow().iter() {
            insert(&mut active, ds);
        }
        let tmp = std::mem::take(&mut *self.d_reg_strategy.borrow_mut());
        let mut reg = self.d_reg_strategy.borrow_mut();
        for (id, strategies) in tmp {
            for ds in strategies {
                if active.iter().any(|a| Weak::ptr_eq(a, &ds)) {
                    // if its active, we keep it
                    reg.entry(id).or_default().push(ds);
                }
            }
        }
    }

    /// Registers the strategy ds with this manager. The id specifies when the
    /// strategy should be run. The argument sscope indicates the scope of the
    /// strategy, i.e. how long it persists.
    ///
    /// Typically, strategies that are user-context-dependent are those that are
    /// in response to an assertion (e.g. a strategy that decides that a sygus
    /// conjecture is feasible). An example of a strategy that is context
    /// independent is the combined cardinality decision strategy for finite model
    /// finding for UF, which is not specific to any formula/type.
    pub fn registerStrategy(
        &self,
        id: StrategyId,
        ds: &Rc<dyn DecisionStrategy>,
        sscope: Option<StrategyScope>,
    ) {
        let sscope = sscope.unwrap_or(StrategyScope::STRAT_SCOPE_USER_CTX_DEPENDENT);
        ds.initialize();
        let weak = Rc::downgrade(ds);
        self.d_reg_strategy
            .borrow_mut()
            .entry(id)
            .or_default()
            .push(weak.clone());
        if sscope == StrategyScope::STRAT_SCOPE_USER_CTX_DEPENDENT {
            // store it in the user-context-dependent list
            self.d_strategyCacheC.push_back(&weak);
        } else if sscope == StrategyScope::STRAT_SCOPE_CTX_INDEPENDENT {
            // it is context independent
            insert(&mut self.d_strategyCache.borrow_mut(), &weak);
        } else {
            // it is local to this call, we don't cache it
            Assert!(sscope == StrategyScope::STRAT_SCOPE_LOCAL_SOLVE);
        }
    }

    /// Get the next decision request
    ///
    /// If this method returns a non-null node n, then n is a literal corresponding
    /// to the next decision that the SAT solver should take. If this method
    /// returns null, then no decisions are required by a decision strategy
    /// registered to this class. In the latter case, the SAT solver will choose
    /// a decision based on its given heuristic.
    ///
    /// A strategy can preregister new literals, and so register new
    /// strategies, while it is asked: as cvc5's walk of the `std::map`, this
    /// one visits an identifier added after the current one, and reads the
    /// number of strategies of an identifier once, before asking them.
    pub fn getNextDecisionRequest(&self) -> Node {
        let mut current: Option<StrategyId> = None;
        loop {
            let next = {
                let reg = self.d_reg_strategy.borrow();
                let mut range = match current {
                    None => reg.range(..),
                    Some(id) => reg.range((Excluded(id), Unbounded)),
                };
                range.next().map(|(id, strategies)| (*id, strategies.len()))
            };
            let Some((id, size)) = next else {
                break;
            };
            current = Some(id);
            for i in 0..size {
                let ds = self.d_reg_strategy.borrow()[&id][i].get();
                let lit = ds.getNextDecisionRequest();
                if !lit.isNull() {
                    return lit;
                }
            }
        }
        Node::null()
    }
}

/// Insert ds into the set of strategies (by identity) strategies.
fn insert(strategies: &mut Vec<Weak<dyn DecisionStrategy>>, ds: &Weak<dyn DecisionStrategy>) {
    if !strategies.iter().any(|s| Weak::ptr_eq(s, ds)) {
        strategies.push(ds.clone());
    }
}
