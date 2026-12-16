//! Port of src/prop/minisat/minisat.{h,cpp}, the adapter that makes MiniSat's
//! SimpSolver a CDCLTSatSolver. Theory callbacks run outside the solver
//! borrow so they can add literals and lemmas.
//!
//! eikon: the SimpSolver is made by the constructor, which cvc5 leaves to
//! `initialize(TheoryProxy*)`, because it needs only the options; the proxy
//! is attached by `initialize_proxy`. `setupOptions` is not ported: of the
//! options it reads, only `--sat-random-seed` is regular, and the seed only
//! drives random decisions and polarities, which the other options (expert)
//! leave off, so MiniSat keeps its defaults (src/prop/minisat/core/solver.rs).
//! The statistics, which refer to MiniSat's counters, are not ported, nor are
//! `getDecisions` and `getOrderHeap` (src/prop/sat_solver.rs), nor the unused
//! `toSatVariable`, `toMinisatlbool`, `toMinisatClause` and `getSolver`. The
//! constructors without an environment, the decision engine without a proxy
//! and the resource manager setter are eikon's, for white-box tests.

use std::cell::RefCell;
use std::rc::{Rc, Weak};
use std::sync::{
    Arc,
    atomic::{AtomicBool, Ordering},
};

use crate::Assert;
use crate::decision::decision_engine::DecisionEngine;
use crate::options::decision_options::DecisionMode;
use crate::options::prop_options::MinisatSimpMode;
use crate::proof::clause_id::{ClauseId, ClauseIdError, ClauseIdUndef};
use crate::proof::proof_node::Pf;
use crate::prop::minisat::core::solver::{SearchStep, Solver};
use crate::prop::minisat::core::solver_types::{
    Clause, Lit, Var, l_False, l_True, l_Undef, lbool, mkLit,
};
use crate::prop::minisat::simp::simp_solver::SimpSolver;
use crate::prop::prop_proof_manager::PropPfManager;
use crate::prop::sat_solver::{CDCLTSatSolver, SatSolver};
use crate::prop::sat_solver_types::{
    SAT_VALUE_FALSE, SAT_VALUE_TRUE, SAT_VALUE_UNKNOWN, SatClause, SatLiteral, SatValue,
    SatVariable,
};
use crate::prop::theory_proxy::TheoryProxy;
use crate::smt::env::Env;
use crate::util::hash::HashSet;
use crate::util::resource_manager::ResourceManager;

pub struct MinisatSatSolver {
    /// The SatSolver used
    d_minisat: RefCell<SimpSolver>,
    /// Stores assumptions passed via last solve() call.
    ///
    /// It is used in getUnsatAssumptions() to determine which of the literals
    /// in the final conflict clause are assumptions.
    d_assumptions: RefCell<HashSet<SatLiteral>>,
    // The decision engine reads live assignments while search borrows
    // d_minisat.
    assigns: Weak<RefCell<Vec<lbool>>>,
    asynch_interrupt: Arc<AtomicBool>,
}

impl MinisatSatSolver {
    pub fn new(env: &Rc<Env>) -> Self {
        let options = env.getOptions();
        let options = options.borrow();
        // Incremental solving is forced on (to avoid variable elimination)
        // unless using internal decision strategy.
        let incremental = options.base().incrementalSolving
            || options.decision().decisionMode != DecisionMode::INTERNAL;
        let solver = SimpSolver::new(
            Solver::withEnv(incremental, env),
            options.prop().minisatSimpMode,
            options.smt().produceUnsatCores,
            options.smt().produceProofs,
        );
        Self::fromSolver(solver).withResourceManager(&env.getResourceManager())
    }

    /// A solver without an environment, for white-box tests.
    pub fn withoutEnv(incremental: bool) -> Self {
        Self::fromSolver(SimpSolver::new(
            Solver::withIncremental(incremental),
            MinisatSimpMode::ALL,
            false,
            false,
        ))
    }

    fn fromSolver(solver: SimpSolver) -> Self {
        Self {
            assigns: solver.assignments(),
            asynch_interrupt: solver.interruptFlag(),
            d_minisat: RefCell::new(solver),
            d_assumptions: RefCell::default(),
        }
    }

    pub fn withResourceManager(mut self, manager: &Rc<ResourceManager>) -> Self {
        self.d_minisat.get_mut().setResourceManager(manager);
        self
    }

    /// For white-box tests without a theory proxy: the caller owns the
    /// decision engine and its CNF stream.
    pub fn setDecisionEngine(&self, engine: Option<&Rc<dyn DecisionEngine>>) {
        self.d_minisat.borrow_mut().setDecisionEngine(engine);
    }

    pub(in crate::prop::minisat) fn toMinisatLit(lit: SatLiteral) -> Lit {
        mkLit(Self::toMinisatVar(lit.getSatVariable()), lit.isNegated())
    }

    pub(in crate::prop::minisat) fn toSatLiteral(lit: Lit) -> SatLiteral {
        SatLiteral::new(lit.var() as SatVariable, lit.sign())
    }

    fn toSatLiteralValue(res: lbool) -> SatValue {
        if res == l_True {
            SAT_VALUE_TRUE
        } else if res == l_Undef {
            SAT_VALUE_UNKNOWN
        } else {
            Assert!(res == l_False);
            SAT_VALUE_FALSE
        }
    }

    pub(in crate::prop::minisat) fn toSatClause(clause: &Clause, sat_clause: &mut SatClause) {
        for i in 0..clause.size() {
            sat_clause.push(Self::toSatLiteral(clause[i]));
        }
        Assert!(clause.size() == sat_clause.len());
    }

    fn toMinisatVar(var: SatVariable) -> Var {
        let var = Var::try_from(var).expect("MiniSat requires an allocated variable");
        assert!(var <= Var::MAX / 2, "MiniSat literal space exhausted");
        var
    }

    /// cvc5's `d_minisat->solveLimited(assumps)`, `solve()` and
    /// `solve(assumps)`, which differ only in the budget.
    fn solveLimited(&self, assumptions: &[Lit]) -> lbool {
        let proxy = self.d_minisat.borrow().theoryProxy();
        let Some(proxy) = proxy else {
            return self.d_minisat.borrow_mut().solveLimited(assumptions);
        };
        let Some(mut state) = self.d_minisat.borrow_mut().startSearch(assumptions) else {
            return l_False;
        };
        // The theory callbacks run outside the borrow of the solver, since
        // they can add literals and lemmas.
        let result = loop {
            let step = self
                .d_minisat
                .borrow_mut()
                .advanceSearch(assumptions, &mut state);
            match step {
                SearchStep::Done(status) => break status,
                SearchStep::Decision => {
                    let next = self.pickBranchLit(&proxy);
                    self.d_minisat.borrow_mut().branch(&mut state, next);
                }
                SearchStep::TheoryCheck(effort) => proxy.theoryCheck(effort),
                SearchStep::Backtrack => proxy.notifyBacktrack(),
                SearchStep::Restart => proxy.notifyRestart(),
                SearchStep::GarbageCollect => unreachable!("SimpSolver collects its garbage"),
            }
        };
        let mut solver = self.d_minisat.borrow_mut();
        let result = solver.finishSearch(result);
        solver.endSearch();
        result
    }

    /// Solver::pickBranchLit with a theory proxy: the theory's requests,
    /// then the decision engine's, then MiniSat's activity order.
    fn pickBranchLit(&self, proxy: &TheoryProxy) -> Lit {
        loop {
            let mut requirePhase = false;
            let mut stopSearch = false;
            let lit = proxy.getNextDecisionRequest(&mut requirePhase, &mut stopSearch);
            if let Some(next) =
                self.d_minisat
                    .borrow_mut()
                    .resolveDecisionRequest(lit, requirePhase, stopSearch)
            {
                return next;
            }
        }
    }
}

impl SatSolver for MinisatSatSolver {
    fn addClause(&self, clause: &SatClause, removable: bool) -> ClauseId {
        let mut solver = self.d_minisat.borrow_mut();
        let mut minisat_clause: Vec<_> = clause.iter().copied().map(Self::toMinisatLit).collect();
        // The pinned MiniSat leaves its initial clause ID in place except
        // for no-op insertions.
        let mut clause_id = ClauseIdError;
        if !solver.ok() {
            return ClauseIdUndef;
        }
        solver.addClause_(&mut minisat_clause, removable, &mut clause_id);
        clause_id
    }

    fn newVar(&self, isTheoryAtom: bool, canErase: bool) -> SatVariable {
        self.d_minisat.borrow_mut().newVar(
            Some(true),
            Some(true),
            Some(isTheoryAtom),
            Some(canErase),
        ) as SatVariable
    }

    fn trueVar(&self) -> SatVariable {
        self.d_minisat.borrow().trueVar() as SatVariable
    }

    fn falseVar(&self) -> SatVariable {
        self.d_minisat.borrow().falseVar() as SatVariable
    }

    fn solve(&self) -> SatValue {
        self.d_minisat.borrow_mut().budgetOff();
        let result = Self::toSatLiteralValue(self.solveLimited(&[]));
        self.d_minisat.borrow().clearInterrupt();
        result
    }

    /// A zero budget runs without a conflict limit. On return, `resource`
    /// holds the number of conflicts processed in this call.
    fn solve_resource(&self, resource: &mut u64) -> SatValue {
        let conflictsBefore = {
            let mut solver = self.d_minisat.borrow_mut();
            if *resource == 0 {
                solver.budgetOff();
            } else {
                solver.setConfBudget(*resource);
            }
            solver.conflicts()
        };
        let result = Self::toSatLiteralValue(self.solveLimited(&[]));
        let solver = self.d_minisat.borrow();
        solver.clearInterrupt();
        *resource = solver.conflicts() - conflictsBefore;
        result
    }

    fn solve_assumptions(&self, assumptions: &[SatLiteral]) -> SatValue {
        self.d_minisat.borrow_mut().budgetOff();
        let mut d_assumptions = self.d_assumptions.borrow_mut();
        d_assumptions.clear();
        let mut assumps = Vec::with_capacity(assumptions.len());
        for &lit in assumptions {
            assumps.push(Self::toMinisatLit(lit));
            d_assumptions.insert(lit);
        }
        drop(d_assumptions);
        let result = Self::toSatLiteralValue(self.solveLimited(&assumps));
        self.d_minisat.borrow().clearInterrupt();
        result
    }

    fn interrupt(&self) {
        self.asynch_interrupt.store(true, Ordering::Relaxed);
    }

    fn value(&self, l: SatLiteral) -> SatValue {
        let assigns = self
            .assigns
            .upgrade()
            .expect("MiniSat owns the assignments");
        let value = Solver::valueOf(&assigns.borrow(), Self::toMinisatLit(l));
        Self::toSatLiteralValue(value)
    }

    fn modelValue(&self, l: SatLiteral) -> SatValue {
        Self::toSatLiteralValue(self.d_minisat.borrow().modelValue(Self::toMinisatLit(l)))
    }

    fn ok(&self) -> bool {
        self.d_minisat.borrow().ok()
    }

    fn getUnsatAssumptions(&self, unsat_assumptions: &mut Vec<SatLiteral>) {
        let solver = self.d_minisat.borrow();
        let d_assumptions = self.d_assumptions.borrow();
        for &mlit in solver.assumptionConflict() {
            let lit = !Self::toSatLiteral(mlit);
            if d_assumptions.contains(&lit) {
                unsat_assumptions.push(lit);
            }
        }
    }

    fn initialize(&self) {}
}

impl CDCLTSatSolver for MinisatSatSolver {
    fn attachProofManager(&self, ppm: &Rc<PropPfManager>) {
        self.d_minisat.borrow_mut().attachProofManager(ppm);
    }

    /// Incremental interface
    fn getAssertionLevel(&self) -> u32 {
        self.d_minisat.borrow().getAssertionLevel() as u32
    }

    fn push(&self) {
        self.d_minisat.borrow_mut().push();
    }

    fn pop(&self) {
        self.d_minisat.borrow_mut().pop();
    }

    /// With a theory proxy, the trail stays where the last search ended
    /// until this call, as in cvc5.
    fn resetTrail(&self) {
        self.d_minisat.borrow_mut().cancelUntil(0);
        let backtracked = self.d_minisat.borrow_mut().takeBacktrackNotification();
        // the proxy is taken first: a borrow in the `if let` would be held
        // while preregistration calls back into the solver (preferPhase)
        let proxy = self.d_minisat.borrow().theoryProxy();
        if backtracked && let Some(proxy) = proxy {
            proxy.notifyBacktrack();
        }
    }

    fn preferPhase(&self, lit: SatLiteral) {
        let v = lit.getSatVariable();
        self.d_minisat
            .borrow_mut()
            .freezePolarity(Self::toMinisatVar(v), lit.isNegated());
    }

    fn isDecision(&self, decn: SatVariable) -> bool {
        self.d_minisat.borrow().isDecision(Self::toMinisatVar(decn))
    }

    fn isFixed(&self, var: SatVariable) -> bool {
        let var = Self::toMinisatVar(var);
        let solver = self.d_minisat.borrow();
        solver.intro_level(var) == 0 && solver.user_level(var) == 0 && solver.level(var) == Some(0)
    }

    fn getProof(&self) -> Option<Pf> {
        self.d_minisat.borrow().getProof()
    }

    fn initialize_proxy(&self, theoryProxy: &Rc<TheoryProxy>) {
        self.d_minisat.borrow_mut().setTheoryProxy(theoryProxy);
        self.initialize();
    }
}
