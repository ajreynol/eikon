//! Partial port of src/prop/minisat/minisat.{h,cpp}. The adapter exposes
//! search, assumptions, models and phase preferences. Theory callbacks run
//! outside the solver borrow so they can add literals and lemmas.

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
use crate::prop::sat_solver::SatSolver;
use crate::prop::sat_solver_types::{
    SAT_VALUE_FALSE, SAT_VALUE_TRUE, SAT_VALUE_UNKNOWN, SatClause, SatLiteral, SatValue,
    SatVariable,
};
use crate::prop::theory_proxy::TheoryProxy;
use crate::smt::env::Env;
use crate::util::resource_manager::ResourceManager;

pub struct MinisatSatSolver {
    d_minisat: RefCell<SimpSolver>,
    // The decision engine reads live assignments while search borrows d_minisat.
    assigns: Weak<RefCell<Vec<lbool>>>,
    asynch_interrupt: Arc<AtomicBool>,
}

impl Default for MinisatSatSolver {
    fn default() -> Self {
        Self::new()
    }
}

impl MinisatSatSolver {
    pub fn new() -> Self {
        Self::fromSolver(SimpSolver::new(
            Solver::new(),
            MinisatSimpMode::ALL,
            false,
            false,
        ))
    }

    pub fn newIncremental() -> Self {
        Self::fromSolver(SimpSolver::new(
            Solver::withIncremental(true),
            MinisatSimpMode::ALL,
            false,
            false,
        ))
    }

    pub fn newWithEnv(env: &Rc<Env>) -> Self {
        let options = env.getOptions();
        let options = options.borrow();
        // The decision engine needs its literals to survive SAT simplification.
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

    fn fromSolver(solver: SimpSolver) -> Self {
        Self {
            assigns: solver.assignments(),
            asynch_interrupt: solver.interruptFlag(),
            d_minisat: RefCell::new(solver),
        }
    }

    pub fn withResourceManager(mut self, manager: &Rc<ResourceManager>) -> Self {
        self.d_minisat.get_mut().setResourceManager(manager);
        self
    }

    /// The caller owns the decision engine and its CNF stream.
    pub fn setDecisionEngine(&self, engine: Option<&Rc<dyn DecisionEngine>>) {
        self.d_minisat.borrow_mut().setDecisionEngine(engine);
    }

    /// The caller owns the theory proxy and CNF stream.
    pub fn setTheoryProxy(&self, proxy: &Rc<TheoryProxy>) {
        self.d_minisat.borrow_mut().setTheoryProxy(proxy);
    }

    pub fn attachProofManager(&self, ppm: &Rc<PropPfManager>) {
        self.d_minisat.borrow_mut().attachProofManager(ppm);
    }

    pub fn getAssertionLevel(&self) -> u32 {
        self.d_minisat.borrow().getAssertionLevel() as u32
    }

    /// Push the SAT assertion scope. The caller also pushes the user context
    /// used by its CNF stream.
    pub fn push(&self) {
        self.d_minisat.borrow_mut().push();
    }

    /// Pop the SAT assertion scope before the caller pops the CNF user context.
    pub fn pop(&self) {
        self.d_minisat.borrow_mut().pop();
    }

    pub fn getProof(&self) -> Option<Pf> {
        self.d_minisat.borrow().getProof()
    }

    pub(in crate::prop::minisat) fn toMinisatLit(lit: SatLiteral) -> Lit {
        mkLit(Self::toMinisatVar(lit.getSatVariable()), lit.isNegated())
    }

    pub(in crate::prop::minisat) fn toSatLiteral(lit: Lit) -> SatLiteral {
        SatLiteral::new(lit.var() as SatVariable, lit.sign())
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

    pub fn ok(&self) -> bool {
        self.d_minisat.borrow().ok()
    }

    pub fn value(&self, lit: SatLiteral) -> SatValue {
        let assigns = self
            .assigns
            .upgrade()
            .expect("MiniSat owns the assignments");
        let value = Solver::valueOf(&assigns.borrow(), Self::toMinisatLit(lit));
        Self::toSatLiteralValue(value)
    }

    /// Check the Boolean database. Results stay at the SAT backend boundary.
    pub fn solve(&self) -> SatValue {
        self.solveWithAssumptions(&[])
    }

    /// A zero budget runs without a conflict limit. On return, `resource`
    /// holds the number of conflicts processed in this call.
    pub fn solveWithBudget(&self, resource: &mut u64) -> SatValue {
        let before = {
            let mut solver = self.d_minisat.borrow_mut();
            solver.budgetOff();
            if *resource != 0 {
                solver.setConfBudget(*resource);
            }
            solver.conflicts()
        };
        let result = self.solveLimited(&[]);
        let solver = self.d_minisat.borrow();
        solver.clearInterrupt();
        *resource = solver.conflicts() - before;
        Self::toSatLiteralValue(result)
    }

    pub fn solveWithAssumptions(&self, assumptions: &[SatLiteral]) -> SatValue {
        let lits: Vec<_> = assumptions
            .iter()
            .copied()
            .map(Self::toMinisatLit)
            .collect();
        self.d_minisat.borrow_mut().budgetOff();
        let result = self.solveLimited(&lits);
        self.d_minisat.borrow().clearInterrupt();
        Self::toSatLiteralValue(result)
    }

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

    /// Backtrack to the root level. With a theory proxy, the trail stays
    /// where the last search ended until this call, as in cvc5.
    pub fn resetTrail(&self) {
        self.d_minisat.borrow_mut().cancelUntil(0);
        let backtracked = self.d_minisat.borrow_mut().takeBacktrackNotification();
        if backtracked && let Some(proxy) = self.d_minisat.borrow().theoryProxy() {
            proxy.notifyBacktrack();
        }
    }

    pub fn interrupt(&self) {
        self.asynch_interrupt.store(true, Ordering::Relaxed);
    }

    pub fn getUnsatAssumptions(&self) -> Vec<SatLiteral> {
        self.d_minisat
            .borrow()
            .assumptionConflict()
            .iter()
            .map(|&p| Self::toSatLiteral(!p))
            .collect()
    }

    pub fn modelValue(&self, lit: SatLiteral) -> SatValue {
        Self::toSatLiteralValue(self.d_minisat.borrow().modelValue(Self::toMinisatLit(lit)))
    }

    pub fn preferPhase(&self, lit: SatLiteral) {
        let lit = Self::toMinisatLit(lit);
        self.d_minisat
            .borrow_mut()
            .freezePolarity(lit.var(), lit.sign());
    }

    pub fn isFixed(&self, var: SatVariable) -> bool {
        let var = Self::toMinisatVar(var);
        let solver = self.d_minisat.borrow();
        solver.intro_level(var) == 0 && solver.user_level(var) == 0 && solver.level(var) == Some(0)
    }

    fn toSatLiteralValue(value: lbool) -> SatValue {
        if value == l_True {
            SAT_VALUE_TRUE
        } else if value == l_Undef {
            SAT_VALUE_UNKNOWN
        } else {
            SAT_VALUE_FALSE
        }
    }
}

impl SatSolver for MinisatSatSolver {
    fn addClause(&self, clause: &SatClause, removable: bool) -> ClauseId {
        let mut solver = self.d_minisat.borrow_mut();
        if !solver.ok() {
            return ClauseIdUndef;
        }
        let mut lits: Vec<_> = clause.iter().copied().map(Self::toMinisatLit).collect();
        // The pinned MiniSat leaves its initial clause ID in place except
        // for no-op insertions.
        let mut id = ClauseIdError;
        solver.addClause_(&mut lits, removable, &mut id);
        id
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

    fn value(&self, lit: SatLiteral) -> SatValue {
        Self::value(self, lit)
    }
}
