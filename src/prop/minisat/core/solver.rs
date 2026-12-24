//! Partial port of src/prop/minisat/core/Solver.{h,cc}: clause insertion,
//! watched propagation, conflict learning, CDCL(T) search with theory checks,
//! propagations and lemmas, user scopes, and the calls to the SAT proof
//! manager (src/prop/minisat/sat_proof_manager.rs). The notification of
//! learned clauses to plugins is left out
//! (docs/porting.md, "User plugins are not supported"). (The zero-level learner asks
//! the search to stop only for a deep restart, which safe mode leaves out.)
//! A unit clause added outside search propagates only on
//! the clauses: cvc5 calls `propagate(CHECK_WITHOUT_THEORY)`, which first adds
//! the lemmas a stopped search left queued. eikon adds those at the next
//! search, so the two differ only after an interrupted check.
//! `garbageCollect` is virtual in cvc5, and the SimpSolver
//! (src/prop/minisat/simp/simp_solver.rs) that cvc5 makes overrides it. A
//! solver cannot reach the SimpSolver that holds it, so where cvc5's search
//! calls it, search() returns `SearchStep::GarbageCollect` and its caller
//! collects the garbage, as for the other callbacks (docs/porting.md,
//! "MiniSat clause storage"). The decision counter `dec_vars`, which only the
//! progress table reads, is not ported.

// Copyright (c) 2003-2006, Niklas Een, Niklas Sorensson
// Copyright (c) 2007-2010, Niklas Sorensson
// MIT license, see licenses/minisat-LICENSE.

use std::cell::RefCell;
use std::rc::{Rc, Weak};
use std::sync::{
    Arc,
    atomic::{AtomicBool, Ordering},
};

use crate::Assert;
use crate::context::context::Context;
use crate::decision::decision_engine::DecisionEngine;
use crate::options::smt_options::ProofMode;
use crate::proof::clause_id::{ClauseId, ClauseIdUndef};
use crate::proof::proof_node::Pf;
use crate::prop::minisat::core::solver_types::{
    CRef, CRef_Lazy, CRef_Undef, Clause, ClauseAllocator, Lit, OccLists, Var, l_False, l_True,
    l_Undef, lbool, lit_Undef, mkLit,
};
use crate::prop::minisat::minisat::MinisatSatSolver;
use crate::prop::minisat::mtl::alg::remove;
use crate::prop::minisat::mtl::heap::Heap;
use crate::prop::minisat::mtl::sort::sort;
use crate::prop::minisat::sat_proof_manager::SatProofManager;
use crate::prop::prop_proof_manager::PropPfManager;
use crate::prop::sat_solver_types::{SatClause, SatLiteral, undefSatLiteral};
use crate::prop::theory_proxy::TheoryProxy;
use crate::smt::env::Env;
use crate::theory::theory::Effort;
use crate::util::resource_manager::{Resource, ResourceManager};

struct VarData {
    d_reason: CRef,
    d_level: Option<usize>,
    d_user_level: i32,
    d_intro_level: i32,
    d_trail_index: usize,
}

impl VarData {
    fn unassigned(d_intro_level: i32) -> Self {
        Self {
            d_reason: CRef_Undef,
            d_level: None,
            d_user_level: 0,
            d_intro_level,
            d_trail_index: 0,
        }
    }
}

struct UserScope {
    nvars: usize,
    ok: bool,
}

struct Polarity {
    sign: bool,
    frozen: bool,
}

struct Lemma {
    lits: Vec<Lit>,
    removable: bool,
    level: i32,
}

#[derive(Clone, Copy)]
pub(in crate::prop::minisat) struct Watcher {
    cref: CRef,
    blocker: Lit,
}

impl PartialEq for Watcher {
    fn eq(&self, w: &Self) -> bool {
        self.cref == w.cref
    }
}

struct LearntSizeLimit {
    max_learnts: f64,
    adjust_period: f64,
    conflicts_left: usize,
}

impl LearntSizeLimit {
    fn new(n_clauses: usize) -> Self {
        Self {
            max_learnts: n_clauses as f64,
            adjust_period: 100.0,
            conflicts_left: 100,
        }
    }

    fn conflict(&mut self) {
        self.conflicts_left -= 1;
        if self.conflicts_left == 0 {
            self.adjust_period *= 1.5;
            self.conflicts_left = self.adjust_period as usize;
            self.max_learnts *= 1.5;
        }
    }
}

/// The kind of check propagate() makes, as in cvc5.
#[derive(Clone, Copy, PartialEq, Eq)]
enum TheoryCheckType {
    // Quick check, but don't perform theory reasoning
    CHECK_WITHOUT_THEORY,
    // Check and perform theory reasoning
    CHECK_WITH_THEORY,
    // The SAT abstraction of the problem is satisfiable, perform a full theory
    // check
    CHECK_FINAL,
}

/// Where search() continues after the adapter has run a theory callback.
/// Each callback of cvc5's search(), propagate() and updateLemmas() that can
/// reach back into the SAT solver ends a call of advanceSearch; the next call
/// continues with the statement that follows it in cvc5.
#[derive(Clone, Copy)]
enum Resume {
    /// search() calls propagate(check_type).
    Propagate,
    /// propagate() adds the lemmas left behind.
    LeftLemmas,
    /// propagate(CHECK_FINAL), after the full effort check.
    FullCheck,
    /// propagate(CHECK_FINAL) adds the lemmas of the full effort check.
    FullCheckLemmas,
    /// The loop of propagate(), at Boolean propagation.
    PropagateBool,
    /// The loop of propagate(), after a standard effort check.
    StandardCheck,
    /// The loop of propagate() adds the lemmas of a standard effort check.
    StandardCheckLemmas,
    /// The loop of propagate() adds lemmas despite a conflict.
    ConflictLemmas { confl: CRef, oldLevel: usize },
    /// search() has backtracked to where its learned clause asserts.
    Learn { max_level: i32 },
    /// search() has backtracked for a restart.
    Restart,
    /// search() has notified the theories of the restart.
    Restarted,
    /// simplify() has had its garbage collected.
    Simplified,
    /// reduceDB() has had its garbage collected.
    Reduced,
    /// search() waits for the branch literal of pickBranchLit().
    Decide,
}

/// The locals of cvc5's solve_() and search(), and the member `recheck`,
/// kept across the theory callbacks of one search.
pub(in crate::prop::minisat) struct SearchState {
    limit: LearntSizeLimit,
    restart: usize,
    conflicts: usize,
    learnt_clause: Vec<Lit>,
    check_type: TheoryCheckType,
    recheck: bool,
    resume: Resume,
}

/// The progress of one call of cvc5's updateLemmas(), kept across the
/// backtrack notifications of its loop.
struct LemmaUpdate {
    i: usize,
    backtrackLevel: usize,
    conflict: CRef,
}

/// What advanceSearch() asks of the adapter: a theory callback, a branch
/// literal, or nothing more.
pub(in crate::prop::minisat) enum SearchStep {
    /// pickBranchLit(); give the literal to branch().
    Decision,
    /// theoryCheck(effort).
    TheoryCheck(Effort),
    /// notifyBacktrack(), which cvc5 calls from cancelUntil().
    Backtrack,
    /// notifyRestart().
    Restart,
    /// garbageCollect(), which is virtual in cvc5: the caller that holds
    /// the solver collects the garbage, as SimpSolver::garbageCollect or as
    /// the solver's own.
    GarbageCollect,
    Done(lbool),
}

/// The Boolean part of MiniSat. A conflict is local to the current decision
/// trail unless it occurs while adding clauses at the root.
pub struct Solver {
    /// cvc5's `EnvObj` base: empty for the solvers that unit tests make
    /// without an environment.
    d_env: Weak<Env>,
    pub(in crate::prop::minisat) ok: bool,
    incremental: bool,
    d_context: Weak<Context>,
    d_decisionEngine: Option<Weak<dyn DecisionEngine>>,
    d_proxy: Weak<TheoryProxy>,
    /// The proof manager, if proofs are enabled. It is in an `Rc` because the
    /// PropPfManager points at it too.
    d_pfManager: Option<Rc<SatProofManager>>,
    notify_backtrack: bool,
    minisat_busy: bool,
    lemmas: Vec<Lemma>,
    lemma_update: Option<LemmaUpdate>,
    user_scopes: Vec<UserScope>,
    pub(in crate::prop::minisat) clauses_persistent: Vec<CRef>,
    clauses_removable: Vec<CRef>,
    cla_inc: f64,
    activity: Vec<f64>,
    var_inc: f64,
    pub(in crate::prop::minisat) watches: OccLists<Watcher>,
    assigns: Rc<RefCell<Vec<lbool>>>,
    polarity: Vec<Polarity>,
    decision: Vec<bool>,
    pub(in crate::prop::minisat) trail: Vec<Lit>,
    trail_lim: Vec<usize>,
    vardata: Vec<VarData>,
    theory: Vec<bool>,
    qhead: usize,
    simpDB_assigns: Option<usize>,
    simpDB_props: usize,
    order_heap: Heap,
    pub(in crate::prop::minisat) ca: ClauseAllocator,
    seen: Vec<bool>,
    analyze_stack: Vec<Lit>,
    analyze_toclear: Vec<Lit>,
    pub(in crate::prop::minisat) model: Vec<lbool>,
    d_conflict: Vec<Lit>,
    conflicts: u64,
    propagations: u64,
    conflict_budget: Option<u64>,
    propagation_budget: Option<u64>,
    pub(in crate::prop::minisat) asynch_interrupt: Arc<AtomicBool>,
    resources: Weak<ResourceManager>,
}

impl Default for Solver {
    fn default() -> Self {
        Self::new()
    }
}

impl Solver {
    pub fn new() -> Self {
        Self::withIncremental(false)
    }

    pub fn withIncremental(incremental: bool) -> Self {
        Self::newInternal(incremental, Weak::new())
    }

    pub fn withContext(incremental: bool, context: &Context) -> Self {
        Self::newInternal(incremental, Rc::downgrade(&context.this()))
    }

    /// The solver cvc5 makes: its SAT context and options come from `env`.
    pub fn withEnv(incremental: bool, env: &Rc<Env>) -> Self {
        let mut solver = Self::withContext(incremental, &env.getContext());
        solver.d_env = Rc::downgrade(env);
        solver
    }

    fn newInternal(incremental: bool, d_context: Weak<Context>) -> Self {
        let mut solver = Self {
            d_env: Weak::new(),
            ok: true,
            incremental,
            d_context,
            d_decisionEngine: None,
            d_proxy: Weak::new(),
            d_pfManager: None,
            notify_backtrack: false,
            minisat_busy: false,
            lemmas: Vec::new(),
            lemma_update: None,
            user_scopes: Vec::new(),
            clauses_persistent: Vec::new(),
            clauses_removable: Vec::new(),
            cla_inc: 1.0,
            activity: Vec::new(),
            var_inc: 1.0,
            watches: OccLists::default(),
            assigns: Rc::default(),
            polarity: Vec::new(),
            decision: Vec::new(),
            trail: Vec::new(),
            trail_lim: Vec::new(),
            vardata: Vec::new(),
            theory: Vec::new(),
            qhead: 0,
            simpDB_assigns: None,
            simpDB_props: 0,
            order_heap: Heap::default(),
            ca: ClauseAllocator::default(),
            seen: Vec::new(),
            analyze_stack: Vec::new(),
            analyze_toclear: Vec::new(),
            model: Vec::new(),
            d_conflict: Vec::new(),
            conflicts: 0,
            propagations: 0,
            conflict_budget: None,
            propagation_budget: None,
            asynch_interrupt: Arc::default(),
            resources: Weak::new(),
        };
        let varTrue = solver.newVar(Some(true), Some(false), Some(false));
        let varFalse = solver.newVar(Some(false), Some(false), Some(false));
        solver.uncheckedEnqueue(mkLit(varTrue, false), CRef_Undef);
        solver.uncheckedEnqueue(mkLit(varFalse, true), CRef_Undef);
        solver
    }

    pub(in crate::prop::minisat) fn setResourceManager(&mut self, manager: &Rc<ResourceManager>) {
        self.resources = Rc::downgrade(manager);
    }

    pub fn attachProofManager(&mut self, ppm: &Rc<PropPfManager>) {
        Assert!(self.d_pfManager.is_none());
        let env = self
            .d_env
            .upgrade()
            .expect("SAT proofs require the solver's environment");
        let cnfStream = self
            .theoryProxy()
            .expect("SAT proofs require the theory proxy")
            .getCnfStream();
        self.d_pfManager = Some(SatProofManager::new(&env, &cnfStream, ppm));
    }

    pub(in crate::prop::minisat) fn setDecisionEngine(
        &mut self,
        engine: Option<&Rc<dyn DecisionEngine>>,
    ) {
        if let Some(engine) = engine {
            let context = engine.envObj().env().getContext();
            assert!(
                self.d_context.ptr_eq(&Rc::downgrade(&context)),
                "MiniSat and the decision engine must share the SAT context"
            );
        }
        assert!(
            !self.theory.contains(&true),
            "cannot detach the proxy with live theory atoms"
        );
        self.d_proxy = Weak::new();
        self.d_decisionEngine = engine.map(Rc::downgrade);
    }

    /// cvc5 gives the proxy to the constructor, before the proxy has its
    /// decision engine. With a proxy, decisions come from it, and the proxy
    /// presolves its decision engine.
    pub(in crate::prop::minisat) fn setTheoryProxy(&mut self, proxy: &Rc<TheoryProxy>) {
        let proxyLink = Rc::downgrade(proxy);
        if self.d_proxy.ptr_eq(&proxyLink) {
            return;
        }
        self.setDecisionEngine(None);
        self.d_proxy = proxyLink;
    }

    pub(in crate::prop::minisat) fn theoryProxy(&self) -> Option<Rc<TheoryProxy>> {
        self.d_proxy.upgrade()
    }

    pub(in crate::prop::minisat) fn assignments(&self) -> Weak<RefCell<Vec<lbool>>> {
        Rc::downgrade(&self.assigns)
    }

    pub(in crate::prop::minisat) fn interruptFlag(&self) -> Arc<AtomicBool> {
        Arc::clone(&self.asynch_interrupt)
    }

    /// cvc5's defaults: positive polarity, a decision variable, and no
    /// theory atom.
    pub fn newVar(
        &mut self,
        sign: Option<bool>,
        dvar: Option<bool>,
        isTheoryAtom: Option<bool>,
    ) -> Var {
        let sign = sign.unwrap_or(true);
        let dvar = dvar.unwrap_or(true);
        let isTheoryAtom = isTheoryAtom.unwrap_or(false);
        assert!(
            !isTheoryAtom || self.theoryProxy().is_some(),
            "theory atoms require the MiniSat theory proxy"
        );
        let v =
            Var::try_from(self.assigns.borrow().len()).expect("MiniSat variable index fits in Var");
        assert!(v <= Var::MAX / 2, "MiniSat literal space exhausted");
        if !self.minisat_busy {
            self.model.clear();
            self.d_conflict.clear();
        }
        self.watches.init(Self::watchIndex(mkLit(v, true)));
        self.assigns.borrow_mut().push(l_Undef);
        self.vardata
            .push(VarData::unassigned(self.getAssertionLevel()));
        self.theory.push(isTheoryAtom);
        Assert!(v as usize == self.activity.len());
        self.activity.push(0.0);
        self.seen.push(false);
        self.polarity.push(Polarity {
            sign,
            frozen: false,
        });
        self.decision.push(false);
        self.setDecisionVar(v, dvar);
        v
    }

    pub fn trueVar(&self) -> Var {
        0
    }

    pub fn falseVar(&self) -> Var {
        1
    }

    /// Declare if a variable should be eligible for selection in the
    /// decision heuristic.
    pub(in crate::prop::minisat) fn setDecisionVar(&mut self, v: Var, b: bool) {
        self.decision[v as usize] = b;
        self.insertVarOrder(v as usize);
    }

    pub fn freezePolarity(&mut self, v: Var, sign: bool) {
        self.polarity[v as usize] = Polarity { sign, frozen: true };
    }

    pub fn addClause(&mut self, lits: &[Lit], id: &mut ClauseId) -> bool {
        self.addClause_(&mut lits.to_vec(), false, id)
    }

    pub(in crate::prop::minisat) fn addClause_(
        &mut self,
        ps: &mut Vec<Lit>,
        removable: bool,
        id: &mut ClauseId,
    ) -> bool {
        if !self.ok {
            return false;
        }
        assert!(
            self.minisat_busy || self.decisionLevel() == 0,
            "clauses are added at the root outside search"
        );
        ps.sort_unstable();
        let mut previous = lit_Undef;
        let mut kept = 0;
        let mut false_literals = 0;
        let assertionLevelOnly = self.assertionLevelOnly();
        let mut clause_level = if removable && !assertionLevelOnly {
            0
        } else {
            self.getAssertionLevel()
        };
        for i in 0..ps.len() {
            let p = ps[i];
            let value = self.value(p);
            let data = &self.vardata[p.var() as usize];
            clause_level = if assertionLevelOnly {
                self.getAssertionLevel()
            } else {
                clause_level.max(data.d_intro_level)
            };
            let fixed = data.d_level == Some(0) && data.d_user_level == 0;
            if p == !previous || (value == l_True && fixed) {
                *id = ClauseIdUndef;
                return true;
            }
            if p == previous {
                continue;
            }
            // If a literal is false at 0 level (both sat and user level) we
            // also ignore it, unless we are tracking the SAT solver's
            // reasoning
            if value == l_False {
                if !self.produceUnsatCores() && !self.needProof() && fixed {
                    continue;
                }
                // If we decide to keep it, we count it into the false
                // literals
                false_literals += 1;
            }
            ps[kept] = p;
            kept += 1;
            previous = p;
        }
        ps.truncate(kept);
        if self.minisat_busy {
            // The level cvc5's updateLemmas gives the lemma: the highest
            // level at which one of its variables was introduced. It does
            // not change until the lemma is added.
            let level = if assertionLevelOnly {
                self.getAssertionLevel()
            } else {
                ps.iter()
                    .map(|p| self.intro_level(p.var()))
                    .max()
                    .unwrap_or(0)
            };
            self.lemmas.push(Lemma {
                lits: ps.clone(),
                removable,
                level,
            });
            return true;
        }
        self.model.clear();
        self.d_conflict.clear();
        // If all false, we're in conflict
        if ps.len() == false_literals {
            if self.produceUnsatCores() || self.needProof() {
                // Take care of false units here; otherwise, we need to
                // construct the clause below to give to the proof manager as
                // the final conflict.
                if false_literals == 1 {
                    if self.needProof() {
                        self.pfManager().finalizeProof_lit(self, ps[0], Some(true));
                    }
                    self.ok = false;
                    return false;
                }
            } else {
                self.ok = false;
                return false;
            }
        }

        let cr = if ps.len() > 1 {
            sort(ps, &|x, y| self.lemmaLt(x, y));
            let cr = self.ca.alloc(clause_level, ps, false);
            self.clauses_persistent.push(cr);
            self.attachClause(cr);
            if self.needProof() && clause_level < self.getAssertionLevel() {
                let mut satClause = SatClause::default();
                MinisatSatSolver::toSatClause(&self.ca[cr], &mut satClause);
                self.pfManager()
                    .notifyClauseInsertedAtLevel(&satClause, clause_level as u32);
            }
            if (self.produceUnsatCores() || self.needProof()) && ps.len() == false_literals {
                if self.needProof() {
                    self.pfManager().finalizeProof_clause(self, cr, Some(true));
                }
                self.ok = false;
                return false;
            }
            cr
        } else {
            CRef_Undef
        };
        if ps.len() == false_literals + 1 && self.value(ps[0]) == l_Undef {
            self.uncheckedEnqueue(ps[0], cr);
            if ps.len() == 1 && self.needProof() {
                // We need to do this so that the closedness check, if being
                // done, goes through when we have unit assumptions whose
                // literal has already been registered, as the ProofCnfStream
                // will not register them and as they are not the result of
                // propagation will be left hanging in assumptions accumulator
                self.pfManager().registerSatLitAssumption(ps[0]);
            }
            let confl = self.propagateBool();
            self.ok = confl == CRef_Undef;
            if !self.ok && self.needProof() {
                if self.ca[confl].size() == 1 {
                    let lit = self.ca[confl][0];
                    self.pfManager().finalizeProof_lit(self, lit, None);
                } else {
                    self.pfManager().finalizeProof_clause(self, confl, None);
                }
            }
        }
        self.ok
    }

    fn lemmaLt(&self, x: Lit, y: Lit) -> bool {
        let x_value = self.value(x);
        let y_value = self.value(y);
        if x_value == l_Undef {
            return y_value != l_Undef || x < y;
        }
        if y_value == l_Undef {
            return false;
        }
        if x_value == y_value {
            return self.vardata[x.var() as usize].d_trail_index
                > self.vardata[y.var() as usize].d_trail_index;
        }
        x_value == l_True
    }

    pub(in crate::prop::minisat) fn attachClause(&mut self, cr: CRef) {
        let c = &self.ca[cr];
        self.watches[Self::watchIndex(!c[0])].push(Watcher {
            cref: cr,
            blocker: c[1],
        });
        self.watches[Self::watchIndex(!c[1])].push(Watcher {
            cref: cr,
            blocker: c[0],
        });
    }

    pub(in crate::prop::minisat) fn detachClause(&mut self, cr: CRef, strict: Option<bool>) {
        let c = &self.ca[cr];
        Assert!(c.size() > 1);
        let (first, second) = (Self::watchIndex(!c[0]), Self::watchIndex(!c[1]));
        if strict.unwrap_or(false) {
            let (w0, w1) = (
                Watcher {
                    cref: cr,
                    blocker: c[1],
                },
                Watcher {
                    cref: cr,
                    blocker: c[0],
                },
            );
            remove(&mut self.watches[first], &w0);
            remove(&mut self.watches[second], &w1);
        } else {
            // Lazy detaching: (NOTE! Must clean all watcher lists before
            // garbage collecting this clause)
            self.watches.smudge(first);
            self.watches.smudge(second);
        }
    }

    pub(in crate::prop::minisat) fn removeClause(&mut self, cr: CRef) {
        self.detachClause(cr, None);
        let first = self.ca[cr][0];
        if self.locked(cr) {
            // a locked clause c is one whose first literal c[0] is true and
            // is propagated by c itself, i.e. vardata[var(c[0])].d_reason ==
            // c. Because of this if we need to justify the propagation of
            // c[0], via Solver::reason, if it appears in a resolution chain
            // built lazily we will be unable to do so after the step below.
            // Thus we eagerly justify this propagation here.
            if self.needProof() {
                let pm = self.pfManager();
                pm.startResChain(&self.ca[cr]);
                for i in 1..self.ca[cr].size() {
                    pm.addResolutionStep(self.ca[cr][i], None);
                }
                // The propagated literal c[0] remains valid at its own user
                // level, which may be below the current user level (e.g. it
                // is a level-zero propagation but the clause is being removed
                // during a push). We pass this level so that the eagerly
                // computed proof is saved and restored across backtracking,
                // rather than being lost when the user context is popped.
                // Otherwise the propagation, which stays asserted, would be
                // left as an unjustified free assumption in the final proof.
                let userLevel = self.vardata[first.var() as usize].d_user_level;
                pm.endResChain(self, first, Some((userLevel + 1) as u32));
            }
            self.vardata[first.var() as usize].d_reason = CRef_Undef;
        }
        self.ca[cr].setMark(1);
        self.ca.free(cr);
    }

    /// Restore assignments through `level`. Watches remain valid when
    /// assigned literals become unassigned.
    pub fn cancelUntil(&mut self, level: usize) {
        if level >= self.decisionLevel() {
            return;
        }
        if let Some(context) = self.d_context.upgrade() {
            for _ in level..self.decisionLevel() {
                context.pop();
            }
        }
        let limit = self.trail_lim[level];
        while self.trail.len() > limit {
            self.undoAssignment(false);
        }
        self.qhead = limit;
        self.trail_lim.truncate(level);
        self.notify_backtrack = self.theoryProxy().is_some();
    }

    /// Remove the last assignment of the trail. As in cvc5, backtracking
    /// (`cancelUntil`) clears only the assignment and the trail index, and
    /// keeps the variable's reason and levels: the SAT proof manager reads
    /// the reasons of the literals that conflict analysis removed as
    /// redundant after the solver has backtracked over them (`endResChain`
    /// runs after `cancelUntil`, in `search`), and of literals that it
    /// explains while finalizing the proof. A user `pop` resets the
    /// variable's data, as cvc5's `pop` does.
    fn undoAssignment(&mut self, resetVarData: bool) {
        let p = self
            .trail
            .pop()
            .expect("assigned literal above the backtrack level");
        let x = p.var() as usize;
        self.assigns.borrow_mut()[x] = l_Undef;
        if resetVarData {
            self.vardata[x] = VarData::unassigned(self.vardata[x].d_intro_level);
        } else {
            // cvc5's -1
            self.vardata[x].d_trail_index = usize::MAX;
        }
        // Full phase saving keeps the last polarity of unfrozen variables.
        if !self.polarity[x].frozen {
            self.polarity[x].sign = p.sign();
        }
        self.insertVarOrder(x);
    }

    /// Ask the decision engine before using MiniSat's activity order. The
    /// caller enqueues the result at a new decision level.
    pub fn pickBranchLit(&mut self) -> Lit {
        if let Some(engine) = self.d_decisionEngine.as_ref().and_then(Weak::upgrade) {
            loop {
                let mut stopSearch = false;
                let lit = engine.getNext(&mut stopSearch);
                if let Some(next) = self.resolveDecisionRequest(lit, false, stopSearch) {
                    return next;
                }
            }
        }
        self.spendResource(Resource::DecisionStep);
        self.pickBranchLitFromHeap()
    }

    /// None means the requested variable already has an assignment.
    pub(in crate::prop::minisat) fn resolveDecisionRequest(
        &mut self,
        lit: SatLiteral,
        requirePhase: bool,
        stopSearch: bool,
    ) -> Option<Lit> {
        if stopSearch {
            // With a theory proxy the decision engine ends the search, as in
            // cvc5, even if clauses it was not given are unsatisfied. The
            // standalone backend's client may have added clauses unknown to
            // the strategy, so it stops once they are satisfied.
            return Some(if self.theoryProxy().is_some() || self.clausesSatisfied() {
                lit_Undef
            } else {
                self.pickBranchLitFromHeap()
            });
        }
        if lit == undefSatLiteral {
            return Some(self.pickBranchLitFromHeap());
        }
        let lit = MinisatSatSolver::toMinisatLit(lit);
        if self.value(lit) != l_Undef {
            return None;
        }
        let phase = &self.polarity[lit.var() as usize];
        Some(if !requirePhase && phase.frozen {
            mkLit(lit.var(), phase.sign)
        } else {
            lit
        })
    }

    fn pickBranchLitFromHeap(&mut self) -> Lit {
        // Random decisions and random polarities are disabled in safe mode.
        let assigns = self.assigns.borrow();
        while !self.order_heap.empty() {
            let next = self
                .order_heap
                .removeMin(|a, b| self.activity[a] > self.activity[b]);
            if assigns.get(next) == Some(&l_Undef) && self.decision[next] {
                return mkLit(next as Var, self.polarity[next].sign);
            }
        }
        lit_Undef
    }

    /// Resolve the conflict back through the trail to the first unique
    /// implication point. The complement of that assignment asserts the
    /// learned clause after backtracking to its second-highest decision level.
    fn analyze(&mut self, mut confl: CRef, out_learnt: &mut Vec<Lit>) -> (usize, i32) {
        out_learnt.clear();
        out_learnt.push(lit_Undef);
        let mut pathC = 0;
        let mut index = self.trail.len();
        let mut skip = 0;
        let mut max_resolution_level = 0;
        if self.needProof() {
            self.pfManager().startResChain(&self.ca[confl]);
        }
        loop {
            max_resolution_level = max_resolution_level.max(self.ca[confl].level());
            if self.ca[confl].removable() {
                self.claBumpActivity(confl);
            }
            for j in skip..self.ca[confl].size() {
                let q = self.ca[confl][j];
                let var = q.var();
                let x = var as usize;
                let level = self.level(var).expect("conflict literal is assigned");
                if self.seen[x] {
                    continue;
                }
                if level == 0 {
                    // We could be resolving a literal propagated by a
                    // clause/theory using information from a higher level
                    max_resolution_level = max_resolution_level.max(self.vardata[x].d_user_level);
                    if self.needProof() {
                        self.pfManager().addResolutionStep(q, None);
                    }
                } else {
                    self.varBumpActivity(x);
                    self.seen[x] = true;
                    if level >= self.decisionLevel() {
                        pathC += 1;
                    } else {
                        out_learnt.push(q);
                    }
                }
            }

            let p = loop {
                index -= 1;
                let p = self.trail[index];
                if self.seen[p.var() as usize] {
                    break p;
                }
            };
            // As in cvc5, the reason is resolved before the test, so a theory
            // explains the first unique implication point too.
            confl = self.resolveReason(p.var());
            self.seen[p.var() as usize] = false;
            pathC -= 1;
            if pathC == 0 {
                out_learnt[0] = !p;
                break;
            }
            if confl != CRef_Undef && self.needProof() {
                self.pfManager()
                    .addResolutionStep_clause(&self.ca[confl], p);
            }
            // A reason has its propagated literal at index zero.
            skip = 1;
        }

        self.analyze_toclear.clear();
        self.analyze_toclear.extend_from_slice(out_learnt);
        let abstract_levels = out_learnt[1..]
            .iter()
            .fold(0, |mask, p| mask | self.abstractLevel(p.var()));
        let mut kept = 1;
        for i in 1..out_learnt.len() {
            let p = out_learnt[i];
            if self.resolveReason(p.var()) == CRef_Undef || !self.litRedundant(p, abstract_levels) {
                out_learnt[kept] = p;
                kept += 1;
            } else {
                if self.needProof() {
                    self.pfManager().addResolutionStep(p, Some(true));
                }
                // Literal is redundant, to be safe, mark the level as current
                // assertion level
                max_resolution_level =
                    max_resolution_level.max(self.vardata[p.var() as usize].d_user_level);
            }
        }
        out_learnt.truncate(kept);

        let mut backtrack_level = 0;
        if out_learnt.len() > 1 {
            let mut max_i = 1;
            for k in 2..out_learnt.len() {
                if self.level(out_learnt[k].var()) > self.level(out_learnt[max_i].var()) {
                    max_i = k;
                }
            }
            out_learnt.swap(1, max_i);
            backtrack_level = self
                .level(out_learnt[1].var())
                .expect("learned literal is assigned");
        }

        for p in self.analyze_toclear.drain(..) {
            self.seen[p.var() as usize] = false;
        }
        (backtrack_level, max_resolution_level)
    }

    fn litRedundant(&mut self, p: Lit, abstract_levels: u32) -> bool {
        self.analyze_stack.clear();
        self.analyze_stack.push(p);
        let top = self.analyze_toclear.len();
        while let Some(p) = self.analyze_stack.pop() {
            let c_reason = self.resolveReason(p.var());
            // As in cvc5, each literal's reason is resolved when it is
            // scanned, before the level test, so the theory explains the
            // literals of a reason clause in order.
            for i in 1..self.ca[c_reason].size() {
                let p2 = self.ca[c_reason][i];
                let v = p2.var();
                if !self.seen[v as usize] && self.level(v).expect("reason literal is assigned") > 0
                {
                    if self.resolveReason(v) != CRef_Undef
                        && self.abstractLevel(v) & abstract_levels != 0
                    {
                        self.seen[v as usize] = true;
                        self.analyze_stack.push(p2);
                        self.analyze_toclear.push(p2);
                    } else {
                        for q in self.analyze_toclear.drain(top..) {
                            self.seen[q.var() as usize] = false;
                        }
                        return false;
                    }
                }
            }
        }
        true
    }

    /// Recover the complements of the assumptions responsible for an
    /// assumption literal becoming false.
    fn analyzeFinal(&mut self, p: Lit) {
        self.d_conflict.clear();
        self.d_conflict.push(p);
        let Some(&root) = self.trail_lim.first() else {
            return;
        };

        self.seen[p.var() as usize] = true;
        for index in (root..self.trail.len()).rev() {
            let lit = self.trail[index];
            let x = lit.var() as usize;
            if !self.seen[x] {
                continue;
            }
            let reason = self.resolveReason(lit.var());
            if reason == CRef_Undef {
                self.d_conflict.push(!lit);
            } else {
                for &q in &self.ca[reason][1..] {
                    if self.level(q.var()).is_some_and(|level| level > 0) {
                        self.seen[q.var() as usize] = true;
                    }
                }
            }
            self.seen[x] = false;
        }
        self.seen[p.var() as usize] = false;
    }

    fn uncheckedEnqueue(&mut self, p: Lit, from: CRef) {
        Assert!(self.value(p) == l_Undef);
        let x = p.var() as usize;
        self.assigns.borrow_mut()[x] = lbool::from(!p.sign());
        self.vardata[x] = VarData {
            d_reason: from,
            d_level: Some(self.decisionLevel()),
            d_user_level: self.getAssertionLevel(),
            d_intro_level: self.vardata[x].d_intro_level,
            d_trail_index: self.trail.len(),
        };
        self.trail.push(p);
        if self.theory[x] {
            self.theoryProxy()
                .expect("the theory proxy must outlive its SAT literals")
                .enqueueTheoryLiteral(&MinisatSatSolver::toSatLiteral(p));
        }
    }

    /// cvc5's propagate(check_type): add the lemmas left behind, then make
    /// a full effort check, or propagate Boolean and theory consequences until
    /// nothing new is asserted. `Err` asks the adapter for a callback, after
    /// which the next call continues where this one stopped. The standalone
    /// backend, which has no theory proxy, makes no theory check.
    fn propagate(&mut self, state: &mut SearchState) -> Result<CRef, SearchStep> {
        loop {
            // confl at the condition of the loop of propagate()
            let confl = match state.resume {
                Resume::Propagate => {
                    state.recheck = false;
                    if !self.lemmas.is_empty() {
                        state.resume = Resume::LeftLemmas;
                    } else {
                        Self::checkOrPropagate(state)?;
                    }
                    continue;
                }
                Resume::LeftLemmas => {
                    let confl = self.updateLemmas().ok_or(SearchStep::Backtrack)?;
                    if confl != CRef_Undef {
                        return Ok(confl);
                    }
                    Self::checkOrPropagate(state)?;
                    continue;
                }
                Resume::FullCheck => {
                    // Pick up the theory propagated literals (there could be
                    // some, if new lemmas are added)
                    self.propagateTheory();
                    if !self.lemmas.is_empty() {
                        state.recheck = true;
                        state.resume = Resume::FullCheckLemmas;
                        continue;
                    }
                    state.recheck = self
                        .theoryProxy()
                        .expect("theory checks require the theory proxy")
                        .theoryNeedCheck();
                    return Ok(CRef_Undef);
                }
                Resume::FullCheckLemmas => {
                    return self.updateLemmas().ok_or(SearchStep::Backtrack);
                }
                Resume::PropagateBool => {
                    let confl = self.propagateBool();
                    if confl == CRef_Undef
                        && state.check_type != TheoryCheckType::CHECK_WITHOUT_THEORY
                        && self.theoryProxy().is_some()
                    {
                        state.resume = Resume::StandardCheck;
                        return Err(SearchStep::TheoryCheck(Effort::EFFORT_STANDARD));
                    }
                    // Even though in conflict, we still need to discharge the lemmas
                    if !self.lemmas.is_empty() {
                        state.resume = Resume::ConflictLemmas {
                            confl,
                            oldLevel: self.decisionLevel(),
                        };
                        continue;
                    }
                    confl
                }
                Resume::StandardCheck => {
                    self.propagateTheory();
                    if !self.lemmas.is_empty() {
                        state.resume = Resume::StandardCheckLemmas;
                        continue;
                    }
                    CRef_Undef
                }
                Resume::StandardCheckLemmas => self.updateLemmas().ok_or(SearchStep::Backtrack)?,
                Resume::ConflictLemmas { confl, oldLevel } => {
                    let lemmaConflict = self.updateLemmas().ok_or(SearchStep::Backtrack)?;
                    if lemmaConflict != CRef_Undef {
                        // Lemma conflict takes precedence, since it's earlier in the trail
                        lemmaConflict
                    } else if oldLevel > self.decisionLevel() {
                        // the Boolean conflict is canceled in the case we popped the trail
                        CRef_Undef
                    } else {
                        confl
                    }
                }
                Resume::Learn { .. }
                | Resume::Restart
                | Resume::Restarted
                | Resume::Simplified
                | Resume::Reduced
                | Resume::Decide => {
                    unreachable!("search() continues outside propagate()")
                }
            };
            if confl != CRef_Undef || self.qhead == self.trail.len() {
                return Ok(confl);
            }
            state.resume = Resume::PropagateBool;
        }
    }

    /// What propagate() does once no lemma is left behind: a full effort
    /// check for CHECK_FINAL, otherwise its loop.
    fn checkOrPropagate(state: &mut SearchState) -> Result<(), SearchStep> {
        if state.check_type == TheoryCheckType::CHECK_FINAL {
            state.resume = Resume::FullCheck;
            return Err(SearchStep::TheoryCheck(Effort::EFFORT_FULL));
        }
        state.resume = Resume::PropagateBool;
        Ok(())
    }

    /// Enqueue the literals the theories propagated during the last check.
    /// One already false is a conflict: its explanation becomes a lemma.
    fn propagateTheory(&mut self) {
        let proxy = self
            .theoryProxy()
            .expect("theory propagation requires the theory proxy");
        let mut propagatedLiterals = Vec::new();
        // Doesn't actually call propagate(); that's done in theoryCheck() now
        // that combination is online. This just incorporates those
        // propagations previously discovered.
        proxy.theoryPropagate(&mut propagatedLiterals);
        for lit in propagatedLiterals {
            // multiple theories can propagate the same literal
            let p = MinisatSatSolver::toMinisatLit(lit);
            let value = self.value(p);
            if value == l_Undef {
                self.uncheckedEnqueue(p, CRef_Lazy);
            } else if value == l_False {
                let mut explanation_cl = SatClause::default();
                proxy.explainPropagation(lit, &mut explanation_cl);
                let mut explanation: Vec<_> = explanation_cl
                    .iter()
                    .copied()
                    .map(MinisatSatSolver::toMinisatLit)
                    .collect();
                let mut id = ClauseIdUndef;
                self.addClause_(&mut explanation, true, &mut id);
            }
        }
    }

    /// Propagate every queued literal, or return the first conflicting clause.
    /// After a conflict, the caller must backtrack before propagating again.
    pub fn propagateBool(&mut self) -> CRef {
        self.watches.cleanAll(|w| self.ca[w.cref].mark() == 1);
        while let Some(&p) = self.trail.get(self.qhead) {
            self.qhead += 1;
            self.propagations = self.propagations.saturating_add(1);
            self.simpDB_props = self.simpDB_props.saturating_sub(1);
            let index = Self::watchIndex(p);
            // Keep this list's allocation and compact its retained entries in
            // order while moving watches to other lists.
            let mut ws = std::mem::take(&mut self.watches[index]);
            let mut kept = 0;
            let mut conflict = CRef_Undef;
            for i in 0..ws.len() {
                let Watcher { cref, blocker } = ws[i];
                if self.value(blocker) == l_True {
                    ws[kept] = ws[i];
                    kept += 1;
                    continue;
                }

                let c = &mut self.ca[cref];
                let false_lit = !p;
                if c[0] == false_lit {
                    c.swap(0, 1);
                }
                Assert!(c[1] == false_lit);

                let first = c[0];
                let w = Watcher {
                    cref,
                    blocker: first,
                };
                let assigns = self.assigns.borrow();
                let first_value = Self::valueOf(&assigns, first);
                if first != blocker && first_value == l_True {
                    ws[kept] = w;
                    kept += 1;
                    continue;
                }

                if let Some(k) = (2..c.size()).find(|&k| Self::valueOf(&assigns, c[k]) != l_False) {
                    c.swap(1, k);
                    let new_index = Self::watchIndex(!c[1]);
                    Assert!(new_index != index);
                    self.watches[new_index].push(w);
                    continue;
                }
                drop(assigns);

                ws[kept] = w;
                kept += 1;
                if first_value == l_False {
                    conflict = cref;
                    self.qhead = self.trail.len();
                    ws.copy_within(i + 1.., kept);
                    kept += ws.len() - i - 1;
                    break;
                }
                self.uncheckedEnqueue(first, cref);
            }
            ws.truncate(kept);
            self.watches[index] = ws;
            if conflict != CRef_Undef {
                return conflict;
            }
        }
        CRef_Undef
    }

    /// Learn from the conflict returned by propagation. `None` records a
    /// root conflict. Otherwise, cancel the conflicting decisions and enqueue
    /// the learned clause's asserting literal for the next propagation.
    pub fn learnFromConflict(&mut self, confl: CRef) -> Option<Vec<Lit>> {
        let mut learnt_clause = Vec::new();
        let max_level = self.analyzeConflict(confl, &mut learnt_clause)?;
        self.learnClause(&learnt_clause, max_level);
        Some(learnt_clause)
    }

    /// The first half of search()'s handling of a conflict: analyze it and
    /// backtrack to where the learned clause asserts. The theories are
    /// notified of the backtrack before the second half, learnClause, as in
    /// cvc5. `None` records a root conflict.
    fn analyzeConflict(&mut self, confl: CRef, learnt_clause: &mut Vec<Lit>) -> Option<i32> {
        assert_ne!(confl, CRef_Undef, "propagation must return a conflict");
        Assert!(if confl == CRef_Lazy {
            self.decisionLevel() == 0
        } else {
            self.ca[confl].iter().all(|&p| self.value(p) == l_False)
        });
        if self.decisionLevel() == 0 {
            if self.needProof() {
                if confl == CRef_Lazy {
                    self.pfManager().finalizeProof(self);
                } else {
                    self.pfManager().finalizeProof_clause(self, confl, None);
                }
            }
            // Remember a root conflict even if the final budget check
            // returns unknown (docs/cvc5-changes.md, "MiniSat can lose a
            // root conflict when its budget expires").
            self.ok = false;
            return None;
        }
        let (backtrack_level, max_level) = self.analyze(confl, learnt_clause);
        self.cancelUntil(backtrack_level);
        Some(max_level)
    }

    fn learnClause(&mut self, learnt_clause: &[Lit], max_level: i32) {
        let cr = if learnt_clause.len() == 1 {
            CRef_Undef
        } else {
            let level = if self.assertionLevelOnly() {
                self.getAssertionLevel()
            } else {
                max_level
            };
            let cr = self.ca.alloc(level, learnt_clause, true);
            self.clauses_removable.push(cr);
            self.attachClause(cr);
            self.claBumpActivity(cr);
            cr
        };
        self.uncheckedEnqueue(learnt_clause[0], cr);
        if self.needProof() {
            if cr == CRef_Undef {
                self.pfManager().endResChain(self, learnt_clause[0], None);
            } else {
                self.pfManager().endResChain_clause(self, cr);
            }
        }
        self.var_inc *= 1.0 / 0.95;
        self.cla_inc *= 1.0 / 0.999;
    }

    /// Whether to collect garbage, as checkGarbage().
    #[must_use]
    fn reduceDB(&mut self) -> bool {
        let mut clauses = std::mem::take(&mut self.clauses_removable);
        let extra_lim = self.cla_inc / clauses.len() as f64;
        sort(&mut clauses, &|x, y| {
            let x = &self.ca[x];
            let y = &self.ca[y];
            x.size() > 2 && (y.size() == 2 || x.activity() < y.activity())
        });

        let middle = clauses.len() / 2;
        let mut i = 0;
        clauses.retain(|&cr| {
            let c = &self.ca[cr];
            let remove = c.size() > 2
                && !self.locked(cr)
                && (i < middle || f64::from(c.activity()) < extra_lim);
            i += 1;
            if remove {
                self.removeClause(cr);
            }
            !remove
        });
        self.clauses_removable = clauses;
        self.checkGarbage(None)
    }

    fn removeSatisfied(&mut self, clauses: &mut Vec<CRef>) {
        clauses.retain(|&cr| {
            if self.satisfied(cr) {
                self.removeClause(cr);
                false
            } else {
                true
            }
        });
    }

    fn satisfied(&self, cr: CRef) -> bool {
        let assigns = self.assigns.borrow();
        self.ca[cr]
            .iter()
            .any(|&lit| Self::valueOf(&assigns, lit) == l_True)
    }

    fn clausesSatisfied(&self) -> bool {
        self.clauses_persistent
            .iter()
            .chain(&self.clauses_removable)
            .all(|&cr| self.satisfied(cr))
    }

    fn removeClausesAboveLevel(&mut self, clauses: &mut Vec<CRef>, level: i32) {
        clauses.retain(|&cr| {
            if self.ca[cr].level() > level {
                Assert!(!self.locked(cr));
                self.removeClause(cr);
                false
            } else {
                true
            }
        });
    }

    /// Whether to collect garbage, as checkGarbage(). cvc5 collects it
    /// before it rebuilds the order heap, which does not read the clauses.
    /// cvc5 first fails unless the solver is `ok` and
    /// propagate(CHECK_WITHOUT_THEORY) finds no conflict. In search both
    /// hold here. Outside search, SimpSolver::eliminate checks both first
    /// (above, for the lemmas that an interrupted search leaves).
    #[must_use]
    pub(in crate::prop::minisat) fn simplify(&mut self) -> bool {
        Assert!(self.decisionLevel() == 0 && self.qhead == self.trail.len());
        if self.simpDB_assigns == Some(self.trail.len()) || self.simpDB_props > 0 {
            return false;
        }

        let mut removable = std::mem::take(&mut self.clauses_removable);
        self.removeSatisfied(&mut removable);
        self.clauses_removable = removable;
        // cvc5 removes satisfied original clauses only if `remove_satisfied`
        // is set. SimpSolver, the only solver cvc5 makes, clears it, and only
        // `eliminate(true)` sets it again, which nothing calls
        // (docs/cvc5-changes.md, "Code that nothing reaches").
        let collect = self.checkGarbage(None);

        // rebuildOrderHeap()
        let assigns = self.assigns.borrow();
        let vars: Vec<_> = (0..assigns.len())
            .filter(|&v| self.decision[v] && assigns[v] == l_Undef)
            .collect();
        self.order_heap
            .build(&vars, |a, b| self.activity[a] > self.activity[b]);
        self.simpDB_assigns = Some(self.trail.len());
        self.simpDB_props = self
            .clauses_persistent
            .iter()
            .chain(&self.clauses_removable)
            .map(|&cr| self.ca[cr].size())
            .sum();
        collect
    }

    /// cvc5's search(nof_conflicts), up to its next theory callback or
    /// decision. A theory proxy's decision is the adapter's: it gives the
    /// literal to branch(). The standalone backend picks its own.
    fn search(
        &mut self,
        assumptions: &[Lit],
        nof_conflicts: usize,
        state: &mut SearchState,
    ) -> SearchStep {
        loop {
            match state.resume {
                Resume::Learn { max_level } => {
                    let learnt_clause = std::mem::take(&mut state.learnt_clause);
                    self.learnClause(&learnt_clause, max_level);
                    state.learnt_clause = learnt_clause;
                    state.limit.conflict();
                    state.check_type = TheoryCheckType::CHECK_WITH_THEORY;
                    state.resume = Resume::Propagate;
                    continue;
                }
                Resume::Restart => {
                    state.resume = Resume::Restarted;
                    if self.theoryProxy().is_some() {
                        // The proxy spends the restart step, as in cvc5.
                        return SearchStep::Restart;
                    }
                    self.spendResource(Resource::RestartStep);
                    continue;
                }
                Resume::Restarted => {
                    state.resume = Resume::Propagate;
                    return SearchStep::Done(l_Undef);
                }
                Resume::Simplified => {
                    state.resume = Resume::Propagate;
                    if let Some(step) = self.searchReduce(assumptions, state) {
                        return step;
                    }
                    continue;
                }
                Resume::Reduced => {
                    state.resume = Resume::Propagate;
                    if let Some(step) = self.searchAssume(assumptions, state) {
                        return step;
                    }
                    continue;
                }
                Resume::Decide => unreachable!("the adapter must give the branch literal"),
                _ => {}
            }
            // Propagate and call the theory solvers
            let confl = match self.propagate(state) {
                Ok(confl) => confl,
                Err(step) => return step,
            };
            state.resume = Resume::Propagate;
            Assert!(self.lemmas.is_empty());

            if confl != CRef_Undef {
                self.conflicts = self.conflicts.saturating_add(1);
                state.conflicts += 1;
                let Some(max_level) = self.analyzeConflict(confl, &mut state.learnt_clause) else {
                    return SearchStep::Done(l_False);
                };
                state.resume = Resume::Learn { max_level };
                if self.takeBacktrackNotification() {
                    return SearchStep::Backtrack;
                }
                continue;
            }

            // If this was a final check, we are satisfiable
            if state.check_type == TheoryCheckType::CHECK_FINAL {
                // Note that we are done making decisions when there are no
                // pending decisions on assumptions, and the decision engine
                // indicates it is done.
                let decisionEngineDone = self.decisionLevel() >= assumptions.len()
                    && self
                        .theoryProxy()
                        .expect("a full check requires the theory proxy")
                        .isDecisionEngineDone();
                // Unless a lemma has added more stuff to the queues
                if !decisionEngineDone
                    && (!self.order_heap.empty() || self.qhead < self.trail.len())
                {
                    state.check_type = TheoryCheckType::CHECK_WITH_THEORY;
                    continue;
                } else if state.recheck {
                    // There some additional stuff added, so we go for another
                    // full-check
                    continue;
                }
                // Yes, we're truly satisfiable
                return SearchStep::Done(l_True);
            }

            if state.conflicts >= nof_conflicts || !self.withinBudget() {
                // Reached bound on number of conflicts:
                self.cancelUntil(0);
                state.resume = Resume::Restart;
                if self.takeBacktrackNotification() {
                    return SearchStep::Backtrack;
                }
                continue;
            }
            // Simplify the set of problem clauses:
            if self.decisionLevel() == 0 && self.simplify() {
                state.resume = Resume::Simplified;
                return SearchStep::GarbageCollect;
            }
            if let Some(step) = self.searchReduce(assumptions, state) {
                return step;
            }
        }
    }

    /// search() from its reduction of the learnt clauses to its next
    /// decision, or None where it propagates again.
    fn searchReduce(&mut self, assumptions: &[Lit], state: &mut SearchState) -> Option<SearchStep> {
        if self.clauses_removable.len() as f64 - self.trail.len() as f64 >= state.limit.max_learnts
        {
            // Reduce the set of learnt clauses:
            if self.reduceDB() {
                state.resume = Resume::Reduced;
                return Some(SearchStep::GarbageCollect);
            }
        }
        self.searchAssume(assumptions, state)
    }

    /// search() from its assumptions to its next decision, or None where it
    /// propagates again.
    fn searchAssume(&mut self, assumptions: &[Lit], state: &mut SearchState) -> Option<SearchStep> {
        let mut next = lit_Undef;
        while let Some(&p) = assumptions.get(self.decisionLevel()) {
            // Perform user provided assumption:
            let value = self.value(p);
            if value == l_False {
                self.analyzeFinal(!p);
                return Some(SearchStep::Done(l_False));
            }
            if value == l_Undef {
                next = p;
                break;
            }
            // Dummy decision level:
            self.newDecisionLevel();
        }

        if next == lit_Undef {
            // New variable decision:
            state.resume = Resume::Decide;
            return Some(SearchStep::Decision);
        }
        // Increase decision level and enqueue 'next'
        self.newDecisionLevel();
        self.uncheckedEnqueue(next, CRef_Undef);
        None
    }

    fn luby(mut index: usize) -> u32 {
        let mut size = 1;
        let mut exponent = 0;
        while size - 1 < index {
            size = 2 * size + 1;
            exponent += 1;
        }
        while size - 1 != index {
            size = (size - 1) / 2;
            exponent -= 1;
            index %= size;
        }
        exponent
    }

    /// Run the Boolean backend on the current clauses and temporary
    /// assumptions. A negative result is internal to the SAT backend.
    pub fn solve(&mut self, assumptions: &[Lit]) -> lbool {
        self.budgetOff();
        self.solveLimited(assumptions)
    }

    /// The standalone Boolean backend. It returns to the root level, and a
    /// solver with a theory proxy searches through its adapter.
    pub fn solveLimited(&mut self, assumptions: &[Lit]) -> lbool {
        assert!(
            self.theoryProxy().is_none(),
            "the MiniSat adapter drives theory checks"
        );
        self.cancelUntil(0);
        let Some(mut state) = self.startSearch() else {
            return l_False;
        };
        let result = loop {
            match self.advanceSearch(assumptions, &mut state) {
                SearchStep::Done(status) => break self.finishSearch(status),
                SearchStep::Decision => {
                    let next = self.pickBranchLit();
                    if next == lit_Undef {
                        break self.finishSearch(l_True);
                    }
                    self.branch(&mut state, next);
                }
                SearchStep::GarbageCollect => self.garbageCollect(),
                SearchStep::TheoryCheck(_) | SearchStep::Backtrack | SearchStep::Restart => {
                    unreachable!("standalone Boolean search")
                }
            }
        };
        self.cancelUntil(0);
        self.endSearch();
        result
    }

    /// The start of cvc5's solve_(). The search runs at the root level.
    pub(in crate::prop::minisat) fn startSearch(&mut self) -> Option<SearchState> {
        assert!(!self.minisat_busy, "MiniSat is already searching");
        assert_eq!(self.decisionLevel(), 0, "reset the trail before searching");
        assert!(
            self.theoryProxy().is_some() || !self.theory.contains(&true),
            "the theory proxy must outlive its SAT literals"
        );
        // Without a theory proxy, the white-box tests' decision engine is
        // presolved here; TheoryProxy::presolve does it in cvc5.
        if let Some(engine) = self.d_decisionEngine.as_ref().and_then(Weak::upgrade) {
            engine.presolve();
        }
        self.model.clear();
        self.d_conflict.clear();
        self.minisat_busy = self.ok;
        self.ok.then(|| SearchState {
            limit: LearntSizeLimit::new(self.nClauses()),
            restart: 0,
            conflicts: 0,
            learnt_clause: Vec::new(),
            check_type: TheoryCheckType::CHECK_WITH_THEORY,
            recheck: false,
            resume: Resume::Propagate,
        })
    }

    /// The loop of cvc5's solve_(), restarting search() while the budget
    /// allows, up to the next callback, decision or result.
    pub(in crate::prop::minisat) fn advanceSearch(
        &mut self,
        assumptions: &[Lit],
        state: &mut SearchState,
    ) -> SearchStep {
        loop {
            // Safe mode keeps MiniSat's Luby schedule, base 25 and factor 3.
            let nof_conflicts =
                25_usize.saturating_mul(3_usize.saturating_pow(Self::luby(state.restart)));
            let step = self.search(assumptions, nof_conflicts, state);
            if !matches!(step, SearchStep::Done(status) if status == l_Undef) {
                return step;
            }
            if !self.withinBudget() {
                return step;
            }
            state.restart += 1;
            // a new call of search()
            state.conflicts = 0;
            state.check_type = TheoryCheckType::CHECK_WITH_THEORY;
        }
    }

    /// Continue search() with the result of pickBranchLit(): branch on it,
    /// or make a full effort check if it is undefined.
    pub(in crate::prop::minisat) fn branch(&mut self, state: &mut SearchState, next: Lit) {
        assert!(
            matches!(state.resume, Resume::Decide),
            "search() is not waiting for a decision"
        );
        state.resume = Resume::Propagate;
        if next == lit_Undef {
            // We need to do a full theory check to confirm
            state.check_type = TheoryCheckType::CHECK_FINAL;
            return;
        }
        // Increase decision level and enqueue 'next'
        self.newDecisionLevel();
        self.uncheckedEnqueue(next, CRef_Undef);
    }

    /// The end of cvc5's solve_(): the final budget check, and the model of
    /// a satisfiable search. The trail stays where the search ended, as in
    /// cvc5, until resetTrail().
    pub(in crate::prop::minisat) fn finishSearch(&mut self, mut status: lbool) -> lbool {
        if status != l_Undef {
            self.withinBudget();
        }
        if !self.withinBudget() {
            status = l_Undef;
            self.d_conflict.clear();
        }
        if status == l_True {
            self.model.clone_from(&self.assigns.borrow());
        }
        status
    }

    pub(in crate::prop::minisat) fn endSearch(&mut self) {
        self.minisat_busy = false;
    }

    /// Whether the last backtrack has yet to be notified to the theory proxy.
    pub(in crate::prop::minisat) fn takeBacktrackNotification(&mut self) -> bool {
        std::mem::take(&mut self.notify_backtrack)
    }

    pub fn setConfBudget(&mut self, limit: u64) {
        self.conflict_budget = Some(self.conflicts.saturating_add(limit));
    }

    pub fn setPropBudget(&mut self, limit: u64) {
        self.propagation_budget = Some(self.propagations.saturating_add(limit));
    }

    pub fn budgetOff(&mut self) {
        self.conflict_budget = None;
        self.propagation_budget = None;
    }

    pub fn interrupt(&self) {
        self.asynch_interrupt.store(true, Ordering::Relaxed);
    }

    pub fn clearInterrupt(&self) {
        self.asynch_interrupt.store(false, Ordering::Relaxed);
    }

    pub(in crate::prop::minisat) fn conflicts(&self) -> u64 {
        self.conflicts
    }

    fn spendResource(&self, resource: Resource) {
        if self
            .resources
            .upgrade()
            .is_some_and(|rm| rm.spendResourceAndCheck(resource))
        {
            self.interrupt();
        }
    }

    fn withinBudget(&self) -> bool {
        self.spendResource(Resource::SatConflictStep);
        !self.asynch_interrupt.load(Ordering::Relaxed)
            && self
                .conflict_budget
                .is_none_or(|limit| self.conflicts < limit)
            && self
                .propagation_budget
                .is_none_or(|limit| self.propagations < limit)
    }

    /// cvc5's checkGarbage(gf), whose fraction is `garbage_frac`, 0.2, by
    /// default. When the arena wastes more, cvc5 calls the virtual
    /// garbageCollect(). Here the caller calls it, the SimpSolver's when a
    /// SimpSolver holds this solver (`SearchStep::GarbageCollect`).
    #[must_use]
    pub(in crate::prop::minisat) fn checkGarbage(&self, gf: Option<f64>) -> bool {
        f64::from(self.ca.wasted()) > f64::from(self.ca.size()) * gf.unwrap_or(0.2)
    }

    pub(in crate::prop::minisat) fn relocAll(&mut self, to: &mut ClauseAllocator) {
        // All watchers:
        self.watches.cleanAll(|w| self.ca[w.cref].mark() == 1);
        for i in 0..2 * self.assigns.borrow().len() {
            for w in &mut self.watches[i] {
                self.ca.reloc(&mut w.cref, to);
            }
        }
        // All reasons:
        for p in &self.trail {
            let reason = &mut self.vardata[p.var() as usize].d_reason;
            if *reason != CRef_Undef {
                self.ca.reloc(reason, to);
            }
        }
        // All learnt:
        for cr in &mut self.clauses_removable {
            self.ca.reloc(cr, to);
        }
        // All original:
        for cr in &mut self.clauses_persistent {
            self.ca.reloc(cr, to);
        }
    }

    pub(in crate::prop::minisat) fn garbageCollect(&mut self) {
        let mut to = ClauseAllocator::default();
        self.relocAll(&mut to);
        to.moveTo(&mut self.ca);
    }

    pub fn getAssertionLevel(&self) -> i32 {
        i32::try_from(self.user_scopes.len()).expect("MiniSat assertion level fits in i32")
    }

    pub fn push(&mut self) {
        assert!(
            self.incremental,
            "MiniSat user scopes require incremental mode"
        );
        assert_eq!(
            self.decisionLevel(),
            0,
            "push requires the root decision level"
        );
        self.user_scopes.push(UserScope {
            nvars: self.assigns.borrow().len(),
            ok: self.ok,
        });
        if let Some(context) = self.d_context.upgrade() {
            context.push();
        }
    }

    pub fn pop(&mut self) {
        assert_eq!(
            self.decisionLevel(),
            0,
            "pop requires the root decision level"
        );
        // Notify sat proof manager that we have popped and now potentially we
        // need to retrieve the proofs for the clauses inserted into optimized
        // levels
        if self.needProof() {
            self.pfManager().notifyPop();
        }
        let scope = self
            .user_scopes
            .pop()
            .expect("cannot pop MiniSat's base scope");
        let level = self.getAssertionLevel();
        while self
            .trail
            .last()
            .is_some_and(|p| self.vardata[p.var() as usize].d_user_level > level)
        {
            self.undoAssignment(true);
        }
        // The head should be at the trail top, as in cvc5.
        self.qhead = self.trail.len();

        let mut persistent = std::mem::take(&mut self.clauses_persistent);
        self.removeClausesAboveLevel(&mut persistent, level);
        self.clauses_persistent = persistent;
        let mut removable = std::mem::take(&mut self.clauses_removable);
        self.removeClausesAboveLevel(&mut removable, level);
        self.clauses_removable = removable;

        if let Some(context) = self.d_context.upgrade() {
            context.pop();
        }
        self.watches.resizeTo(2 * scope.nvars);
        self.assigns.borrow_mut().truncate(scope.nvars);
        self.vardata.truncate(scope.nvars);
        self.theory.truncate(scope.nvars);
        self.polarity.truncate(scope.nvars);
        self.decision.truncate(scope.nvars);
        self.seen.truncate(scope.nvars);
        // eikon: the removed variables leave the decision heap, and their
        // scores go. cvc5 keeps them in the heap, whose comparisons then read
        // the scores past the end of `activity`, and a new variable that
        // takes the index of one keeps its old place in the heap with score
        // 0 (docs/cvc5-changes.md, "A user pop leaves retired variables in
        // MiniSat's decision heap").
        if (0..self.order_heap.size()).any(|i| self.order_heap[i] >= scope.nvars) {
            let kept: Vec<usize> = (0..self.order_heap.size())
                .map(|i| self.order_heap[i])
                .filter(|&x| x < scope.nvars)
                .collect();
            self.order_heap
                .build(&kept, |a, b| self.activity[a] > self.activity[b]);
        }
        self.activity.truncate(scope.nvars);
        // cvc5 keeps the whole queue, so a lemma can refer to variables the
        // pop removes (docs/cvc5-changes.md, "MiniSat keeps queued lemmas
        // across a user pop"). eikon drops those above the popped level.
        self.lemmas.retain(|lemma| lemma.level <= level);
        self.model.clear();
        self.d_conflict.clear();
        self.ok = scope.ok;
    }

    /// Add the lemmas queued during search: backtrack to the lowest level
    /// where one propagates, then attach them and enqueue what they
    /// propagate. Returns the conflict, if any. `None` means the backtrack
    /// must be notified to the theory proxy first, which can add lemmas, as
    /// in cvc5, and that the next call continues where this one stopped.
    fn updateLemmas(&mut self) -> Option<CRef> {
        let mut update = match self.lemma_update.take() {
            Some(update) => update,
            None => {
                // Avoid adding lemmas indefinitely without resource-out
                self.spendResource(Resource::LemmaStep);
                LemmaUpdate {
                    i: 0,
                    backtrackLevel: self.decisionLevel(),
                    conflict: CRef_Undef,
                }
            }
        };
        let mut lemmas = std::mem::take(&mut self.lemmas);
        // We need this loop as when we backtrack, due to registration more
        // lemmas could be added
        while update.i < lemmas.len() {
            for lemma in &mut lemmas[update.i..] {
                update.i += 1;
                // If it's an empty lemma, we have a conflict at zero level
                if lemma.lits.is_empty() {
                    update.conflict = CRef_Lazy;
                    update.backtrackLevel = 0;
                    continue;
                }
                sort(&mut lemma.lits, &|x, y| self.lemmaLt(x, y));
                // See if the lemma propagates something
                let currentBacktrackLevel = match lemma.lits.as_slice() {
                    [_] => Some(0),
                    [_, second, ..] if self.value(*second) == l_False => self.level(second.var()),
                    _ => None,
                };
                // Even if the first literal is true, we should propagate it
                // at this level (unless it's set at a lower level)
                let first = lemma.lits[0];
                if let Some(level) = currentBacktrackLevel
                    && (self.value(first) != l_True || self.level(first.var()) > Some(level))
                {
                    update.backtrackLevel = update.backtrackLevel.min(level);
                }
            }
            // Pop so that propagation would be current
            self.cancelUntil(update.backtrackLevel);
            if self.takeBacktrackNotification() {
                self.lemmas = lemmas;
                self.lemma_update = Some(update);
                return None;
            }
        }
        let conflict = &mut update.conflict;

        // A watch made false by another lemma will be processed by propagation.
        let backtrack_index = self.trail.len();
        for lemma in &lemmas {
            let [first, tail @ ..] = lemma.lits.as_slice() else {
                continue;
            };
            let cr = if tail.is_empty() {
                CRef_Undef
            } else {
                // Lemmas are only added during search, so this clause is a
                // theory lemma or part of the clausification of one. These
                // do not depend on the input assertions, and neither do the
                // explanations of theory propagations (see Solver::reason).
                // Thus, as for explanations, its level is the highest level
                // at which one of its variables was introduced, and not
                // necessarily the current assertion level. This is important
                // for incremental solving: otherwise, the lemmas learned
                // during a call to check-sat-assuming, which is solved in a
                // user context pushed for the assumptions, are lost when that
                // context is popped and must be relearned by later calls.
                // Clauses that define a variable introduced at the current
                // level remain at the current level.
                let level = if self.assertionLevelOnly() {
                    self.getAssertionLevel()
                } else {
                    lemma.level
                };
                let cr = self.ca.alloc(level, &lemma.lits, lemma.removable);
                // notify cnf stream that this clause's proof must be saved
                // to resist context-popping
                if self.needProof() && level < self.getAssertionLevel() {
                    let mut satClause = SatClause::default();
                    MinisatSatSolver::toSatClause(&self.ca[cr], &mut satClause);
                    self.pfManager()
                        .notifyClauseInsertedAtLevel(&satClause, level as u32);
                }
                if lemma.removable {
                    self.clauses_removable.push(cr);
                } else {
                    self.clauses_persistent.push(cr);
                }
                self.attachClause(cr);
                cr
            };
            if *conflict != CRef_Undef || self.value(*first) == l_True {
                continue;
            }
            let is_unit = tail.first().is_none_or(|&second| {
                self.value(second) == l_False
                    && self.vardata[second.var() as usize].d_trail_index < backtrack_index
            });
            if is_unit {
                if self.value(*first) == l_False {
                    // We have a conflict
                    if cr == CRef_Undef {
                        *conflict = CRef_Lazy;
                        if self.needProof() {
                            self.pfManager().storeUnitConflict(*first);
                        }
                    } else {
                        *conflict = cr;
                    }
                } else {
                    self.uncheckedEnqueue(*first, cr);
                }
            }
        }
        Some(update.conflict)
    }

    pub fn getProofManager(&self) -> Option<Rc<SatProofManager>> {
        if self.isProofEnabled() {
            self.d_pfManager.clone()
        } else {
            None
        }
    }

    pub fn getProof(&self) -> Option<Pf> {
        if self.isProofEnabled() {
            Some(self.pfManager().getProof())
        } else {
            None
        }
    }

    pub fn isProofEnabled(&self) -> bool {
        self.d_pfManager.is_some()
    }

    pub fn needProof(&self) -> bool {
        self.isProofEnabled()
            && self
                .d_env
                .upgrade()
                .is_some_and(|env| env.getOptions().borrow().smt().proofMode != ProofMode::PP_ONLY)
    }

    pub fn assertionLevelOnly(&self) -> bool {
        self.produceUnsatCores() && !self.needProof() && self.incremental
    }

    /// cvc5's `options().smt.produceUnsatCores`: false for a solver made
    /// without an environment.
    fn produceUnsatCores(&self) -> bool {
        self.d_env
            .upgrade()
            .is_some_and(|env| env.getOptions().borrow().smt().produceUnsatCores)
    }

    /// The proof manager, which the caller has checked is attached.
    fn pfManager(&self) -> Rc<SatProofManager> {
        self.d_pfManager
            .clone()
            .expect("needProof() requires the proof manager")
    }

    pub fn ok(&self) -> bool {
        self.ok
    }

    pub fn enqueue(&mut self, p: Lit) -> bool {
        let value = self.value(p);
        if value == l_Undef {
            self.uncheckedEnqueue(p, CRef_Undef);
        }
        value != l_False
    }

    pub fn newDecisionLevel(&mut self) {
        assert_eq!(self.qhead, self.trail.len(), "propagate before deciding");
        self.trail_lim.push(self.trail.len());
        if let Some(context) = self.d_context.upgrade() {
            context.push();
        }
    }

    pub fn decisionLevel(&self) -> usize {
        self.trail_lim.len()
    }

    pub fn value(&self, p: Lit) -> lbool {
        Self::valueOf(&self.assigns.borrow(), p)
    }

    pub fn modelValue(&self, p: Lit) -> lbool {
        self.model.get(p.var() as usize).copied().unwrap_or(l_Undef) ^ p.sign()
    }

    pub fn assumptionConflict(&self) -> &[Lit] {
        &self.d_conflict
    }

    pub fn isDecision(&self, v: Var) -> bool {
        // cvc5 reads the level and reason that backtracking leaves behind, so
        // it reports a decision after backtracking over it; eikon requires a
        // live assignment (docs/cvc5-changes.md, "MiniSat reports a decision
        // after backtracking over it").
        self.value(mkLit(v, false)) != l_Undef
            && self.reason(v) == CRef_Undef
            && self.level(v).is_some_and(|level| level > 0)
    }

    pub fn level(&self, v: Var) -> Option<usize> {
        self.vardata[v as usize].d_level
    }

    pub(in crate::prop::minisat) fn user_level(&self, v: Var) -> i32 {
        self.vardata[v as usize].d_user_level
    }

    pub(in crate::prop::minisat) fn intro_level(&self, v: Var) -> i32 {
        self.vardata[v as usize].d_intro_level
    }

    pub fn reason(&self, v: Var) -> CRef {
        self.vardata[v as usize].d_reason
    }

    pub(in crate::prop::minisat) fn resolveReason(&mut self, v: Var) -> CRef {
        let reason = self.reason(v);
        if reason != CRef_Lazy {
            return reason;
        }
        let x = v as usize;
        let index = self.vardata[x].d_trail_index;
        // What's the literal we are trying to explain. As in cvc5, it is
        // read from the value, not the trail: a lazy reason survives
        // backtracking (`undoAssignment`).
        let propagated = mkLit(v, self.value(mkLit(v, false)) != l_True);
        let proxy = self
            .theoryProxy()
            .expect("theory propagations require their proxy");
        let mut explanation = SatClause::default();
        proxy.explainPropagation(MinisatSatSolver::toSatLiteral(propagated), &mut explanation);
        let mut lits: Vec<_> = explanation
            .iter()
            .copied()
            .map(MinisatSatSolver::toMinisatLit)
            .collect();
        sort(&mut lits, &|a, b| self.lemmaLt(a, b));
        Assert!(lits[0] == propagated);
        // Compute the assertion level for this clause
        let explLevel = if self.assertionLevelOnly() {
            self.getAssertionLevel()
        } else {
            let mut explLevel = self.vardata[x].d_intro_level;
            let mut kept = 1;
            for i in 1..lits.len() {
                let prem = lits[i];
                let data = &self.vardata[prem.var() as usize];
                explLevel = explLevel.max(data.d_intro_level);
                Assert!(self.value(prem) == l_False && data.d_trail_index < index);
                // cvc5 also means to drop the literals fixed at level 0, but
                // its test reads the user level of variable 0 or 1 and never
                // holds (docs/cvc5-changes.md, "A theory explanation keeps
                // the literals it means to drop"). eikon keeps them too, as
                // suggested there: a SAT proof needs the reason to be the
                // explanation's clause.
                if prem != lits[kept - 1] {
                    lits[kept] = prem;
                    kept += 1;
                }
            }
            lits.truncate(kept);
            // We need an explanation clause so we add a fake literal
            if kept == 1 {
                lits.push(mkLit(self.trueVar(), true));
            }
            explLevel
        };
        if self.needProof() && explLevel < self.getAssertionLevel() {
            Assert!(self.d_env.upgrade().is_none_or(|env| {
                env.getUserContext().getLevel() as i32 == self.getAssertionLevel() + 1
            }));
            self.pfManager()
                .notifyCurrPropagationInsertedAtLevel(explLevel as u32);
        }
        let cr = self.ca.alloc(explLevel, &lits, true);
        self.vardata[x].d_reason = cr;
        self.clauses_removable.push(cr);
        self.attachClause(cr);
        cr
    }

    pub fn clause(&self, cr: CRef) -> &Clause {
        &self.ca[cr]
    }

    /// The current number of variables.
    pub fn nVars(&self) -> usize {
        self.vardata.len()
    }

    pub(in crate::prop::minisat) fn incremental(&self) -> bool {
        self.incremental
    }

    pub fn nClauses(&self) -> usize {
        self.clauses_persistent.len()
    }

    pub fn nLearnts(&self) -> usize {
        self.clauses_removable.len()
    }

    pub fn trail(&self) -> &[Lit] {
        &self.trail
    }

    fn abstractLevel(&self, v: Var) -> u32 {
        1 << (self
            .level(v)
            .expect("assigned variable has a decision level")
            & 31)
    }

    fn locked(&self, cr: CRef) -> bool {
        let p = self.ca[cr][0];
        self.value(p) == l_True && self.reason(p.var()) == cr
    }

    fn insertVarOrder(&mut self, x: usize) {
        if !self.order_heap.inHeap(x) && self.decision[x] {
            self.order_heap
                .insert(x, |a, b| self.activity[a] > self.activity[b]);
        }
    }

    fn varBumpActivity(&mut self, x: usize) {
        self.activity[x] += self.var_inc;
        if self.activity[x] > 1e100 {
            for score in &mut self.activity[..self.assigns.borrow().len()] {
                *score *= 1e-100;
            }
            self.var_inc *= 1e-100;
        }
        if self.order_heap.inHeap(x) {
            self.order_heap
                .decrease(x, |a, b| self.activity[a] > self.activity[b]);
        }
    }

    fn claBumpActivity(&mut self, cr: CRef) {
        let activity = self.ca[cr].activity_mut();
        *activity = (f64::from(*activity) + self.cla_inc) as f32;
        if f64::from(*activity) > 1e20 {
            for &cr in &self.clauses_removable {
                let score = self.ca[cr].activity_mut();
                *score = (f64::from(*score) * 1e-20) as f32;
            }
            self.cla_inc *= 1e-20;
        }
    }

    pub(in crate::prop::minisat) fn valueOf(assigns: &[lbool], p: Lit) -> lbool {
        assigns[p.var() as usize] ^ p.sign()
    }

    pub(in crate::prop::minisat) fn watchIndex(p: Lit) -> usize {
        usize::try_from(p.toInt()).expect("watch requires a regular literal")
    }
}
