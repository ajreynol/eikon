//! Partial port of src/prop/minisat/core/Solver.{h,cc}: Boolean clause insertion,
//! watched propagation, conflict learning, search and user scopes. Theory
//! decision requests and pending lemmas use the same search state as SAT.
//! SAT proofs and theory propagation await their ports.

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
use crate::proof::clause_id::{ClauseId, ClauseIdUndef};
use crate::prop::minisat::core::solver_types::{
    CRef, CRef_Lazy, CRef_Undef, Clause, ClauseAllocator, Lit, OccLists, Var, l_False, l_True,
    l_Undef, lbool, lit_Undef, mkLit,
};
use crate::prop::minisat::minisat::MinisatSatSolver;
use crate::prop::minisat::mtl::heap::Heap;
use crate::prop::minisat::mtl::sort::sort;
use crate::prop::sat_solver_types::{SatLiteral, undefSatLiteral};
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
struct Watcher {
    cref: CRef,
    blocker: Lit,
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

pub(in crate::prop::minisat) struct SearchState {
    limit: LearntSizeLimit,
    restart: usize,
    conflicts: usize,
    learnt_clause: Vec<Lit>,
}

pub(in crate::prop::minisat) enum SearchStep {
    Decision,
    Done(lbool),
}

/// The Boolean part of MiniSat. A conflict is local to the current decision
/// trail unless it occurs while adding clauses at the root.
pub struct Solver {
    ok: bool,
    incremental: bool,
    d_context: Weak<Context>,
    d_decisionEngine: Option<Weak<dyn DecisionEngine>>,
    minisat_busy: bool,
    lemmas: Vec<Lemma>,
    user_scopes: Vec<UserScope>,
    clauses_persistent: Vec<CRef>,
    clauses_removable: Vec<CRef>,
    cla_inc: f64,
    activity: Vec<f64>,
    var_inc: f64,
    watches: OccLists<Watcher>,
    assigns: Rc<RefCell<Vec<lbool>>>,
    polarity: Vec<Polarity>,
    trail: Vec<Lit>,
    trail_lim: Vec<usize>,
    vardata: Vec<VarData>,
    qhead: usize,
    simpDB_assigns: Option<usize>,
    simpDB_props: usize,
    order_heap: Heap,
    ca: ClauseAllocator,
    seen: Vec<bool>,
    analyze_stack: Vec<Lit>,
    analyze_toclear: Vec<Lit>,
    model: Vec<lbool>,
    d_conflict: Vec<Lit>,
    conflicts: u64,
    propagations: u64,
    conflict_budget: Option<u64>,
    propagation_budget: Option<u64>,
    asynch_interrupt: Arc<AtomicBool>,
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

    fn newInternal(incremental: bool, d_context: Weak<Context>) -> Self {
        let mut solver = Self {
            ok: true,
            incremental,
            d_context,
            d_decisionEngine: None,
            minisat_busy: false,
            lemmas: Vec::new(),
            user_scopes: Vec::new(),
            clauses_persistent: Vec::new(),
            clauses_removable: Vec::new(),
            cla_inc: 1.0,
            activity: Vec::new(),
            var_inc: 1.0,
            watches: OccLists::default(),
            assigns: Rc::default(),
            polarity: Vec::new(),
            trail: Vec::new(),
            trail_lim: Vec::new(),
            vardata: Vec::new(),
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
        let varTrue = solver.newVar();
        let varFalse = solver.newVar();
        solver.uncheckedEnqueue(mkLit(varTrue, false), CRef_Undef);
        solver.uncheckedEnqueue(mkLit(varFalse, true), CRef_Undef);
        solver
    }

    pub(in crate::prop::minisat) fn setResourceManager(&mut self, manager: &Rc<ResourceManager>) {
        self.resources = Rc::downgrade(manager);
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
        self.d_decisionEngine = engine.map(Rc::downgrade);
    }

    pub(in crate::prop::minisat) fn assignments(&self) -> Weak<RefCell<Vec<lbool>>> {
        Rc::downgrade(&self.assigns)
    }

    pub(in crate::prop::minisat) fn interruptFlag(&self) -> Arc<AtomicBool> {
        Arc::clone(&self.asynch_interrupt)
    }

    pub fn newVar(&mut self) -> Var {
        let v =
            Var::try_from(self.assigns.borrow().len()).expect("MiniSat variable index fits in Var");
        assert!(v <= Var::MAX / 2, "MiniSat literal space exhausted");
        self.model.clear();
        self.d_conflict.clear();
        self.watches.init(Self::watchIndex(mkLit(v, true)));
        self.assigns.borrow_mut().push(l_Undef);
        self.vardata
            .push(VarData::unassigned(self.getAssertionLevel()));
        // The heap can still contain variables from a popped scope. Keep
        // their old scores available until the heap discards those entries.
        let x = v as usize;
        if x == self.activity.len() {
            self.activity.push(0.0);
        } else {
            self.activity[x] = 0.0;
        }
        self.seen.push(false);
        self.polarity.push(Polarity {
            sign: v != self.falseVar(),
            frozen: false,
        });
        self.insertVarOrder(v as usize);
        v
    }

    pub fn trueVar(&self) -> Var {
        0
    }

    pub fn falseVar(&self) -> Var {
        1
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
        let mut clause_level = if removable {
            0
        } else {
            self.getAssertionLevel()
        };
        for i in 0..ps.len() {
            let p = ps[i];
            let value = self.value(p);
            let data = &self.vardata[p.var() as usize];
            clause_level = clause_level.max(data.d_intro_level);
            let fixed = data.d_level == Some(0) && data.d_user_level == 0;
            if p == !previous || (value == l_True && fixed) {
                *id = ClauseIdUndef;
                return true;
            }
            if p == previous || (value == l_False && fixed) {
                continue;
            }
            if value == l_False {
                false_literals += 1;
            }
            ps[kept] = p;
            kept += 1;
            previous = p;
        }
        ps.truncate(kept);
        self.model.clear();
        self.d_conflict.clear();

        if self.minisat_busy {
            self.lemmas.push(Lemma {
                lits: ps.clone(),
                removable,
                level: clause_level,
            });
            return true;
        }
        if ps.len() == false_literals {
            self.ok = false;
            return false;
        }

        let cr = if ps.len() > 1 {
            sort(ps, &|x, y| self.lemmaLt(x, y));
            let cr = self.ca.alloc(clause_level, ps, false);
            self.clauses_persistent.push(cr);
            self.attachClause(cr);
            cr
        } else {
            CRef_Undef
        };
        if ps.len() == false_literals + 1 && self.value(ps[0]) == l_Undef {
            self.uncheckedEnqueue(ps[0], cr);
            self.ok = self.propagateBool() == CRef_Undef;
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

    fn attachClause(&mut self, cr: CRef) {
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

    fn removeClause(&mut self, cr: CRef) {
        let c = &self.ca[cr];
        let first = c[0];
        self.watches.smudge(Self::watchIndex(!first));
        self.watches.smudge(Self::watchIndex(!c[1]));
        if self.locked(cr) {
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
            self.undoAssignment();
        }
        self.qhead = limit;
        self.trail_lim.truncate(level);
    }

    fn undoAssignment(&mut self) {
        let p = self
            .trail
            .pop()
            .expect("assigned literal above the backtrack level");
        let x = p.var() as usize;
        self.assigns.borrow_mut()[x] = l_Undef;
        self.vardata[x] = VarData::unassigned(self.vardata[x].d_intro_level);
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
            // The SAT client may have added clauses unknown to the strategy.
            let satisfied = self
                .clauses_persistent
                .iter()
                .chain(&self.clauses_removable)
                .all(|&cr| self.satisfied(cr));
            return Some(if satisfied {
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
            if assigns.get(next) == Some(&l_Undef) {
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
                    max_resolution_level = max_resolution_level.max(self.vardata[x].d_user_level);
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
            self.seen[p.var() as usize] = false;
            pathC -= 1;
            if pathC == 0 {
                out_learnt[0] = !p;
                break;
            }
            confl = self.reason(p.var());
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
            if self.reason(p.var()) == CRef_Undef || !self.litRedundant(p, abstract_levels) {
                out_learnt[kept] = p;
                kept += 1;
            } else {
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
            let c_reason = self.reason(p.var());
            for &p2 in &self.ca[c_reason][1..] {
                let v = p2.var();
                if !self.seen[v as usize] && self.level(v).expect("reason literal is assigned") > 0
                {
                    if self.reason(v) != CRef_Undef && self.abstractLevel(v) & abstract_levels != 0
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
        for &lit in self.trail[root..].iter().rev() {
            let x = lit.var() as usize;
            if !self.seen[x] {
                continue;
            }
            let reason = self.vardata[x].d_reason;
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
        self.learn(confl, &mut learnt_clause)
            .then_some(learnt_clause)
    }

    fn learn(&mut self, confl: CRef, learnt_clause: &mut Vec<Lit>) -> bool {
        assert_ne!(confl, CRef_Undef, "propagation must return a conflict");
        Assert!(if confl == CRef_Lazy {
            self.decisionLevel() == 0
        } else {
            self.ca[confl].iter().all(|&p| self.value(p) == l_False)
        });
        if self.decisionLevel() == 0 {
            self.ok = false;
            return false;
        }

        let (backtrack_level, max_resolution_level) = self.analyze(confl, learnt_clause);
        self.cancelUntil(backtrack_level);
        let cr = if learnt_clause.len() == 1 {
            CRef_Undef
        } else {
            let cr = self.ca.alloc(max_resolution_level, learnt_clause, true);
            self.clauses_removable.push(cr);
            self.attachClause(cr);
            self.claBumpActivity(cr);
            cr
        };
        self.uncheckedEnqueue(learnt_clause[0], cr);
        self.var_inc *= 1.0 / 0.95;
        self.cla_inc *= 1.0 / 0.999;
        true
    }

    fn reduceDB(&mut self) {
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
        self.checkGarbage();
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

    fn simplify(&mut self) {
        Assert!(self.decisionLevel() == 0 && self.qhead == self.trail.len());
        if self.simpDB_assigns == Some(self.trail.len()) || self.simpDB_props > 0 {
            return;
        }

        let mut removable = std::mem::take(&mut self.clauses_removable);
        self.removeSatisfied(&mut removable);
        self.clauses_removable = removable;
        if !self.incremental {
            let mut persistent = std::mem::take(&mut self.clauses_persistent);
            self.removeSatisfied(&mut persistent);
            self.clauses_persistent = persistent;
        }
        self.checkGarbage();

        let assigns = self.assigns.borrow();
        let vars: Vec<_> = (self.falseVar() as usize + 1..assigns.len())
            .filter(|&v| assigns[v] == l_Undef)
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
    }

    fn search(
        &mut self,
        assumptions: &[Lit],
        conflict_limit: usize,
        state: &mut SearchState,
    ) -> SearchStep {
        loop {
            let mut confl = CRef_Undef;
            if self.hasPendingLemmas() {
                confl = self.updateLemmas();
            }
            if confl == CRef_Undef {
                confl = self.propagateBool();
            }
            if confl != CRef_Undef {
                self.conflicts = self.conflicts.saturating_add(1);
                // Remember a root conflict even if the final budget check
                // returns unknown (docs/cvc5-changes.md, "MiniSat can lose a
                // root conflict when its budget expires").
                if !self.learn(confl, &mut state.learnt_clause) {
                    return SearchStep::Done(l_False);
                }
                state.conflicts += 1;
                state.limit.conflict();
                continue;
            }

            if state.conflicts >= conflict_limit || !self.withinBudget() {
                self.cancelUntil(0);
                self.spendResource(Resource::RestartStep);
                return SearchStep::Done(l_Undef);
            }
            if self.decisionLevel() == 0 {
                self.simplify();
            }
            if self.clauses_removable.len() as f64 - self.trail.len() as f64
                >= state.limit.max_learnts
            {
                self.reduceDB();
            }

            let mut next = lit_Undef;
            while let Some(&p) = assumptions.get(self.decisionLevel()) {
                let value = self.value(p);
                if value == l_False {
                    self.analyzeFinal(!p);
                    return SearchStep::Done(l_False);
                }
                if value == l_Undef {
                    next = p;
                    break;
                }
                // Even an already true assumption gets a decision level.
                self.newDecisionLevel();
            }

            if next == lit_Undef {
                return SearchStep::Decision;
            }
            self.makeDecision(next);
        }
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

    pub fn solveLimited(&mut self, assumptions: &[Lit]) -> lbool {
        let Some(mut state) = self.startSearch() else {
            return l_False;
        };
        loop {
            match self.advanceSearch(assumptions, &mut state) {
                SearchStep::Done(status) => return self.finishSearch(status),
                SearchStep::Decision => {
                    let next = self.pickBranchLit();
                    if next == lit_Undef {
                        return self.finishSearch(l_True);
                    }
                    self.makeDecision(next);
                }
            }
        }
    }

    pub(in crate::prop::minisat) fn startSearch(&mut self) -> Option<SearchState> {
        assert!(!self.minisat_busy, "MiniSat is already searching");
        self.cancelUntil(0);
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
        })
    }

    pub(in crate::prop::minisat) fn advanceSearch(
        &mut self,
        assumptions: &[Lit],
        state: &mut SearchState,
    ) -> SearchStep {
        loop {
            // Safe mode keeps MiniSat's Luby schedule, base 25 and factor 3.
            let conflict_limit =
                25_usize.saturating_mul(3_usize.saturating_pow(Self::luby(state.restart)));
            let step = self.search(assumptions, conflict_limit, state);
            if !matches!(step, SearchStep::Done(status) if status == l_Undef) {
                return step;
            }
            if !self.withinBudget() {
                return step;
            }
            state.restart += 1;
            state.conflicts = 0;
        }
    }

    pub(in crate::prop::minisat) fn makeDecision(&mut self, lit: Lit) {
        self.newDecisionLevel();
        self.uncheckedEnqueue(lit, CRef_Undef);
    }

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
        self.cancelUntil(0);
        self.minisat_busy = false;
        status
    }

    pub(in crate::prop::minisat) fn hasPendingLemmas(&self) -> bool {
        !self.lemmas.is_empty()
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

    fn checkGarbage(&mut self) {
        if f64::from(self.ca.wasted()) > f64::from(self.ca.size()) * 0.2 {
            self.garbageCollect();
        }
    }

    fn garbageCollect(&mut self) {
        let mut to = ClauseAllocator::default();
        self.watches.cleanAll(|w| self.ca[w.cref].mark() == 1);
        for i in 0..2 * self.assigns.borrow().len() {
            for w in &mut self.watches[i] {
                self.ca.reloc(&mut w.cref, &mut to);
            }
        }
        for p in &self.trail {
            let reason = &mut self.vardata[p.var() as usize].d_reason;
            if *reason != CRef_Undef {
                self.ca.reloc(reason, &mut to);
            }
        }
        for cr in self
            .clauses_removable
            .iter_mut()
            .chain(&mut self.clauses_persistent)
        {
            self.ca.reloc(cr, &mut to);
        }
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
            self.undoAssignment();
        }
        self.qhead = self.qhead.min(self.trail.len());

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
        self.polarity.truncate(scope.nvars);
        self.seen.truncate(scope.nvars);
        self.model.clear();
        self.d_conflict.clear();
        self.ok = scope.ok;
    }

    fn updateLemmas(&mut self) -> CRef {
        self.spendResource(Resource::LemmaStep);
        let mut lemmas = std::mem::take(&mut self.lemmas);
        let mut backtrackLevel = self.decisionLevel();
        let mut conflict = CRef_Undef;
        for lemma in &mut lemmas {
            sort(&mut lemma.lits, &|x, y| self.lemmaLt(x, y));
            let propagationLevel = match lemma.lits.as_slice() {
                [] => {
                    backtrackLevel = 0;
                    conflict = CRef_Lazy;
                    continue;
                }
                [_] => Some(0),
                [_, second, ..] if self.value(*second) == l_False => self.level(second.var()),
                _ => None,
            };
            let first = lemma.lits[0];
            if let Some(level) = propagationLevel
                && (self.value(first) != l_True || self.level(first.var()) > Some(level))
            {
                backtrackLevel = backtrackLevel.min(level);
            }
        }
        self.cancelUntil(backtrackLevel);

        // A watch made false by another lemma will be processed by propagation.
        let backtrack_index = self.trail.len();
        for lemma in &lemmas {
            let [first, tail @ ..] = lemma.lits.as_slice() else {
                continue;
            };
            let cr = if tail.is_empty() {
                CRef_Undef
            } else {
                let cr = self.ca.alloc(lemma.level, &lemma.lits, lemma.removable);
                if lemma.removable {
                    self.clauses_removable.push(cr);
                } else {
                    self.clauses_persistent.push(cr);
                }
                self.attachClause(cr);
                cr
            };
            if conflict != CRef_Undef || self.value(*first) == l_True {
                continue;
            }
            let is_unit = tail.first().is_none_or(|&second| {
                self.value(second) == l_False
                    && self.vardata[second.var() as usize].d_trail_index < backtrack_index
            });
            if is_unit {
                if self.value(*first) == l_False {
                    conflict = if cr == CRef_Undef { CRef_Lazy } else { cr };
                } else {
                    self.uncheckedEnqueue(*first, cr);
                }
            }
        }
        conflict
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
        // See "MiniSat reports a decision after backtracking over it".
        // eikon clears the assignment level when removing it from the trail.
        self.reason(v) == CRef_Undef && self.level(v).is_some_and(|level| level > 0)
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

    pub fn clause(&self, cr: CRef) -> &Clause {
        &self.ca[cr]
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
        if x > self.falseVar() as usize && !self.order_heap.inHeap(x) {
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

    fn watchIndex(p: Lit) -> usize {
        usize::try_from(p.toInt()).expect("watch requires a regular literal")
    }
}
