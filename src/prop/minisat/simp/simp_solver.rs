//! Port of src/prop/minisat/simp/SimpSolver.{h,cc}: variable elimination
//! and subsumption before a search that is not incremental and produces
//! neither proofs nor unsat cores, and the model of the eliminated variables.
//! Safe mode reaches less than the class has:
//! - `--minisat-simplification` and `--minisat-dump-dimacs` are expert
//!   options, which safe mode refuses. The mode is `all`, or `clause-elim`,
//!   which SetDefaults sets for models and for logics other than the basic
//!   ones, and which eliminates no variable. It is never `none`. `solve_`
//!   writes no DIMACS, and `toDimacs` is compiled out (`#if 0`).
//! - MiniSat's own options are never parsed in cvc5, so `asymm` and `rcheck`
//!   are false, `grow` 0, `cl-lim` 20, `sub-lim` 1000 and `simp-gc-frac` 0.5.
//!   `asymm`, `asymmVar` and `implied` are not ported, nor the branches for
//!   a limit of -1.
//! - cvc5 calls `solve_` with `turn_off_simp` false, so `eliminate` never
//!   frees its structures or turns simplification off.
//! - `substitute`, the `addClause` overloads for up to three literals,
//!   `addEmptyClause` and the `solve` overloads for up to three assumptions
//!   have no callers.
//! - The statistics `merges`, `asymm_lits` and `eliminated_vars`, the unused
//!   `elimorder`, and the progress lines printed under `-v` are not ported
//!   (cvc5-changes.md, "MiniSat writes its progress table to standard
//!   output").
//!
//! cvc5's SimpSolver derives from Solver. Here it holds the solver as `base`
//! and dereferences to it. Solver's `garbageCollect` is virtual and
//! SimpSolver's overrides it; where Solver's own code calls it (in
//! `simplify` and `reduceDB`), the solver returns to its caller, and this
//! class collects (docs/porting.md, "MiniSat clause storage").

// Copyright (c) 2006,      Niklas Een, Niklas Sorensson
// Copyright (c) 2007-2010, Niklas Sorensson
// MIT license, see licenses/minisat-LICENSE.

use std::ops::{Deref, DerefMut};
use std::rc::Rc;
use std::sync::atomic::Ordering;

use crate::options::prop_options::MinisatSimpMode;
use crate::proof::clause_id::{ClauseId, ClauseIdUndef};
use crate::prop::minisat::core::solver::{SearchState, SearchStep, Solver};
use crate::prop::minisat::core::solver_types::{
    CRef, CRef_Undef, Clause, ClauseAllocator, Lit, OccLists, Var, l_False, l_True, l_Undef, lbool,
    lit_Error, lit_Undef, mkLit, toLit,
};
use crate::prop::minisat::mtl::alg::{find, remove};
use crate::prop::minisat::mtl::heap::Heap;
use crate::prop::minisat::mtl::queue::Queue;
use crate::prop::prop_proof_manager::PropPfManager;
use crate::{AlwaysAssert, Assert};

pub struct SimpSolver {
    base: Solver,
    /// `options().prop.minisatSimpMode`, which cvc5 reads where it is used.
    minisatSimpMode: MinisatSimpMode,

    // Mode of operation:
    /// Allow a variable elimination step to grow by a number of clauses.
    grow: usize,
    /// Variables are not eliminated if it produces a resolvent with a length
    /// above this limit.
    clause_lim: usize,
    /// Do not check if subsumption against a clause larger than this.
    subsumption_lim: usize,
    /// A different limit for when to issue a GC during simplification (Also
    /// see 'garbage_frac').
    simp_garbage_frac: f64,

    // Solver state:
    use_simplification: bool,
    elimclauses: Vec<u32>,
    touched: Vec<bool>,
    occurs: OccLists<CRef>,
    n_occ: Vec<i32>,
    elim_heap: Heap,
    subsumption_queue: Queue<CRef>,
    frozen: Vec<bool>,
    eliminated: Vec<bool>,
    bwdsub_assigns: usize,
    n_touched: usize,

    // Temporaries:
    bwdsub_tmpunit: CRef,

    // The locals of solve_(), kept across the callbacks of a search.
    do_simp: bool,
    extra_frozen: Vec<Var>,
}

/// ElimLt: the elimination heap's order, by the product of the occurrences
/// of both literals of a variable, then by the variable. cvc5 stores each
/// 64-bit product in an `int`, so this compares the low 32 bits as signed.
fn ElimLt(n_occ: &[i32], x: usize, y: usize) -> bool {
    let cost = |v: usize| {
        (n_occ[mkLit(v as Var, false).toInt() as usize] as u64)
            .wrapping_mul(n_occ[(!mkLit(v as Var, false)).toInt() as usize] as u64)
    };
    let c_x = cost(x) as i32;
    let c_y = cost(y) as i32;
    c_x < c_y || (c_x == c_y && x < y)
}

/// ClauseDeleted
fn ClauseDeleted(ca: &ClauseAllocator, cr: CRef) -> bool {
    ca[cr].mark() == 1
}

impl Deref for SimpSolver {
    type Target = Solver;

    fn deref(&self) -> &Solver {
        &self.base
    }
}

impl DerefMut for SimpSolver {
    fn deref_mut(&mut self) -> &mut Solver {
        &mut self.base
    }
}

impl SimpSolver {
    /// `base` is the solver that cvc5's constructor makes first, with
    /// `enableIncremental` in it. Simplification is on unless the solver is
    /// incremental or unsat cores or proofs are produced; cvc5 also checks
    /// that the mode is not `none`.
    pub fn new(
        base: Solver,
        minisatSimpMode: MinisatSimpMode,
        produceUnsatCores: bool,
        produceProofs: bool,
    ) -> Self {
        Assert!(minisatSimpMode != MinisatSimpMode::NONE);
        let use_simplification = !base.incremental() && !produceUnsatCores && !produceProofs;
        let mut solver = Self {
            base,
            minisatSimpMode,
            grow: 0,
            clause_lim: 20,
            subsumption_lim: 1000,
            simp_garbage_frac: 0.5,
            use_simplification,
            elimclauses: Vec::new(),
            touched: Vec::new(),
            occurs: OccLists::default(),
            n_occ: Vec::new(),
            elim_heap: Heap::default(),
            subsumption_queue: Queue::new(),
            frozen: Vec::new(),
            eliminated: Vec::new(),
            bwdsub_assigns: 0,
            n_touched: 0,
            bwdsub_tmpunit: 0,
            do_simp: false,
            extra_frozen: Vec::new(),
        };
        // NOTE: must happen before allocating the dummy clause below.
        solver.base.ca.extra_clause_field = true;
        solver.bwdsub_tmpunit = solver.base.ca.alloc(0, &[lit_Undef], false);
        // cvc5 clears `remove_satisfied`, which Solver::simplify reads.
        // add the initialization for all the internal variables
        for i in solver.frozen.len()..solver.nVars() {
            solver.frozen.push(true);
            solver.eliminated.push(false);
            if solver.use_simplification {
                solver.n_occ.push(0);
                solver.n_occ.push(0);
                solver.occurs.init(i);
                solver.touched.push(false);
                let n_occ = &solver.n_occ;
                solver.elim_heap.insert(i, |x, y| ElimLt(n_occ, x, y));
            }
        }
        solver
    }

    pub fn isEliminated(&self, v: Var) -> bool {
        self.eliminated[v as usize]
    }

    fn updateElimHeap(&mut self, v: Var) {
        Assert!(self.use_simplification);
        let x = v as usize;
        // if (!frozen[v] && !isEliminated(v) && value(v) == l_Undef)
        if self.elim_heap.inHeap(x)
            || (!self.frozen[x] && !self.isEliminated(v) && self.value(mkLit(v, false)) == l_Undef)
        {
            let n_occ = &self.n_occ;
            self.elim_heap.update(x, |x, y| ElimLt(n_occ, x, y));
        }
    }

    pub fn addClause(&mut self, ps: &[Lit], removable: bool, id: &mut ClauseId) -> bool {
        self.addClause_(&mut ps.to_vec(), removable, id)
    }

    /// If a variable is frozen it will not be eliminated.
    pub fn setFrozen(&mut self, v: Var, b: bool) {
        self.frozen[v as usize] = b;
        if self.use_simplification && !b {
            self.updateElimHeap(v);
        }
    }

    /// The solver can always return unknown due to resource limiting.
    pub fn solve(&mut self, assumps: &[Lit]) -> lbool {
        self.budgetOff();
        self.solveLimited(assumps)
    }

    /// cvc5's solveLimited, for the solver without a theory proxy, which
    /// has no counterpart in cvc5. It returns to the root level, as
    /// Solver::solveLimited does.
    pub fn solveLimited(&mut self, assumps: &[Lit]) -> lbool {
        assert!(
            self.theoryProxy().is_none(),
            "the MiniSat adapter drives theory checks"
        );
        self.cancelUntil(0);
        let Some(mut state) = self.startSearch(assumps) else {
            return l_False;
        };
        let result = loop {
            match self.advanceSearch(assumps, &mut state) {
                SearchStep::Done(status) => break self.finishSearch(status),
                SearchStep::Decision => {
                    let next = self.pickBranchLit();
                    if next == lit_Undef {
                        break self.finishSearch(l_True);
                    }
                    self.branch(&mut state, next);
                }
                SearchStep::GarbageCollect
                | SearchStep::TheoryCheck(_)
                | SearchStep::Backtrack
                | SearchStep::Restart => unreachable!("standalone Boolean search"),
            }
        };
        self.cancelUntil(0);
        self.endSearch();
        result
    }

    /// `use_rcheck` is always false (above).
    pub fn attachProofManager(&mut self, ppm: &Rc<PropPfManager>) {
        AlwaysAssert!(!self.use_simplification);
        self.base.attachProofManager(ppm);
    }

    /// cvc5's defaults: positive polarity, a decision variable, no theory
    /// atom, and one that can be eliminated.
    pub fn newVar(
        &mut self,
        sign: Option<bool>,
        dvar: Option<bool>,
        isTheoryAtom: Option<bool>,
        canErase: Option<bool>,
    ) -> Var {
        let v = self.base.newVar(sign, dvar, isTheoryAtom);
        if self.use_simplification {
            self.frozen.push(!canErase.unwrap_or(true));
            self.eliminated.push(false);
            self.n_occ.push(0);
            self.n_occ.push(0);
            self.occurs.init(v as usize);
            self.touched.push(false);
            let n_occ = &self.n_occ;
            self.elim_heap
                .insert(v as usize, |x, y| ElimLt(n_occ, x, y));
        }
        v
    }

    /// The start of cvc5's solve_(): freeze the assumptions and eliminate,
    /// then Solver::solve_(). None is its `l_False` before the search.
    pub(in crate::prop::minisat) fn startSearch(
        &mut self,
        assumptions: &[Lit],
    ) -> Option<SearchState> {
        Assert!(self.decisionLevel() == 0);
        self.extra_frozen.clear();
        let mut result = true;
        self.do_simp = self.use_simplification;
        if self.do_simp {
            // Assumptions must be temporarily frozen to run variable
            // elimination:
            for p in assumptions {
                let v = p.var();
                // If an assumption has been eliminated, remember it.
                Assert!(!self.isEliminated(v));
                if !self.frozen[v as usize] {
                    // Freeze and store.
                    self.setFrozen(v, true);
                    self.extra_frozen.push(v);
                }
            }
            result = self.eliminate();
        }
        let state = if result {
            self.base.startSearch()
        } else {
            None
        };
        if state.is_none() {
            self.unfreeze();
        }
        state
    }

    /// Solver's search, which collects garbage with this class's
    /// garbageCollect().
    pub(in crate::prop::minisat) fn advanceSearch(
        &mut self,
        assumptions: &[Lit],
        state: &mut SearchState,
    ) -> SearchStep {
        loop {
            match self.base.advanceSearch(assumptions, state) {
                SearchStep::GarbageCollect => self.garbageCollect(),
                step => return step,
            }
        }
    }

    /// The end of cvc5's solve_(): Solver::solve_()'s, the model of the
    /// eliminated variables, and the assumptions unfrozen.
    pub(in crate::prop::minisat) fn finishSearch(&mut self, status: lbool) -> lbool {
        let result = self.base.finishSearch(status);
        if result == l_True {
            self.extendModel();
        }
        self.unfreeze();
        result
    }

    fn unfreeze(&mut self) {
        if self.do_simp {
            // Unfreeze the assumptions that were frozen:
            for v in std::mem::take(&mut self.extra_frozen) {
                self.setFrozen(v, false);
            }
        }
    }

    pub(in crate::prop::minisat) fn addClause_(
        &mut self,
        ps: &mut Vec<Lit>,
        removable: bool,
        id: &mut ClauseId,
    ) -> bool {
        if self.use_simplification {
            for p in ps.iter() {
                Assert!(!self.isEliminated(p.var()));
            }
        }

        let nclauses = self.clauses_persistent.len();

        if !self.base.addClause_(ps, removable, id) {
            return false;
        }

        if self.use_simplification && self.clauses_persistent.len() == nclauses + 1 {
            let cr = *self
                .clauses_persistent
                .last()
                .expect("the clause just added");
            // NOTE: the clause is added to the queue immediately and then
            // again during 'gatherTouchedClauses()'. If nothing happens
            // in between, it will only be checked once. Otherwise, it may
            // be checked twice unnecessarily. This is an unfortunate
            // consequence of how backward subsumption is used to mimic
            // forward subsumption.
            self.subsumption_queue.insert(cr);
            for i in 0..self.base.ca[cr].size() {
                let p = self.base.ca[cr][i];
                let v = p.var() as usize;
                self.occurs[v].push(cr);
                self.n_occ[p.toInt() as usize] += 1;
                self.touched[v] = true;
                self.n_touched += 1;
                if self.elim_heap.inHeap(v) {
                    let n_occ = &self.n_occ;
                    self.elim_heap.increase(v, |x, y| ElimLt(n_occ, x, y));
                }
            }
        }
        true
    }

    fn removeClause(&mut self, cr: CRef) {
        if self.use_simplification {
            for i in 0..self.base.ca[cr].size() {
                let p = self.base.ca[cr][i];
                self.n_occ[p.toInt() as usize] -= 1;
                self.updateElimHeap(p.var());
                self.occurs.smudge(p.var() as usize);
            }
        }
        self.base.removeClause(cr);
    }

    fn strengthenClause(&mut self, cr: CRef, l: Lit) -> bool {
        Assert!(self.decisionLevel() == 0);
        Assert!(self.use_simplification);

        // FIX: this is too inefficient but would be nice to have (properly
        // implemented) if (!find(subsumption_queue, &c))
        self.subsumption_queue.insert(cr);

        if self.base.ca[cr].size() == 2 {
            self.removeClause(cr);
            self.base.ca[cr].strengthen(l);
        } else {
            self.base.detachClause(cr, Some(true));
            self.base.ca[cr].strengthen(l);
            self.base.attachClause(cr);
            remove(&mut self.occurs[l.var() as usize], &cr);
            self.n_occ[l.toInt() as usize] -= 1;
            self.updateElimHeap(l.var());
        }

        if self.base.ca[cr].size() == 1 {
            let p = self.base.ca[cr][0];
            // cvc5's propagate(CHECK_WITHOUT_THEORY) outside search
            // (Solver::addClause_).
            self.enqueue(p) && self.propagateBool() == CRef_Undef
        } else {
            true
        }
    }

    /// Returns FALSE if clause is always satisfied ('out_clause' should not
    /// be used).
    fn merge(_ps: &Clause, _qs: &Clause, v: Var, out_clause: &mut Vec<Lit>) -> bool {
        out_clause.clear();

        let ps_smallest = _ps.size() < _qs.size();
        let ps = if ps_smallest { _qs } else { _ps };
        let qs = if ps_smallest { _ps } else { _qs };

        'next: for &q in qs.iter() {
            if q.var() != v {
                for &p in ps.iter() {
                    if p.var() == q.var() {
                        if p == !q {
                            return false;
                        }
                        continue 'next;
                    }
                }
                out_clause.push(q);
            }
        }

        for &p in ps.iter() {
            if p.var() != v {
                out_clause.push(p);
            }
        }

        true
    }

    /// Returns FALSE if clause is always satisfied.
    fn merge_size(_ps: &Clause, _qs: &Clause, v: Var, size: &mut usize) -> bool {
        let ps_smallest = _ps.size() < _qs.size();
        let ps = if ps_smallest { _qs } else { _ps };
        let qs = if ps_smallest { _ps } else { _qs };

        *size = ps.size() - 1;

        'next: for &q in qs.iter() {
            if q.var() != v {
                for &p in ps.iter() {
                    if p.var() == q.var() {
                        if p == !q {
                            return false;
                        }
                        continue 'next;
                    }
                }
                *size += 1;
            }
        }

        true
    }

    fn gatherTouchedClauses(&mut self) {
        if self.n_touched == 0 {
            return;
        }

        let ca = &mut self.base.ca;
        for i in 0..self.subsumption_queue.size() {
            let cr = self.subsumption_queue[i];
            if ca[cr].mark() == 0 {
                ca[cr].setMark(2);
            }
        }

        for i in 0..self.touched.len() {
            if self.touched[i] {
                let cs = self.occurs.lookup(i, |&cr| ClauseDeleted(ca, cr));
                for &cr in cs.iter() {
                    if ca[cr].mark() == 0 {
                        self.subsumption_queue.insert(cr);
                        ca[cr].setMark(2);
                    }
                }
                self.touched[i] = false;
            }
        }

        for i in 0..self.subsumption_queue.size() {
            let cr = self.subsumption_queue[i];
            if ca[cr].mark() == 2 {
                ca[cr].setMark(0);
            }
        }

        self.n_touched = 0;
    }

    /// Backward subsumption + backward subsumption resolution
    fn backwardSubsumptionCheck(&mut self) -> bool {
        Assert!(self.decisionLevel() == 0);

        while self.subsumption_queue.size() > 0 || self.bwdsub_assigns < self.trail.len() {
            // Empty subsumption queue and return immediately on
            // user-interrupt:
            if self.asynch_interrupt.load(Ordering::Relaxed) {
                self.subsumption_queue.clear();
                self.bwdsub_assigns = self.trail.len();
                break;
            }

            // Check top-level assignments by creating a dummy clause and
            // placing it in the queue:
            if self.subsumption_queue.size() == 0 && self.bwdsub_assigns < self.trail.len() {
                let l = self.trail[self.bwdsub_assigns];
                self.bwdsub_assigns += 1;
                let tmpunit = &mut self.base.ca[self.bwdsub_tmpunit];
                tmpunit[0] = l;
                tmpunit.calcAbstraction();
                self.subsumption_queue.insert(self.bwdsub_tmpunit);
            }

            let cr = self.subsumption_queue.peek();
            self.subsumption_queue.pop();

            if self.base.ca[cr].mark() != 0 {
                continue;
            }

            Assert!(
                self.base.ca[cr].size() > 1 || self.value(self.base.ca[cr][0]) == l_True,
                "Unit-clauses should have been propagated before this point."
            );

            // Find best variable to scan:
            let c = &self.base.ca[cr];
            let mut best = c[0].var() as usize;
            for &p in &c[1..] {
                if self.occurs[p.var() as usize].len() < self.occurs[best].len() {
                    best = p.var() as usize;
                }
            }

            // Search all candidates:
            let ca = &self.base.ca;
            self.occurs.lookup(best, |&cr| ClauseDeleted(ca, cr));
            let mut j = 0;
            while j < self.occurs[best].len() {
                if self.base.ca[cr].mark() != 0 {
                    break;
                }
                let candidate = self.occurs[best][j];
                if self.base.ca[candidate].mark() == 0
                    && candidate != cr
                    && self.base.ca[candidate].size() < self.subsumption_lim
                {
                    let l = self.base.ca[cr].subsumes(&self.base.ca[candidate]);

                    if l == lit_Undef {
                        self.removeClause(candidate);
                    } else if l != lit_Error {
                        if !self.strengthenClause(candidate, !l) {
                            return false;
                        }

                        // Did current candidate get deleted from cs? Then
                        // check candidate at index j again:
                        if l.var() as usize == best {
                            continue;
                        }
                    }
                }
                j += 1;
            }
        }

        true
    }

    fn eliminateVar(&mut self, v: Var) -> bool {
        let x = v as usize;
        Assert!(!self.frozen[x]);
        Assert!(!self.isEliminated(v));
        Assert!(self.value(mkLit(v, false)) == l_Undef);

        // Split the occurrences into positive and negative:
        //
        let ca = &self.base.ca;
        let cls = self.occurs.lookup(x, |&cr| ClauseDeleted(ca, cr)).clone();
        let (mut pos, mut neg) = (Vec::new(), Vec::new());
        for &cr in &cls {
            if find(&ca[cr], &mkLit(v, false)) {
                pos.push(cr);
            } else {
                neg.push(cr);
            }
        }

        // Check whether the increase in number of clauses stays within the
        // allowed ('grow'). Moreover, no clause must exceed the limit on the
        // maximal clause size (if it is set):
        //
        let mut cnt = 0;
        let mut clause_size = 0;

        for &p in &pos {
            for &n in &neg {
                if Self::merge_size(&ca[p], &ca[n], v, &mut clause_size) {
                    cnt += 1;
                    if cnt > cls.len() + self.grow || clause_size > self.clause_lim {
                        return true;
                    }
                }
            }
        }

        // Delete and store old clauses:
        self.eliminated[x] = true;
        self.base.setDecisionVar(v, false);

        if pos.len() > neg.len() {
            for &cr in &neg {
                mkElimClause(&mut self.elimclauses, v, &self.base.ca[cr]);
            }
            mkElimClause_lit(&mut self.elimclauses, mkLit(v, false));
        } else {
            for &cr in &pos {
                mkElimClause(&mut self.elimclauses, v, &self.base.ca[cr]);
            }
            mkElimClause_lit(&mut self.elimclauses, !mkLit(v, false));
        }

        for &cr in &cls {
            self.removeClause(cr);
        }

        let mut id: ClauseId = ClauseIdUndef;
        // Produce clauses in cross product:
        let mut resolvent = Vec::new();
        for &p in &pos {
            for &n in &neg {
                // cvc5 reads `ca[pos[neg[j]]]` for the second clause, which
                // it never reaches: every clause in an occurrence list is
                // persistent, so the first is not removable
                // (cvc5-changes.md, "SimpSolver indexes the positive
                // occurrences with a clause reference").
                let removable = self.base.ca[p].removable() && self.base.ca[n].removable();
                if Self::merge(&self.base.ca[p], &self.base.ca[n], v, &mut resolvent)
                    && !self.addClause_(&mut resolvent, removable, &mut id)
                {
                    return false;
                }
            }
        }

        // Free occurs list for this variable:
        self.occurs[x] = Vec::new();

        // Free watchers lists for this variable, if possible:
        for p in [mkLit(v, false), !mkLit(v, false)] {
            let ws = &mut self.base.watches[Solver::watchIndex(p)];
            if ws.is_empty() {
                *ws = Vec::new();
            }
        }

        self.backwardSubsumptionCheck()
    }

    fn extendModel(&mut self) {
        let elimclauses = &self.elimclauses;
        let mut i = elimclauses.len() as isize - 1;
        while i > 0 {
            let mut j = elimclauses[i as usize] as isize;
            i -= 1;
            let mut satisfied = false;
            while j > 1 {
                if self.base.modelValue(toLit(elimclauses[i as usize] as i32)) != l_False {
                    satisfied = true;
                    break;
                }
                j -= 1;
                i -= 1;
            }
            if !satisfied {
                let x = toLit(elimclauses[i as usize] as i32);
                self.base.model[x.var() as usize] = lbool::from(!x.sign());
            }
            i -= j;
        }
    }

    /// Perform variable elimination based simplification.
    fn eliminate(&mut self) -> bool {
        // Solver::simplify(), which first propagates as
        // propagate(CHECK_WITHOUT_THEORY) does on the clauses, and collects
        // garbage through the virtual garbageCollect(). The units of the
        // true and false variables have not been propagated yet.
        if !self.ok || self.base.propagateBool() != CRef_Undef {
            self.ok = false;
            return false;
        }
        if self.base.simplify() {
            self.garbageCollect();
        }
        Assert!(self.use_simplification);

        // Main simplification loop:
        //
        'cleanup: {
            while self.n_touched > 0
                || self.bwdsub_assigns < self.trail.len()
                || self.elim_heap.size() > 0
            {
                self.gatherTouchedClauses();

                if (self.subsumption_queue.size() > 0 || self.bwdsub_assigns < self.trail.len())
                    && !self.backwardSubsumptionCheck()
                {
                    self.ok = false;
                    break 'cleanup;
                }

                // Empty elim_heap and return immediately on user-interrupt:
                if self.asynch_interrupt.load(Ordering::Relaxed) {
                    Assert!(self.bwdsub_assigns == self.trail.len());
                    Assert!(self.subsumption_queue.size() == 0);
                    Assert!(self.n_touched == 0);
                    self.elim_heap.clear();
                    break 'cleanup;
                }

                while !self.elim_heap.empty() {
                    let n_occ = &self.n_occ;
                    let elim = self.elim_heap.removeMin(|x, y| ElimLt(n_occ, x, y)) as Var;

                    if self.asynch_interrupt.load(Ordering::Relaxed) {
                        break;
                    }

                    if self.isEliminated(elim) || self.value(mkLit(elim, false)) != l_Undef {
                        continue;
                    }

                    // At this point, the variable may have been set by
                    // assymetric branching, so check it again. Also, don't
                    // eliminate frozen variables:
                    if self.minisatSimpMode != MinisatSimpMode::CLAUSE_ELIM
                        && self.value(mkLit(elim, false)) == l_Undef
                        && !self.frozen[elim as usize]
                        && !self.eliminateVar(elim)
                    {
                        self.ok = false;
                        break 'cleanup;
                    }

                    if self.checkGarbage(Some(self.simp_garbage_frac)) {
                        self.garbageCollect();
                    }
                }

                Assert!(self.subsumption_queue.size() == 0);
            }
        }
        // cleanup:
        // Cheaper cleanup:
        self.cleanUpClauses();
        if self.checkGarbage(None) {
            self.garbageCollect();
        }

        self.ok
    }

    fn cleanUpClauses(&mut self) {
        let ca = &self.base.ca;
        self.occurs.cleanAll(|&cr| ClauseDeleted(ca, cr));
        self.base
            .clauses_persistent
            .retain(|&cr| ca[cr].mark() == 0);
    }

    //=========================================================================
    // Garbage Collection methods:

    fn relocAll(&mut self, to: &mut ClauseAllocator) {
        if !self.use_simplification {
            return;
        }

        // All occurs lists:
        //
        for i in 0..self.nVars() {
            for cr in &mut self.occurs[i] {
                self.base.ca.reloc(cr, to);
            }
        }

        // Subsumption queue:
        //
        for i in 0..self.subsumption_queue.size() {
            self.base.ca.reloc(&mut self.subsumption_queue[i], to);
        }

        // Temporary clause:
        //
        self.base.ca.reloc(&mut self.bwdsub_tmpunit, to);
    }

    pub(in crate::prop::minisat) fn garbageCollect(&mut self) {
        // Initialize the next region to a size corresponding to the
        // estimated utilization degree. This is not precise but should avoid
        // some unnecessary reallocations for the new region:
        let mut to = ClauseAllocator::default();

        self.cleanUpClauses();
        // NOTE: this is important to keep (or lose) the extra fields.
        to.extra_clause_field = self.base.ca.extra_clause_field;
        self.relocAll(&mut to);
        self.base.relocAll(&mut to);
        to.moveTo(&mut self.base.ca);
    }
}

fn mkElimClause_lit(elimclauses: &mut Vec<u32>, x: Lit) {
    elimclauses.push(x.toInt() as u32);
    elimclauses.push(1);
}

fn mkElimClause(elimclauses: &mut Vec<u32>, v: Var, c: &Clause) {
    let first = elimclauses.len();
    let mut v_pos = None;

    // Copy clause to elimclauses-vector. Remember position where the
    // variable 'v' occurs:
    for (i, &p) in c.iter().enumerate() {
        elimclauses.push(p.toInt() as u32);
        if p.var() == v {
            v_pos = Some(i + first);
        }
    }
    let v_pos = v_pos.expect("the eliminated variable occurs in its clause");

    // Swap the first literal with the 'v' literal, so that the literal
    // containing 'v' will occur first in the clause:
    elimclauses.swap(v_pos, first);

    // Store the length of the clause last:
    elimclauses.push(c.size() as u32);
}
