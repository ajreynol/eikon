//! Partial port of src/prop/minisat/core/Solver.{h,cc}: Boolean clause insertion,
//! watched propagation, decision selection, and conflict learning. User levels,
//! proofs, theory callbacks and the search loop wait for their respective ports.

// Copyright (c) 2003-2006, Niklas Een, Niklas Sorensson
// Copyright (c) 2007-2010, Niklas Sorensson
// MIT license, see licenses/minisat-LICENSE.

use crate::Assert;
use crate::proof::clause_id::{ClauseId, ClauseIdUndef};
use crate::prop::minisat::core::solver_types::{
    CRef, CRef_Undef, Clause, ClauseAllocator, Lit, OccLists, Var, l_False, l_True, l_Undef, lbool,
    lit_Undef, mkLit,
};
use crate::prop::minisat::mtl::heap::Heap;

struct VarData {
    d_reason: CRef,
    d_level: Option<usize>,
}

impl VarData {
    const UNASSIGNED: Self = Self {
        d_reason: CRef_Undef,
        d_level: None,
    };
}

#[derive(Clone, Copy)]
struct Watcher {
    cref: CRef,
    blocker: Lit,
}

/// The Boolean part of MiniSat. A conflict is local to the current decision
/// trail unless it occurs while adding clauses at the root.
pub struct Solver {
    ok: bool,
    clauses_persistent: Vec<CRef>,
    clauses_removable: Vec<CRef>,
    cla_inc: f64,
    activity: Vec<f64>,
    var_inc: f64,
    watches: OccLists<Watcher>,
    assigns: Vec<lbool>,
    polarity: Vec<bool>,
    trail: Vec<Lit>,
    trail_lim: Vec<usize>,
    vardata: Vec<VarData>,
    qhead: usize,
    order_heap: Heap,
    ca: ClauseAllocator,
    seen: Vec<bool>,
    analyze_stack: Vec<Lit>,
    analyze_toclear: Vec<Lit>,
}

impl Default for Solver {
    fn default() -> Self {
        Self::new()
    }
}

impl Solver {
    pub fn new() -> Self {
        let mut solver = Self {
            ok: true,
            clauses_persistent: Vec::new(),
            clauses_removable: Vec::new(),
            cla_inc: 1.0,
            activity: Vec::new(),
            var_inc: 1.0,
            watches: OccLists::default(),
            assigns: Vec::new(),
            polarity: Vec::new(),
            trail: Vec::new(),
            trail_lim: Vec::new(),
            vardata: Vec::new(),
            qhead: 0,
            order_heap: Heap::default(),
            ca: ClauseAllocator::default(),
            seen: Vec::new(),
            analyze_stack: Vec::new(),
            analyze_toclear: Vec::new(),
        };
        let varTrue = solver.newVar();
        let varFalse = solver.newVar();
        solver.uncheckedEnqueue(mkLit(varTrue, false), CRef_Undef);
        solver.uncheckedEnqueue(mkLit(varFalse, true), CRef_Undef);
        solver
    }

    pub fn newVar(&mut self) -> Var {
        let v = Var::try_from(self.assigns.len()).expect("MiniSat variable index fits in Var");
        assert!(v <= Var::MAX / 2, "MiniSat literal space exhausted");
        self.watches.init(Self::watchIndex(mkLit(v, true)));
        self.assigns.push(l_Undef);
        self.vardata.push(VarData::UNASSIGNED);
        self.activity.push(0.0);
        self.seen.push(false);
        self.polarity.push(v != self.falseVar());
        self.insertVarOrder(v as usize);
        v
    }

    pub fn trueVar(&self) -> Var {
        0
    }

    pub fn falseVar(&self) -> Var {
        1
    }

    pub fn addClause(&mut self, lits: &[Lit], id: &mut ClauseId) -> bool {
        self.addClause_(&mut lits.to_vec(), id)
    }

    pub(in crate::prop::minisat) fn addClause_(
        &mut self,
        ps: &mut Vec<Lit>,
        id: &mut ClauseId,
    ) -> bool {
        if !self.ok {
            return false;
        }
        assert_eq!(self.decisionLevel(), 0, "clauses are added at the root");
        ps.sort_unstable();
        let mut previous = lit_Undef;
        let mut kept = 0;
        for i in 0..ps.len() {
            let p = ps[i];
            let value = self.value(p);
            if p == !previous || value == l_True {
                *id = ClauseIdUndef;
                return true;
            }
            if p == previous || value == l_False {
                continue;
            }
            ps[kept] = p;
            kept += 1;
            previous = p;
        }
        ps.truncate(kept);

        match ps.as_slice() {
            [] => self.ok = false,
            &[p] => {
                self.uncheckedEnqueue(p, CRef_Undef);
                self.ok = self.propagateBool() == CRef_Undef;
            }
            // Every surviving literal is unassigned at the root here. The
            // reference lemma ordering therefore keeps the literal order.
            _ => {
                let cr = self.ca.alloc(0, ps, false);
                self.clauses_persistent.push(cr);
                self.attachClause(cr);
            }
        }
        self.ok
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

    /// Restore assignments through `level`. Watches remain valid when
    /// assigned literals become unassigned.
    pub fn cancelUntil(&mut self, level: usize) {
        if level >= self.decisionLevel() {
            return;
        }
        let limit = self.trail_lim[level];
        while self.trail.len() > limit {
            let p = self
                .trail
                .pop()
                .expect("assigned literal above the backtrack level");
            let x = p.var() as usize;
            self.assigns[x] = l_Undef;
            self.vardata[x] = VarData::UNASSIGNED;
            // MiniSat's default full phase saving keeps the last polarity.
            self.polarity[x] = p.sign();
            self.insertVarOrder(x);
        }
        self.qhead = limit;
        self.trail_lim.truncate(level);
    }

    /// Pick a decision in MiniSat's activity order. The caller enqueues the
    /// result at a new decision level. `lit_Undef` means the heap is exhausted.
    pub fn pickBranchLit(&mut self) -> Lit {
        // Random decisions and random polarities are disabled in safe mode.
        while !self.order_heap.empty() {
            let next = self
                .order_heap
                .removeMin(|a, b| self.activity[a] > self.activity[b]);
            if self.assigns[next] == l_Undef {
                return mkLit(next as Var, self.polarity[next]);
            }
        }
        lit_Undef
    }

    /// Resolve the conflict back through the trail to the first unique
    /// implication point. The complement of that assignment asserts the
    /// learned clause after backtracking to its second-highest decision level.
    fn analyze(&mut self, mut confl: CRef) -> (Vec<Lit>, usize) {
        let mut out_learnt = vec![lit_Undef];
        let mut pathC = 0;
        let mut index = self.trail.len();
        let mut skip = 0;
        loop {
            if self.ca[confl].removable() {
                self.claBumpActivity(confl);
            }
            for j in skip..self.ca[confl].size() {
                let q = self.ca[confl][j];
                let var = q.var();
                let x = var as usize;
                let level = self.level(var).expect("conflict literal is assigned");
                if !self.seen[x] && level > 0 {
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
        self.analyze_toclear.extend_from_slice(&out_learnt);
        let abstract_levels = out_learnt[1..]
            .iter()
            .fold(0, |mask, p| mask | self.abstractLevel(p.var()));
        let mut kept = 1;
        for i in 1..out_learnt.len() {
            let p = out_learnt[i];
            if self.reason(p.var()) == CRef_Undef || !self.litRedundant(p, abstract_levels) {
                out_learnt[kept] = p;
                kept += 1;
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
        (out_learnt, backtrack_level)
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

    fn uncheckedEnqueue(&mut self, p: Lit, from: CRef) {
        Assert!(self.value(p) == l_Undef);
        let x = p.var() as usize;
        self.assigns[x] = lbool::from(!p.sign());
        self.vardata[x] = VarData {
            d_reason: from,
            d_level: Some(self.decisionLevel()),
        };
        self.trail.push(p);
    }

    /// Propagate every queued literal, or return the first conflicting clause.
    /// After a conflict, the caller must backtrack before propagating again.
    pub fn propagateBool(&mut self) -> CRef {
        self.watches.cleanAll(|w| self.ca[w.cref].mark() == 1);
        while let Some(&p) = self.trail.get(self.qhead) {
            self.qhead += 1;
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
                let first_value = Self::valueOf(&self.assigns, first);
                if first != blocker && first_value == l_True {
                    ws[kept] = w;
                    kept += 1;
                    continue;
                }

                if let Some(k) =
                    (2..c.size()).find(|&k| Self::valueOf(&self.assigns, c[k]) != l_False)
                {
                    c.swap(1, k);
                    let new_index = Self::watchIndex(!c[1]);
                    Assert!(new_index != index);
                    self.watches[new_index].push(w);
                    continue;
                }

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
        assert_ne!(confl, CRef_Undef, "propagation must return a conflict");
        Assert!(self.ca[confl].iter().all(|&p| self.value(p) == l_False));
        if self.decisionLevel() == 0 {
            self.ok = false;
            return None;
        }

        let (learnt_clause, backtrack_level) = self.analyze(confl);
        self.cancelUntil(backtrack_level);
        let cr = if learnt_clause.len() == 1 {
            CRef_Undef
        } else {
            // All clauses are at user level zero in the Boolean core.
            let cr = self.ca.alloc(0, &learnt_clause, true);
            self.clauses_removable.push(cr);
            self.attachClause(cr);
            self.claBumpActivity(cr);
            cr
        };
        self.uncheckedEnqueue(learnt_clause[0], cr);
        self.var_inc *= 1.0 / 0.95;
        self.cla_inc *= 1.0 / 0.999;
        Some(learnt_clause)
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
    }

    pub fn decisionLevel(&self) -> usize {
        self.trail_lim.len()
    }

    pub fn value(&self, p: Lit) -> lbool {
        Self::valueOf(&self.assigns, p)
    }

    pub fn level(&self, v: Var) -> Option<usize> {
        self.vardata[v as usize].d_level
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

    fn insertVarOrder(&mut self, x: usize) {
        if x > self.falseVar() as usize && !self.order_heap.inHeap(x) {
            self.order_heap
                .insert(x, |a, b| self.activity[a] > self.activity[b]);
        }
    }

    fn varBumpActivity(&mut self, x: usize) {
        self.activity[x] += self.var_inc;
        if self.activity[x] > 1e100 {
            for score in &mut self.activity {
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

    fn valueOf(assigns: &[lbool], p: Lit) -> lbool {
        assigns[p.var() as usize] ^ p.sign()
    }

    fn watchIndex(p: Lit) -> usize {
        usize::try_from(p.toInt()).expect("watch requires a regular literal")
    }
}
