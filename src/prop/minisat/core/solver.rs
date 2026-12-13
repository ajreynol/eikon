//! Partial port of src/prop/minisat/core/Solver.{h,cc}: Boolean clause insertion,
//! watched propagation and decision backtracking. User levels, proofs, theory
//! callbacks and search wait for their respective ports.

// Copyright (c) 2003-2006, Niklas Een, Niklas Sorensson
// Copyright (c) 2007-2010, Niklas Sorensson
// MIT license, see licenses/minisat-LICENSE.

use crate::Assert;
use crate::proof::clause_id::{ClauseId, ClauseIdUndef};
use crate::prop::minisat::core::solver_types::{
    CRef, CRef_Undef, Clause, ClauseAllocator, Lit, OccLists, Var, l_False, l_True, l_Undef, lbool,
    lit_Undef, mkLit,
};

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
    watches: OccLists<Watcher>,
    assigns: Vec<lbool>,
    trail: Vec<Lit>,
    trail_lim: Vec<usize>,
    vardata: Vec<VarData>,
    qhead: usize,
    ca: ClauseAllocator,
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
            watches: OccLists::default(),
            assigns: Vec::new(),
            trail: Vec::new(),
            trail_lim: Vec::new(),
            vardata: Vec::new(),
            qhead: 0,
            ca: ClauseAllocator::default(),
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
        for p in self.trail.drain(limit..).rev() {
            let x = p.var() as usize;
            self.assigns[x] = l_Undef;
            self.vardata[x] = VarData::UNASSIGNED;
        }
        self.qhead = limit;
        self.trail_lim.truncate(level);
    }

    fn uncheckedEnqueue(&mut self, p: Lit, from: CRef) {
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

    pub fn trail(&self) -> &[Lit] {
        &self.trail
    }

    fn valueOf(assigns: &[lbool], p: Lit) -> lbool {
        assigns[p.var() as usize] ^ p.sign()
    }

    fn watchIndex(p: Lit) -> usize {
        usize::try_from(p.toInt()).expect("watch requires a regular literal")
    }
}
