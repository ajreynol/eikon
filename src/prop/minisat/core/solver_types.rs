//! Port of src/prop/minisat/core/SolverTypes.h and ClauseAllocator::reloc in
//! Solver.cc. The SAT proof manager's clause map awaits its callers.

// Copyright (c) 2003-2006, Niklas Een, Niklas Sorensson
// Copyright (c) 2007-2010, Niklas Sorensson
// MIT license, see licenses/minisat-LICENSE.

use std::fmt;
use std::ops::{BitAnd, BitOr, BitXor, Deref, DerefMut, Index, IndexMut, Not};

use crate::Assert;
use crate::util::hash::HashMap;

pub type Var = i32;
pub const var_Undef: Var = -1;

/// The signed encoding puts the two polarities of each variable next to each
/// other, including the two special literals for the undefined variable.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Lit {
    x: i32,
}

pub const fn mkLit(var: Var, sign: bool) -> Lit {
    toLit((var << 1) | sign as i32)
}

impl Not for Lit {
    type Output = Self;

    fn not(self) -> Self {
        self ^ true
    }
}

impl BitXor<bool> for Lit {
    type Output = Self;

    fn bitxor(self, rhs: bool) -> Self {
        toLit(self.x ^ rhs as i32)
    }
}

impl Lit {
    pub const fn sign(self) -> bool {
        self.x & 1 != 0
    }

    pub const fn var(self) -> Var {
        self.x >> 1
    }

    pub const fn toInt(self) -> i32 {
        self.x
    }
}

pub const fn toLit(i: i32) -> Lit {
    Lit { x: i }
}

pub const lit_Undef: Lit = toLit(-2);
pub const lit_Error: Lit = toLit(-1);

/// MiniSat has two encodings for the same undefined value. Keep the raw
/// encoding so polarity flips and the lifted Boolean operations match cvc5.
#[derive(Clone, Copy, Debug, Default)]
pub struct lbool {
    value: u8,
}

pub const l_True: lbool = lbool { value: 0 };
pub const l_False: lbool = lbool { value: 1 };
pub const l_Undef: lbool = lbool { value: 2 };

impl lbool {
    pub const fn toInt(self) -> u8 {
        self.value
    }
}

impl From<bool> for lbool {
    fn from(value: bool) -> Self {
        Self {
            value: u8::from(!value),
        }
    }
}

impl PartialEq for lbool {
    fn eq(&self, rhs: &Self) -> bool {
        self.value == rhs.value || (self.value & rhs.value & 2 != 0)
    }
}

impl Eq for lbool {}

impl BitXor<bool> for lbool {
    type Output = Self;

    fn bitxor(self, rhs: bool) -> Self {
        Self {
            value: self.value ^ u8::from(rhs),
        }
    }
}

impl BitAnd for lbool {
    type Output = Self;

    fn bitand(self, rhs: Self) -> Self {
        // The two-bit table is indexed first by rhs, then by self.
        let shift = (rhs.value << 3) | (self.value << 1);
        Self {
            value: ((0xF7F7_55F4_u32 >> shift) & 3) as u8,
        }
    }
}

impl BitOr for lbool {
    type Output = Self;

    fn bitor(self, rhs: Self) -> Self {
        let shift = (rhs.value << 3) | (self.value << 1);
        Self {
            value: ((0xFCFC_F400_u32 >> shift) & 3) as u8,
        }
    }
}

pub type CRef = u32;

impl fmt::Display for Lit {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let sign = if self.sign() { '~' } else { ' ' };
        write!(out, "{sign}{}", self.var())
    }
}

impl fmt::Display for lbool {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(match self.value {
            0 => "1",
            1 => "0",
            _ => "_",
        })
    }
}

enum ClauseExtra {
    Activity(f32),
    Abstraction(u32),
}

pub struct Clause {
    mark: u32,
    removable: bool,
    extra: Option<ClauseExtra>,
    relocation: Option<CRef>,
    level: i32,
    lits: Vec<Lit>,
}

impl Clause {
    fn new(level: i32, lits: &[Lit], use_extra: bool, removable: bool) -> Self {
        let extra = if removable {
            Some(ClauseExtra::Activity(0.0))
        } else if use_extra {
            Some(ClauseExtra::Abstraction(Self::abstractionOf(lits)))
        } else {
            None
        };
        Self {
            mark: 0,
            removable,
            extra,
            relocation: None,
            level,
            lits: lits.to_vec(),
        }
    }

    fn abstractionOf(lits: &[Lit]) -> u32 {
        lits.iter()
            .fold(0, |acc, lit| acc | (1 << (lit.var() & 31)))
    }

    /// Refresh the abstraction after changing literals for subsumption.
    pub fn calcAbstraction(&mut self) {
        Assert!(!self.removable() && self.has_extra());
        self.extra = Some(ClauseExtra::Abstraction(Self::abstractionOf(self)));
    }

    pub fn level(&self) -> i32 {
        self.level
    }

    pub fn size(&self) -> usize {
        self.lits.len()
    }

    pub fn shrink(&mut self, n: usize) {
        self.lits.truncate(self.size() - n);
    }

    pub fn pop(&mut self) {
        self.shrink(1);
    }

    pub fn removable(&self) -> bool {
        self.removable
    }

    pub fn has_extra(&self) -> bool {
        self.extra.is_some()
    }

    pub fn mark(&self) -> u32 {
        self.mark
    }

    pub fn setMark(&mut self, mark: u32) {
        self.mark = mark;
    }

    pub fn relocation(&self) -> Option<CRef> {
        self.relocation
    }

    pub fn activity(&self) -> f32 {
        match self.extra {
            Some(ClauseExtra::Activity(value)) => value,
            _ => panic!("clause has no activity"),
        }
    }

    pub fn activity_mut(&mut self) -> &mut f32 {
        match &mut self.extra {
            Some(ClauseExtra::Activity(value)) => value,
            _ => panic!("clause has no activity"),
        }
    }

    pub fn abstraction(&self) -> u32 {
        match self.extra {
            Some(ClauseExtra::Abstraction(value)) => value,
            _ => panic!("clause has no abstraction"),
        }
    }

    /// `lit_Undef` means subsumption and `lit_Error` means neither
    /// subsumption nor simplification. Otherwise return the literal whose
    /// complement can be dropped from `other` by subsumption resolution.
    pub fn subsumes(&self, other: &Self) -> Lit {
        if self.level() > other.level() {
            return lit_Error;
        }
        Assert!(!self.removable() && !other.removable());
        if other.size() < self.size() || self.abstraction() & !other.abstraction() != 0 {
            return lit_Error;
        }
        let mut ret = lit_Undef;
        'literals: for &lit in self.iter() {
            for &candidate in other.iter() {
                if lit == candidate {
                    continue 'literals;
                }
                if ret == lit_Undef && lit == !candidate {
                    ret = lit;
                    continue 'literals;
                }
            }
            return lit_Error;
        }
        ret
    }

    pub fn strengthen(&mut self, lit: Lit) {
        let i = self
            .iter()
            .position(|&p| p == lit)
            .expect("literal in clause");
        self.lits.remove(i);
        self.calcAbstraction();
    }
}

impl Deref for Clause {
    type Target = [Lit];

    fn deref(&self) -> &Self::Target {
        &self.lits
    }
}

impl DerefMut for Clause {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.lits
    }
}

pub const CRef_Undef: CRef = CRef::MAX;
pub const CRef_Lazy: CRef = CRef_Undef - 1;

/// Owns clauses by the same word offsets as the packed MiniSat arena. Separate
/// typed storage preserves checked access, and the word accounting preserves
/// when the solver will collect garbage.
#[derive(Default)]
pub struct ClauseAllocator {
    clauses: HashMap<CRef, Clause>,
    size: u32,
    wasted: u32,
    pub extra_clause_field: bool,
}

impl ClauseAllocator {
    fn clauseWord32Size(size: usize, has_extra: bool) -> u32 {
        let size = u32::try_from(size).expect("clause size fits a word");
        // The reference has two header words and one word per literal.
        size.checked_add(2 + u32::from(has_extra))
            .expect("clause size fits the arena")
    }

    pub fn size(&self) -> u32 {
        self.size
    }

    pub fn wasted(&self) -> u32 {
        self.wasted
    }

    pub fn moveTo(&mut self, to: &mut Self) {
        let extra_clause_field = self.extra_clause_field;
        *to = std::mem::take(self);
        self.extra_clause_field = extra_clause_field;
    }

    pub fn alloc(&mut self, level: i32, lits: &[Lit], removable: bool) -> CRef {
        let use_extra = removable || self.extra_clause_field;
        let cr = self.size;
        self.size = self
            .size
            .checked_add(Self::clauseWord32Size(lits.len(), use_extra))
            .filter(|&size| size <= CRef_Lazy)
            .expect("clause arena exhausted");
        self.clauses
            .insert(cr, Clause::new(level, lits, use_extra, removable));
        cr
    }

    /// Record garbage without invalidating the handle. Pending occurrence
    /// lists still consult the deleted clause's mark when they are cleaned.
    pub fn free(&mut self, cr: CRef) {
        let c = &self[cr];
        self.wasted += Self::clauseWord32Size(c.size(), c.has_extra());
    }

    pub fn reloc(&mut self, cr: &mut CRef, to: &mut Self) {
        if *cr == CRef_Lazy {
            return;
        }
        let c = &mut self[*cr];
        if let Some(relocation) = c.relocation() {
            *cr = relocation;
            return;
        }
        let new_cr = to.alloc(c.level(), c, c.removable());
        let new_clause = &mut to[new_cr];
        new_clause.setMark(c.mark());
        if c.removable() {
            *new_clause.activity_mut() = c.activity();
        }
        c.relocation = Some(new_cr);
        *cr = new_cr;
    }
}

impl Index<CRef> for ClauseAllocator {
    type Output = Clause;

    fn index(&self, index: CRef) -> &Self::Output {
        &self.clauses[&index]
    }
}

impl IndexMut<CRef> for ClauseAllocator {
    fn index_mut(&mut self, index: CRef) -> &mut Self::Output {
        self.clauses
            .get_mut(&index)
            .expect("clause reference in arena")
    }
}

/// Occurrence lists with lazy removal. Callers supply the deletion test at
/// cleanup time so the lists can consult the current clause allocator.
pub struct OccLists<T> {
    occs: Vec<Vec<T>>,
    dirty: Vec<bool>,
    dirties: Vec<usize>,
}

impl<T> Default for OccLists<T> {
    fn default() -> Self {
        Self {
            occs: Vec::new(),
            dirty: Vec::new(),
            dirties: Vec::new(),
        }
    }
}

impl<T> OccLists<T> {
    pub fn init(&mut self, idx: usize) {
        if idx >= self.occs.len() {
            self.occs.resize_with(idx + 1, Vec::new);
            self.dirty.resize(idx + 1, false);
        }
    }

    pub fn resizeTo(&mut self, size: usize) {
        self.occs.truncate(size);
        self.dirty.truncate(size);
        self.dirties.retain(|&idx| idx < size);
    }

    pub fn lookup(&mut self, idx: usize, deleted: impl FnMut(&T) -> bool) -> &mut Vec<T> {
        if self.dirty[idx] {
            self.clean(idx, deleted);
        }
        &mut self.occs[idx]
    }

    pub fn cleanAll(&mut self, mut deleted: impl FnMut(&T) -> bool) {
        for i in 0..self.dirties.len() {
            let idx = self.dirties[i];
            if self.dirty[idx] {
                self.clean(idx, &mut deleted);
            }
        }
        self.dirties.clear();
    }

    pub fn clean(&mut self, idx: usize, mut deleted: impl FnMut(&T) -> bool) {
        self.occs[idx].retain(|entry| !deleted(entry));
        self.dirty[idx] = false;
    }

    pub fn smudge(&mut self, idx: usize) {
        if !self.dirty[idx] {
            self.dirty[idx] = true;
            self.dirties.push(idx);
        }
    }

    pub fn clear(&mut self) {
        self.occs.clear();
        self.dirty.clear();
        self.dirties.clear();
    }
}

impl<T> Index<usize> for OccLists<T> {
    type Output = Vec<T>;

    fn index(&self, index: usize) -> &Self::Output {
        &self.occs[index]
    }
}

impl<T> IndexMut<usize> for OccLists<T> {
    fn index_mut(&mut self, index: usize) -> &mut Self::Output {
        &mut self.occs[index]
    }
}
