//! Port of src/theory/arith/linear/dio_solver.{h,cpp}.
//!
//! A Diophantine equation solver for the theory of arithmetic.
//!
//! The solver is a member of its TheoryArithPrivate that nothing else points
//! to; its state is in cells and context-dependent objects, and its methods
//! take `&self` (docs/porting.md, "Mutual references"). An element of a
//! context-dependent list is read through a short borrow, and copied where
//! cvc5 copies it before the list grows. A loop over the queue whose body
//! adds to the trail reads the queue by index at each step.
//!
//! Left out: the decomposition lemmas (`d_decompositionLemmaQueue`,
//! `addTrailElementAsLemma`, `hasMoreDecompositionLemmas`,
//! `nextDecompositionLemma`, `trailIndexToEquality`), which only the expert
//! `--dio-decomps` queues, so that the queue is always empty in safe mode
//! (docs/porting.md, "Safe mode decides the scope"); and, as nothing reaches
//! them (docs/cvc5-changes.md, "Code that nothing reaches"), the pure
//! substitutions (`hasMorePureSubstitutions`, `nextPureSubstitution`,
//! `d_lastPureSubstitution`, `d_pureSubstitionIter`), which nothing calls
//! and of which there are none, as nothing advances
//! `d_lastPureSubstitution`; `d_usedDecomposeIndex`, which nothing reads;
//! and `pushToQueueFront`, which nothing calls.

use std::cell::RefCell;
use std::collections::{HashMap, VecDeque};
use std::rc::Rc;

use crate::context::cdlist::CDList;
use crate::context::cdmaybe::CDMaybe;
use crate::context::cdo::CDO;
use crate::expr::node::{Node, TNode};
use crate::expr::node_builder::NodeBuilder;
use crate::expr::node_manager::NodeManager;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::arith::linear::normal_form::{
    Comparison, DioLinearForm, DioVar, SumPair, VarList,
};
use crate::util::integer::Integer;
use crate::util::rational::Rational;
use crate::util::statistics_registry::StatisticsRegistry;
use crate::util::statistics_stats::{CodeTimer, IntStat, TimerStat};
use crate::{Assert, Kind, Unreachable};

type TrailIndex = usize;
type InputConstraintIndex = usize;
type SubIndex = usize;

/// Equations are linear forms over variable ids. Proofs are linear forms
/// whose ids are input constraint indices: the proof of an equation is the
/// linear combination of input constraints it was derived from.
type Form = DioLinearForm<Integer>;
type ProofForm = DioLinearForm<Rational>;
type Var = DioVar;
/// `Form::Term`
type Term = (Var, Integer);

fn makeIntegerVariable(nm: &NodeManager) -> Node {
    NodeManager::mkDummySkolem("intvar", &nm.integerType(), None)
}

/// The set of input constraints is stored in a CDList.
/// Each constraint point to an element of the trail.
struct InputConstraint {
    d_reason: Node,
    d_trailPos: TrailIndex,
}

impl InputConstraint {
    fn new(reason: Node, pos: TrailIndex) -> InputConstraint {
        InputConstraint {
            d_reason: reason,
            d_trailPos: pos,
        }
    }
}

/// The main work horse of the algorithm, the trail of constraints.
/// d_trail[i].d_eq is a linear form that implicitly represents an equality
/// against 0. Each constraint has a proof in terms of a linear combination
/// of the input constraints, d_trail[i].d_proof.
///
/// Each Constraint also caches the term of d_eq with the smallest absolute
/// coefficient, d_trail[i].d_minTerm, and that absolute value, d_minAbs.
/// Ties are broken by VarList order, as Polynomial::selectAbsMinimum()
/// does. For a constant d_eq the term is meaningless and d_minAbs is 0.
///
/// See Alberto's paper for how linear proofs are maintained for the
/// abstract state machine in rules (7), (8) and (9).
struct Constraint {
    d_eq: Form,
    d_proof: ProofForm,
    d_minTerm: Term,
    d_minAbs: Integer,
}

impl Constraint {
    fn new(eq: &Form, p: &ProofForm, minTerm: &Term) -> Constraint {
        Constraint {
            d_eq: eq.clone(),
            d_proof: p.clone(),
            d_minTerm: minTerm.clone(),
            d_minAbs: minTerm.1.abs(),
        }
    }
}

/// A substitution is stored as a constraint in the trail together with
/// the variable to be eliminated, and a fresh variable if one was
/// introduced. The variable d_subs[i].d_eliminated is substituted using the
/// implicit equality in d_trail[d_subs[i].d_constraint]
///  - d_subs[i].d_eliminated is normalized to have coefficient -1 in
///    d_trail[d_subs[i].d_constraint].
///  - if d_subs[i].d_hasFresh, then d_subs[i].d_fresh is a variable that is
///    normalized to have coefficient 1 in d_trail[d_subs[i].d_constraint].
struct Substitution {
    d_hasFresh: bool,
    d_fresh: Var,
    d_eliminated: Var,
    d_constraint: TrailIndex,
}

impl Substitution {
    fn new(hasFresh: bool, f: Var, e: Var, c: TrailIndex) -> Substitution {
        Substitution {
            d_hasFresh: hasFresh,
            d_fresh: f,
            d_eliminated: e,
            d_constraint: c,
        }
    }
}

pub struct DioSolver {
    base: EnvObj,

    /// The variables of the solver: varNodes[v] is the VarList node of
    /// variable v, and d_varIds is its inverse. Ids are never reused, so
    /// this table is not context-dependent.
    d_varNodes: RefCell<Vec<Node>>,
    d_varIds: RefCell<HashMap<Node, Var>>,

    d_inputConstraints: CDList<InputConstraint>,

    /// This is the next input constraint to handle.
    d_nextInputConstraintToEnqueue: CDO<usize>,

    d_trail: CDList<Constraint>,

    d_subs: CDList<Substitution>,

    /// This is the queue of constraints to be processed in the current
    /// context level. This is to be empty upon entering solver and cleared
    /// upon leaving the solver.
    ///
    /// All elements in currentF:
    /// - are fully substituted according to d_subs.
    /// - !isConstant().
    /// - The gcd of the coefficients is 1.
    d_currentF: RefCell<VecDeque<TrailIndex>>,

    d_savedQueue: CDList<TrailIndex>,
    d_savedQueueIndex: CDO<usize>,
    d_conflictIndex: CDMaybe<TrailIndex>,

    /// Drop derived constraints with a coefficient length larger than
    /// the maximum input constraints length than 2**MAX_GROWTH_RATE.
    d_maxInputCoefficientLength: CDO<u32>,

    pub d_statistics: Statistics,
}

impl DioSolver {
    const MAX_GROWTH_RATE: u32 = 3;

    /// Returns the id of the VarList node n, assigning a new one if needed.
    fn varId(&self, n: &TNode) -> Var {
        let n = Node::from(n);
        if let Some(v) = self.d_varIds.borrow().get(&n) {
            return *v;
        }
        let v = self.d_varNodes.borrow().len() as Var;
        self.d_varNodes.borrow_mut().push(n.clone());
        self.d_varIds.borrow_mut().insert(n, v);
        v
    }

    /// Appends (eq, proof) to the trail and returns its index.
    fn pushToTrail(&self, eq: &Form, proof: &ProofForm) -> TrailIndex {
        let k = self.d_trail.size();
        self.d_trail
            .emplace_back(Constraint::new(eq, proof, &self.minimalTerm(eq)));
        k
    }

    /// Returns the term of eq with the smallest absolute coefficient,
    /// breaking ties by VarList order. Returns (0, 0) if eq is constant.
    fn minimalTerm(&self, eq: &Form) -> Term {
        let terms = eq.getTerms();
        if terms.is_empty() {
            return (0, Integer::from(0));
        }
        let mut best = 0;
        let mut bestAbs = terms[0].1.abs();
        for (i, term) in terms.iter().enumerate().skip(1) {
            let a = term.1.abs();
            if a < bestAbs || (a == bestAbs && self.varListCmp(term.0, terms[best].0) < 0) {
                best = i;
                bestAbs = a;
            }
        }
        terms[best].clone()
    }

    /// Compares variables a and b by the VarList order of their nodes.
    fn varListCmp(&self, a: Var, b: Var) -> i32 {
        let varNodes = self.d_varNodes.borrow();
        VarList::parseVarList(&varNodes[a as usize])
            .cmp(&VarList::parseVarList(&varNodes[b as usize]))
    }

    /// Returns true if the element on the trail should be dropped.
    fn anyCoefficientExceedsMaximum(&self, j: TrailIndex) -> bool {
        let trail = self.d_trail.index(j);
        let eq = &trail.d_eq;
        let length = eq.maxLength();
        let nmonos = eq.size();

        nmonos >= 2 && length > *self.d_maxInputCoefficientLength.get() + Self::MAX_GROWTH_RATE
    }

    /// Construct a Diophantine equation solver with the given context.
    pub fn new(env: &Rc<Env>) -> DioSolver {
        let base = EnvObj::new(env);
        let context = base.context();
        let d_statistics = Statistics::new(&base.statisticsRegistry());
        DioSolver {
            d_varNodes: RefCell::new(Vec::new()),
            d_varIds: RefCell::new(HashMap::new()),
            d_inputConstraints: CDList::new(&context, None, None),
            d_nextInputConstraintToEnqueue: CDO::new(&context, Some(&0)),
            d_trail: CDList::new(&context, None, None),
            d_subs: CDList::new(&context, None, None),
            d_currentF: RefCell::new(VecDeque::new()),
            d_savedQueue: CDList::new(&context, None, None),
            d_savedQueueIndex: CDO::new(&context, Some(&0)),
            d_conflictIndex: CDMaybe::new(&context),
            d_maxInputCoefficientLength: CDO::new(&context, Some(&0)),
            d_statistics,
            base,
        }
    }

    /// Adds an equality to the queue of the DioSolver.
    /// orig is blamed in a conflict.
    /// orig can either be of the form (= p c) or (and ub lb).
    /// where ub is either (leq p c) or (not (> p [- c 1])), and
    /// where lb is either (geq p c) or (not (< p [+ c 1]))
    ///
    /// If eq cannot be used, this constraint is dropped.
    pub fn pushInputConstraint(&self, eq: &Comparison, reason: &Node) {
        Assert!(!self.debugEqualityInInputEquations(reason));
        Assert!(eq.debugIsIntegral());
        Assert!(eq.getNode().getKind() == Kind::EQUAL);

        let sp = eq.toSumPair();
        Assert!(!sp.isNonlinear());
        let f = Form::fromSumPair(&sp, &mut |n: &TNode| self.varId(n));

        let length = f.maxLength();
        if length > *self.d_maxInputCoefficientLength.get() {
            self.d_maxInputCoefficientLength.set(&length);
        }

        // The proof of an input constraint is the constraint itself, referred
        // to by its index in d_inputConstraints.
        let posInConstraintList: InputConstraintIndex = self.d_inputConstraints.size();
        let posInTrail = self.d_trail.size();
        self.pushToTrail(&f, &ProofForm::mkVariable(posInConstraintList as Var));

        self.d_inputConstraints
            .emplace_back(InputConstraint::new(reason.clone(), posInTrail));
    }

    /// Processes the queue looking for any conflict.
    /// If a conflict is found, this returns conflict.
    /// Otherwise, it returns null.
    /// The conflict is guarenteed to be over literals given in addEquality.
    pub fn processEquationsForConflict(&self) -> Node {
        let _codeTimer = CodeTimer::new(&self.d_statistics.d_conflictTimer, None);
        self.d_statistics.d_conflictCalls.inc();

        Assert!(!self.inConflict());
        if self.processEquations(true) {
            self.d_statistics.d_conflicts.inc();
            self.proveIndex(self.getConflictIndex())
        } else {
            Node::null()
        }
    }

    /// Processes the queue looking for an integer unsatisfiable cutting
    /// plane. If such a plane is found this returns an entailed plane using
    /// no fresh variables.
    pub fn processEquationsForCut(&self) -> SumPair {
        let _codeTimer = CodeTimer::new(&self.d_statistics.d_cutTimer, None);
        self.d_statistics.d_cutCalls.inc();

        Assert!(!self.inConflict());

        if self.processEquations(true) {
            self.d_statistics.d_cuts.inc();
            self.purifyIndex(self.getConflictIndex())
        } else {
            SumPair::mkZero(&self.base.nodeManager())
        }
    }

    /// Returns true if the TrailIndex refers to a element in the trail.
    fn inRange(&self, i: TrailIndex) -> bool {
        i < self.d_trail.size()
    }

    /// Looks for a variable whose coefficients in the queue have gcd 1.
    /// Returns true and sets v to the first such variable found, or returns
    /// false.
    fn columnGcdIsOne(&self, out: &mut Var) -> bool {
        let mut gcdMap: HashMap<Var, Integer> = HashMap::new();
        let currentF = self.d_currentF.borrow();
        for &curr in currentF.iter() {
            let trail = self.d_trail.index(curr);
            let terms = trail.d_eq.getTerms();
            // Visit the terms in VarList order, so that the variable found
            // first is the same as when equations were Polynomials.
            let mut order: Vec<usize> = (0..terms.len()).collect();
            order.sort_by(|&a, &b| self.varListCmp(terms[a].0, terms[b].0).cmp(&0));
            for k in order {
                let v = terms[k].0;
                let c = &terms[k].1;
                match gcdMap.get_mut(&v) {
                    None => {
                        // have not seen v yet.
                        // gcd is c
                        Assert!(!c.abs().isOne());
                        gcdMap.insert(v, c.abs());
                    }
                    Some(g) => {
                        let newGcd = g.gcd(c);
                        if newGcd.isOne() {
                            *out = v;
                            return true;
                        }
                        *g = newGcd;
                    }
                }
            }
        }
        false
    }

    /// Returns true if the context dependent flag for conflicts
    /// has been raised.
    fn inConflict(&self) -> bool {
        self.d_conflictIndex.isSet()
    }

    /// Raises a conflict at the index ti.
    fn raiseConflict(&self, ti: TrailIndex) {
        Assert!(!self.inConflict());
        self.d_conflictIndex.set(&ti);
    }

    /// Returns the conflict index.
    fn getConflictIndex(&self) -> TrailIndex {
        Assert!(self.inConflict());
        *self.d_conflictIndex.get()
    }

    /// Empties the unprocessed input constraints into the queue.
    fn enqueueInputConstraints(&self) {
        Assert!(self.d_currentF.borrow().is_empty());
        while *self.d_savedQueueIndex.get() < self.d_savedQueue.size() {
            let idx = *self.d_savedQueueIndex.get();
            let saved = *self.d_savedQueue.index(idx);
            self.d_currentF.borrow_mut().push_back(saved);
            self.d_savedQueueIndex.set(&(idx + 1));
        }

        while *self.d_nextInputConstraintToEnqueue.get() < self.d_inputConstraints.size()
            && !self.inConflict()
        {
            let curr = *self.d_nextInputConstraintToEnqueue.get();
            self.d_nextInputConstraintToEnqueue.set(&(curr + 1));

            let i = self.d_inputConstraints.index(curr).d_trailPos;
            let j = self.applyAllSubstitutionsToIndex(i);

            if !self.triviallySat(j) {
                if self.triviallyUnsat(j) {
                    self.raiseConflict(j);
                } else {
                    let k = self.reduceByGCD(j);

                    if !self.inConflict() {
                        if self.triviallyUnsat(k) {
                            self.raiseConflict(k);
                        } else if !(self.triviallySat(k) || self.anyCoefficientExceedsMaximum(k)) {
                            self.pushToQueueBack(k);
                        }
                    }
                }
            }
        }
    }

    /// Returns true if an input equality is in the map.
    /// This is expensive and is only for debug assertions.
    fn debugEqualityInInputEquations(&self, eq: &Node) -> bool {
        for i in &self.d_inputConstraints {
            if *eq == i.d_reason {
                return true;
            }
        }
        false
    }

    /// Applies the substitution at subIndex to currentF.
    fn subAndReduceCurrentFByIndex(&self, subIndex: SubIndex) {
        let N = self.d_currentF.borrow().len();

        let mut readIter = 0;
        let mut writeIter = 0;
        while readIter < N && !self.inConflict() {
            let curr = self.d_currentF.borrow()[readIter];
            let nextTI = self.applySubstitution(subIndex, curr);
            if nextTI == curr {
                self.d_currentF.borrow_mut()[writeIter] = curr;
                writeIter += 1;
            } else {
                Assert!(nextTI != curr);

                if self.triviallyUnsat(nextTI) {
                    self.raiseConflict(nextTI);
                } else if !self.triviallySat(nextTI) {
                    let nextNextTI = self.reduceByGCD(nextTI);

                    if !(self.inConflict() || self.anyCoefficientExceedsMaximum(nextNextTI)) {
                        Assert!(self.queueConditions(nextNextTI));
                        self.d_currentF.borrow_mut()[writeIter] = nextNextTI;
                        writeIter += 1;
                    }
                }
            }
            readIter += 1;
        }
        if !self.inConflict() && writeIter < N {
            self.d_currentF.borrow_mut().truncate(writeIter);
        }
    }

    /// Takes as input a TrailIndex i and an integer that divides
    /// d_trail[i].d_eq, and returns a TrailIndex j s.t.
    /// d_trail[j].d_eq = (1/g) d_trail[i].d_eq and
    ///   d_trail[j].d_proof = (1/g) d_trail[i].d_proof.
    ///
    /// g must be non-zero.
    ///
    /// This corresponds to an application of Alberto's rule (7).
    fn scaleEqAtIndex(&self, i: TrailIndex, g: &Integer) -> TrailIndex {
        Assert!(*g != 0);
        let (newEq, newProof) = {
            let trail = self.d_trail.index(i);
            (
                trail.d_eq.exactDivide(g),
                &trail.d_proof * &Rational::new_frac(Integer::from(1), g.clone()),
            )
        };

        Assert!(newEq.gcdWithConstant().isOne());
        self.pushToTrail(&newEq, &newProof)
    }

    /// Takes as input TrailIndex's i and j and Integer's q and r and a
    /// TrailIndex k s.t. d_trail[k].d_eq == d_trail[i].d_eq * q +
    /// d_trail[j].d_eq * r and
    ///   d_trail[k].d_proof == d_trail[i].d_proof * q + d_trail[j].d_proof * r
    ///
    /// This corresponds to an application of Alberto's rule (8).
    fn combineEqAtIndexes(
        &self,
        i: TrailIndex,
        q: &Integer,
        j: TrailIndex,
        r: &Integer,
    ) -> TrailIndex {
        let (newEq, newProof) = {
            let ti = self.d_trail.index(i);
            let tj = self.d_trail.index(j);
            (
                Form::combine(q, &ti.d_eq, r, &tj.d_eq),
                ProofForm::combine(
                    &Rational::from(q),
                    &ti.d_proof,
                    &Rational::from(r),
                    &tj.d_proof,
                ),
            )
        };
        self.pushToTrail(&newEq, &newProof)
    }

    /// Decomposes the equation at index ti of trail by the variable
    /// with the lowest coefficient.
    /// This corresponds to an application of Alberto's rule (9).
    ///
    /// Returns a pair of a SubIndex and a TrailIndex.
    /// The SubIndex is the index of a newly introduced substition.
    fn decomposeIndex(&self, i: TrailIndex) -> (SubIndex, TrailIndex) {
        // Copies: pushToTrail below appends to the trail.
        let (av, proof, (q, r)) = {
            let trail = self.d_trail.index(i);
            Assert!(!trail.d_eq.isConstant());
            Assert!(self.minimalTerm(&trail.d_eq) == trail.d_minTerm);
            let av = trail.d_minTerm.clone();
            // It is not sufficient to reduce the case where abs(a) == 1 to
            // abs(a) > 1. We need to handle both cases seperately to ensure
            // termination.
            let qr = trail.d_eq.computeQR(&av.1);
            (av, trail.d_proof.clone(), qr)
        };
        let var = av.0;
        let a = &av.1;

        Assert!(a.abs() > 1);

        Assert!(q.getCoefficient(var).isOne());
        Assert!(!r.isZero());
        let freshNode = makeIntegerVariable(&self.base.nodeManager());
        let fresh = self.varId(&TNode::from(&freshNode));
        let freshOne = Form::mkVariable(fresh);

        // this normalizes the coefficient of var to -1
        let newSI = &freshOne - &q;
        let ci = self.pushToTrail(&newSI, &ProofForm::default());

        Assert!(
            self.d_trail
                .index(ci)
                .d_eq
                .getCoefficient(var)
                .isNegativeOne()
        );

        let newFact = &r + &(&freshOne * a);

        let nextIndex = self.pushToTrail(&newFact, &proof);

        let subBy = self.d_subs.size();
        self.d_subs
            .emplace_back(Substitution::new(true, fresh, var, ci));

        (subBy, nextIndex)
    }

    /// Solves the index at ti for the variable of its minimal term.
    fn solveIndex(&self, i: TrailIndex) -> (SubIndex, TrailIndex) {
        // Copy: scaleEqAtIndex below appends to the trail.
        let av = {
            let trail = self.d_trail.index(i);
            Assert!(!trail.d_eq.isConstant());
            Assert!(self.minimalTerm(&trail.d_eq) == trail.d_minTerm);
            trail.d_minTerm.clone()
        };
        let var = av.0;
        let a = &av.1;

        Assert!(a.abs().isOne());

        let ci = if a.sgn() > 0 {
            self.scaleEqAtIndex(i, &Integer::from(-1))
        } else {
            i
        };

        let subBy = self.d_subs.size();
        self.d_subs
            .emplace_back(Substitution::new(false, 0, var, ci));

        Assert!(
            self.d_trail
                .index(ci)
                .d_eq
                .getCoefficient(var)
                .isNegativeOne()
        );

        (subBy, i)
    }

    /// Exhaustively applies all substitutions discovered to an element of
    /// the trail. Returns a TrailIndex corresponding to the substitutions
    /// being applied.
    fn applyAllSubstitutionsToIndex(&self, trailIndex: TrailIndex) -> TrailIndex {
        let mut currentIndex = trailIndex;
        let siEnd = self.d_subs.size();
        for subIter in 0..siEnd {
            currentIndex = self.applySubstitution(subIter, currentIndex);
        }
        currentIndex
    }

    /// Applies a substitution to an element in the trail.
    fn applySubstitution(&self, si: SubIndex, ti: TrailIndex) -> TrailIndex {
        let (var, subIndex) = {
            let sub = self.d_subs.index(si);
            (sub.d_eliminated, sub.d_constraint)
        };

        // Copy: combineEqAtIndexes appends to the trail.
        let coeff = match self.d_trail.index(ti).d_eq.findCoefficient(var) {
            None => return ti,
            Some(a) => a.clone(),
        };
        let one = Integer::from(1);
        let afterSub = self.combineEqAtIndexes(ti, &one, subIndex, &coeff);
        Assert!(
            self.d_trail
                .index(afterSub)
                .d_eq
                .findCoefficient(var)
                .is_none()
        );
        afterSub
    }

    /// Reduces the trail node at i by the gcd of the variables.
    /// Returns the new trail element.
    ///
    /// This raises the conflict flag if unsat is detected.
    fn reduceByGCD(&self, ti: TrailIndex) -> TrailIndex {
        let (g, divides) = {
            let trail = self.d_trail.index(ti);
            let eq = &trail.d_eq;
            Assert!(!eq.isConstant());
            let g = eq.coefficientGcd();
            Assert!(g >= 1);
            let divides = g.divides(eq.getConstant());
            (g, divides)
        };

        if divides {
            if g > 1 {
                self.scaleEqAtIndex(ti, &g)
            } else {
                ti
            }
        } else {
            self.raiseConflict(ti);
            ti
        }
    }

    /// Returns true if i'th element in the trail is trivially true.
    /// (0 = 0)
    fn triviallySat(&self, i: TrailIndex) -> bool {
        let trail = self.d_trail.index(i);
        let eq = &trail.d_eq;
        eq.isConstant() && eq.getConstant().isZero()
    }

    /// Returns true if i'th element in the trail is trivially
    /// unsatisfiable. (1 = 0)
    fn triviallyUnsat(&self, i: TrailIndex) -> bool {
        let trail = self.d_trail.index(i);
        let eq = &trail.d_eq;
        eq.isConstant() && !eq.getConstant().isZero()
    }

    /// Returns true if the gcd of the i'th element of the trail is 1.
    fn gcdIsOne(&self, i: TrailIndex) -> bool {
        self.d_trail.index(i).d_eq.gcdWithConstant().isOne()
    }

    fn debugAnySubstitionApplies(&self, i: TrailIndex) -> bool {
        let siEnd = self.d_subs.size();
        for subIter in 0..siEnd {
            if self.debugSubstitutionApplies(subIter, i) {
                return true;
            }
        }
        false
    }

    fn debugSubstitutionApplies(&self, si: SubIndex, ti: TrailIndex) -> bool {
        let var = self.d_subs.index(si).d_eliminated;
        self.d_trail.index(ti).d_eq.findCoefficient(var).is_some()
    }

    /// Returns true if the queue of nodes to process is empty.
    fn queueEmpty(&self) -> bool {
        self.d_currentF.borrow().is_empty()
    }

    fn queueConditions(&self, t: TrailIndex) -> bool {
        !self.inConflict()
            && self.gcdIsOne(t)
            && !self.debugAnySubstitionApplies(t)
            && !self.triviallySat(t)
            && !self.triviallyUnsat(t)
    }

    fn pushToQueueBack(&self, t: TrailIndex) {
        Assert!(self.queueConditions(t));
        self.d_currentF.borrow_mut().push_back(t);
    }

    /// Moves the minimum Constraint by absolute value of the minimum
    /// coefficient to the front of the queue.
    ///
    /// TODO Currently linear in the size of the Queue
    /// It is not clear if am O(log n) strategy would be better.
    /// Right before this in the algorithm is a substitution which could
    /// potentially effect the key values of everything in the queue.
    fn moveMinimumByAbsToQueueFront(&self) {
        Assert!(!self.queueEmpty());

        let mut currentF = self.d_currentF.borrow_mut();
        // Select the minimum element.
        let mut indexInQueue = 0;
        let mut minAbs = self.d_trail.index(currentF[indexInQueue]).d_minAbs.clone();

        let N = currentF.len();
        for i in 1..N {
            let trail = self.d_trail.index(currentF[i]);
            let curr = &trail.d_minAbs;
            if *curr < minAbs {
                indexInQueue = i;
                minAbs = curr.clone();
            }
        }

        currentF.swap(indexInQueue, 0);
    }

    fn saveQueue(&self) {
        let currentF = self.d_currentF.borrow();
        for iter in currentF.iter() {
            self.d_savedQueue.push_back(iter);
        }
    }

    fn impliedGcdOfOne(&self) -> TrailIndex {
        let mut var: Var = 0;
        if !self.columnGcdIsOne(&mut var) {
            0
        } else {
            let mut current: TrailIndex;
            let mut currentCoeff: Integer;
            let mut currentGcd: Integer;

            // step 1 find the first equation containing var
            // Set current and currentCoefficient
            let end = self.d_currentF.borrow().len();
            let mut iter = 0;
            loop {
                Assert!(iter != end);
                current = self.d_currentF.borrow()[iter];
                let coeff = self
                    .d_trail
                    .index(current)
                    .d_eq
                    .findCoefficient(var)
                    .cloned();
                if let Some(coeff) = coeff {
                    currentCoeff = coeff;
                    currentGcd = currentCoeff.abs();
                    iter += 1;
                    break;
                }
                iter += 1;
            }

            // For the rest of the equations keep reducing until the
            // coefficient is one
            while iter != end {
                let inQueue = self.d_currentF.borrow()[iter];
                // Copy: combineEqAtIndexes below appends to the trail.
                let iqc = self
                    .d_trail
                    .index(inQueue)
                    .d_eq
                    .findCoefficient(var)
                    .cloned();
                if let Some(inQueueCoeff) = iqc {
                    // mpz_gcdext (mpz_t g, mpz_t s, mpz_t t, mpz_t a, mpz_t b);
                    let mut g = Integer::default();
                    let mut s = Integer::default();
                    let mut t = Integer::default();
                    // g = a*s + b*t
                    Integer::extendedGcd(&mut g, &mut s, &mut t, &currentCoeff, &inQueueCoeff);

                    Assert!(g <= currentGcd);
                    if g < currentGcd {
                        if s.sgn() == 0 {
                            Assert!(inQueueCoeff.divides(&currentGcd));
                            current = inQueue;
                            currentCoeff = inQueueCoeff.clone();
                            currentGcd = inQueueCoeff.abs();
                        } else {
                            let next = self.combineEqAtIndexes(current, &s, inQueue, &t);

                            Assert!(self.d_trail.index(next).d_eq.getCoefficient(var) == g);

                            current = next;
                            currentCoeff = g.clone();
                            currentGcd = g;
                            if currentGcd == 1 {
                                return current;
                            }
                        }
                    }
                }
                iter += 1;
            }
            // This is not reachble as it is assured that the gcd of the
            // column is 1
            Unreachable!()
        }
    }

    /// Processing the current set of equations.
    ///
    /// decomposeIndex() rule is only applied if allowDecomposition is true.
    fn processEquations(&self, allowDecomposition: bool) -> bool {
        Assert!(!self.inConflict());

        self.enqueueInputConstraints();
        while !self.queueEmpty() && !self.inConflict() {
            self.moveMinimumByAbsToQueueFront();

            let minimum = *self.d_currentF.borrow().front().unwrap();
            let reduceIndex: TrailIndex;

            Assert!(self.inRange(minimum));
            Assert!(!self.inConflict());

            Assert!(self.queueConditions(minimum));

            let canDirectlySolve = self.d_trail.index(minimum).d_minAbs.isOne();

            let p: (SubIndex, TrailIndex);
            if canDirectlySolve {
                self.d_currentF.borrow_mut().pop_front();
                p = self.solveIndex(minimum);
                reduceIndex = minimum;
            } else {
                let implied = self.impliedGcdOfOne();

                if implied != 0 {
                    p = self.solveIndex(implied);
                    reduceIndex = implied;
                } else if allowDecomposition {
                    self.d_currentF.borrow_mut().pop_front();
                    p = self.decomposeIndex(minimum);
                    reduceIndex = minimum;
                } else {
                    // Cannot make progress without decomposeIndex
                    self.saveQueue();
                    break;
                }
            }

            let subIndex = p.0;
            let next = p.1;
            self.subAndReduceCurrentFByIndex(subIndex);

            if next != reduceIndex {
                if self.triviallyUnsat(next) {
                    self.raiseConflict(next);
                } else if !self.triviallySat(next) {
                    self.pushToQueueBack(next);
                }
            }
        }

        self.d_currentF.borrow_mut().clear();
        self.inConflict()
    }

    /// Constructs a proof from any d_trail[i] in terms of input literals.
    fn proveIndex(&self, i: TrailIndex) -> Node {
        Assert!(self.inRange(i));
        let trail = self.d_trail.index(i);
        let proof = &trail.d_proof;
        Assert!(!proof.isConstant());
        Assert!(proof.getConstant().isZero());

        let mut nb = NodeBuilder::new(&self.base.nodeManager(), Some(Kind::AND));
        for t in proof.getTerms() {
            Assert!((t.0 as usize) < self.d_inputConstraints.size());
            let input = self.d_inputConstraints.index(t.0 as usize).d_reason.clone();
            if input.getKind() == Kind::AND {
                for inputChild in &input {
                    nb.append(inputChild);
                }
            } else {
                nb.append(&input);
            }
        }

        if nb.getNumChildren() == 1 {
            Node::from(&nb[0])
        } else {
            nb.constructNode()
        }
    }

    /// Returns the SumPair in d_trail[i].d_eq with all of the fresh
    /// variables purified out.
    fn purifyIndex(&self, i: TrailIndex) -> SumPair {
        // TODO: "This uses the substitution trail to reverse the
        // substitutions from the sum term. Using the proof term should be
        // more efficient."

        let mut curr = self.d_trail.index(i).d_eq.clone();

        let mut revIter = self.d_subs.size();
        while revIter > 0 {
            let i2 = revIter - 1;
            revIter -= 1;
            let (hasFresh, var, constraint) = {
                let sub = self.d_subs.index(i2);
                (sub.d_hasFresh, sub.d_fresh, sub.d_constraint)
            };
            if !hasFresh {
                continue;
            }
            // Copy: a points into curr, which is replaced below.
            if let Some(coeff) = curr.findCoefficient(var).cloned() {
                let trail = self.d_trail.index(constraint);
                let sj = &trail.d_eq;
                Assert!(sj.getCoefficient(var).isOne());
                curr = Form::combine(&Integer::from(-1), &curr, &coeff, sj);
                Assert!(curr.findCoefficient(var).is_none());
            }
        }
        curr.toSumPair(&self.base.nodeManager(), &self.d_varNodes.borrow())
    }
}

/// These fields are designed to be accessible to TheoryArith methods.
pub struct Statistics {
    pub d_conflictCalls: IntStat,
    pub d_cutCalls: IntStat,

    pub d_cuts: IntStat,
    pub d_conflicts: IntStat,

    pub d_conflictTimer: TimerStat,
    pub d_cutTimer: TimerStat,
}

impl Statistics {
    fn new(sr: &StatisticsRegistry) -> Statistics {
        Statistics {
            d_conflictCalls: sr.registerInt("theory::arith::dio::conflictCalls", None),
            d_cutCalls: sr.registerInt("theory::arith::dio::cutCalls", None),
            d_cuts: sr.registerInt("theory::arith::dio::cuts", None),
            d_conflicts: sr.registerInt("theory::arith::dio::conflicts", None),
            d_conflictTimer: sr.registerTimer("theory::arith::dio::conflictTimer", None),
            d_cutTimer: sr.registerTimer("theory::arith::dio::cutTimer", None),
        }
    }
}
