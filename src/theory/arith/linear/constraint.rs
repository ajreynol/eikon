//! Port of src/theory/arith/linear/constraint.{h,cpp}: the arithmetic
//! constraints of the linear solver and the database that owns them.
//!
//! A Constraint is owned by the ValueCollection that holds it in its
//! variable's map, in an `Rc`; everything else points to it with a
//! `ConstraintP`, a `Weak` (constraint_forward.rs). A constraint gives
//! itself out with `this()`. Its context-dependent data, and the database's,
//! is in cells, and the methods take `&self` (docs/porting.md, "Mutual
//! references").
//!
//! The iterator into its variable's map that cvc5 keeps in a constraint
//! (`d_variablePosition`) is not kept: the constraint's own value is its key
//! in that map, which is looked up where cvc5 follows the iterator. Loops
//! over a map step from key to key, looking the next one up at each step,
//! as a `std::map` iterator, which insertions do not invalidate, steps; a
//! ValueCollection read along the way is a copy of its four pointers.
//! getValueCollection likewise returns a copy, and getConstraintRule returns
//! a copy of the rule. The destructor of a constraint, which removes it from
//! the database, is `ConstraintDatabase::deleteConstraint`, called where
//! cvc5 deletes one; the database's own destructor calls it too, and
//! destroys the watches first, as cvc5's does. `makeNegation` and the
//! constructor return the `Rc` of the new constraint, which its caller holds
//! until a ValueCollection takes it. The enumerators of the unscoped enums
//! ArithProofType and ConstraintType are also in this module's scope, as in
//! cvc5's namespace. Overloads are named as docs/porting.md says: of the
//! `externalExplainByAssertions` overloads, the member taking a builder is
//! the bare name, the static ones are `_vec` and `_pair`; the static
//! `externalExplain` is `_vec`; the second `outputUnate*Lemmas` are `_v`.
//! The ConstraintRule constructors are one, whose trailing parameters are
//! `Option`s.
//!
//! The database keeps no reference to the congruence manager: cvc5's
//! `d_congruenceManager` is set and never read, and goes with its
//! constructor parameter; nor does it keep `d_one` and `d_negOne`, which
//! nothing reads either.
//!
//! Left out, as only the approximate simplex reaches them, which needs
//! GLPK and the expert option `--use-approx`, and TheoryArithPrivate's
//! replay of its solutions: Constraint::setInternalAssumption,
//! impliedByIntHole (both), assertionFringe, onFringe, hasFarkasProof,
//! hasIntTightenProof, hasIntHoleProof and hasTrichotomyProof, and
//! ConstraintDatabase::deleteConstraintAndNegation. The constraints'
//! InternalAssumeAP and IntHoleAP proofs are therefore never made, but the
//! code that reads them is kept. Left out as nothing reaches them
//! (docs/cvc5-changes.md, "Code that nothing reaches"):
//! ValueCollection::mkFromConstraint, PerVariableDatabase::IsEmpty and
//! ConstraintDatabase::emptyDatabase; Constraint::satisfiedBy,
//! hasSimpleFarkasProof, isPossiblyTightenedAssumption, getDatabase,
//! antecentListIsEmpty and antecedentListLengthIsOne, the static
//! externalExplainByAssertions of three constraints and the two-argument
//! assertionFringe; ConstraintDatabase::getAntecedent; and the declared but
//! never defined `Constraint::externalExplain(AssertionOrder)` and
//! `ConstraintDatabase::lookupConstraint`. The member
//! externalExplainByAssertions without arguments, printProofTree,
//! ConstraintRule's print and the stream operators, which only tracing
//! calls, are omitted with it, as in the safe build.

use std::cell::{Cell, RefCell, RefMut};
use std::collections::BTreeMap;
use std::ops::Bound::{Excluded, Unbounded};
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::context::cdlist::{CDList, CleanUp};
use crate::context::cdqueue::CDQueue;
use crate::expr::node::{Node, TNode};
use crate::expr::node_builder::NodeBuilder;
use crate::expr::node_manager::NodeManager;
use crate::proof::eager_proof_generator::EagerProofGenerator;
use crate::proof::proof_node::Pf;
use crate::proof::proof_node_manager::ProofNodeManager;
use crate::proof::trust_id::TrustId;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::arith::arith_proof_utilities::{ensurePredTransform, getMacroSumUbCoeff};
use crate::theory::arith::arith_utilities::mkAndFromBuilder;
use crate::theory::arith::delta_rational::DeltaRational;
use crate::theory::arith::linear::arithvar::ArithVar;
use crate::theory::arith::linear::callbacks::RaiseConflict;
use crate::theory::arith::linear::constraint_forward::{
    ConstraintCP, ConstraintCPVec, ConstraintP, NullConstraint, RationalVector,
};
use crate::theory::arith::linear::normal_form::{Comparison, Constant, Monomial, Polynomial};
use crate::theory::arith::linear::partial_model::ArithVariables;
use crate::theory::inference_id::InferenceId;
use crate::util::dense_map::DenseSet;
use crate::util::hash::HashMap;
use crate::util::rational::Rational;
use crate::util::statistics_stats::IntStat;
use crate::{Assert, Kind, ProofRule, Unhandled, Unreachable};

/// The following is a list of the types of proofs.
///
/// ```text
/// - NoAP             : This constraint is not known to be true.
/// - AssumeAP         : This is an input assertion. There is no proof.
///                    : Something else must provide a proof.
/// - InternalAssumeAP : An internal assumption. This has no guarantee of
///                      having an external proof. Something else must provide
///                      a proof. This should be used for internal purposes,
///                      e.g. approximate solvers.
/// - FarkasAP         : A proof with Farkas coefficients, i.e.
///                      \sum lambda_i ( x - c_i ) >= 0, where lambda_i > 0.
/// - TrichotomyAP     : This is a proof that an equality is true via
///                      x <= c and x >= c.
/// - EqualityEngineAP : This is a proof using the equality engine.
///                    : Consult this for the proof.
/// - IntTightenAP     : This is indicates that a bound involving integers
///                      was tightened.
///                    : e.g. i < 5.5 became i <= 5, when i is an integer.
/// - IntHoleAP        : This is currently a catch-all for all integer
///                      specific reason.
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArithProofType {
    NoAP,
    AssumeAP,
    InternalAssumeAP,
    FarkasAP,
    TrichotomyAP,
    EqualityEngineAP,
    IntTightenAP,
    IntHoleAP,
}
pub use ArithProofType::*;

/// The types of constraints.
/// The convex constraints are the constraints are LowerBound, Equality,
/// and UpperBound.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConstraintType {
    LowerBound,
    Equality,
    UpperBound,
    Disequality,
}
pub use ConstraintType::*;

pub type CDConstraintList = CDList<ConstraintCP>;

pub type NodetoConstraintMap = HashMap<Node, ConstraintP>;

pub type ConstraintRuleID = usize;
pub const ConstraintRuleIdSentinel: ConstraintRuleID = ConstraintRuleID::MAX;

pub type AntecedentId = usize;
pub const AntecedentIdSentinel: AntecedentId = AntecedentId::MAX;

pub type AssertionOrder = usize;
pub const AssertionOrderSentinel: AssertionOrder = AssertionOrder::MAX;

/// A ValueCollection binds together convex constraints that have the same
/// DeltaRational value.
///
/// eikon: it owns them.
#[derive(Clone, Default)]
pub struct ValueCollection {
    d_lowerBound: Option<Rc<Constraint>>,
    d_upperBound: Option<Rc<Constraint>>,
    d_equality: Option<Rc<Constraint>>,
    d_disequality: Option<Rc<Constraint>>,
}

fn pointerTo(c: &Option<Rc<Constraint>>) -> ConstraintP {
    match c {
        None => NullConstraint,
        Some(c) => ConstraintP::new(c),
    }
}

impl ValueCollection {
    pub fn new() -> ValueCollection {
        ValueCollection::default()
    }

    pub fn hasLowerBound(&self) -> bool {
        self.d_lowerBound.is_some()
    }
    pub fn hasUpperBound(&self) -> bool {
        self.d_upperBound.is_some()
    }
    pub fn hasEquality(&self) -> bool {
        self.d_equality.is_some()
    }
    pub fn hasDisequality(&self) -> bool {
        self.d_disequality.is_some()
    }

    pub fn hasConstraintOfType(&self, t: ConstraintType) -> bool {
        match t {
            LowerBound => self.hasLowerBound(),
            UpperBound => self.hasUpperBound(),
            Equality => self.hasEquality(),
            Disequality => self.hasDisequality(),
        }
    }

    pub fn getLowerBound(&self) -> ConstraintP {
        Assert!(self.hasLowerBound());
        pointerTo(&self.d_lowerBound)
    }
    pub fn getUpperBound(&self) -> ConstraintP {
        Assert!(self.hasUpperBound());
        pointerTo(&self.d_upperBound)
    }
    pub fn getEquality(&self) -> ConstraintP {
        Assert!(self.hasEquality());
        pointerTo(&self.d_equality)
    }
    pub fn getDisequality(&self) -> ConstraintP {
        Assert!(self.hasDisequality());
        pointerTo(&self.d_disequality)
    }

    pub fn getConstraintOfType(&self, t: ConstraintType) -> ConstraintP {
        match t {
            LowerBound => {
                Assert!(self.hasLowerBound());
                pointerTo(&self.d_lowerBound)
            }
            Equality => {
                Assert!(self.hasEquality());
                pointerTo(&self.d_equality)
            }
            UpperBound => {
                Assert!(self.hasUpperBound());
                pointerTo(&self.d_upperBound)
            }
            Disequality => {
                Assert!(self.hasDisequality());
                pointerTo(&self.d_disequality)
            }
        }
    }

    /// Returns true if any of the constraints are non-null.
    pub fn empty(&self) -> bool {
        !(self.hasLowerBound()
            || self.hasUpperBound()
            || self.hasEquality()
            || self.hasDisequality())
    }

    /// Remove the constraint of the type t from the collection.
    /// Returns true if the ValueCollection is now empty.
    /// If true is returned, d_value is now NULL.
    pub fn remove(&mut self, t: ConstraintType) {
        match t {
            LowerBound => {
                Assert!(self.hasLowerBound());
                self.d_lowerBound = None;
            }
            Equality => {
                Assert!(self.hasEquality());
                self.d_equality = None;
            }
            UpperBound => {
                Assert!(self.hasUpperBound());
                self.d_upperBound = None;
            }
            Disequality => {
                Assert!(self.hasDisequality());
                self.d_disequality = None;
            }
        }
    }

    /// Adds a constraint to the set.
    /// The collection must not have a constraint of that type already.
    ///
    /// eikon: it takes the constraint, whose `Rc` its caller holds.
    pub fn add(&mut self, c: &ConstraintP) {
        Assert!(*c != NullConstraint);
        let c = c.get();

        Assert!(self.empty() || self.getVariable() == c.getVariable());
        Assert!(self.empty() || self.getValue() == *c.getValue());

        match c.getType() {
            LowerBound => {
                Assert!(!self.hasLowerBound());
                self.d_lowerBound = Some(c);
            }
            Equality => {
                Assert!(!self.hasEquality());
                self.d_equality = Some(c);
            }
            UpperBound => {
                Assert!(!self.hasUpperBound());
                self.d_upperBound = Some(c);
            }
            Disequality => {
                Assert!(!self.hasDisequality());
                self.d_disequality = Some(c);
            }
        }
    }

    pub fn push_into(&self, vec: &mut Vec<ConstraintP>) {
        if self.hasEquality() {
            vec.push(pointerTo(&self.d_equality));
        }
        if self.hasLowerBound() {
            vec.push(pointerTo(&self.d_lowerBound));
        }
        if self.hasUpperBound() {
            vec.push(pointerTo(&self.d_upperBound));
        }
        if self.hasDisequality() {
            vec.push(pointerTo(&self.d_disequality));
        }
    }

    pub fn nonNull(&self) -> ConstraintP {
        // This can be optimized by caching, but this is not necessary yet!
        /* "Premature optimization is the root of all evil." */
        if self.hasLowerBound() {
            pointerTo(&self.d_lowerBound)
        } else if self.hasUpperBound() {
            pointerTo(&self.d_upperBound)
        } else if self.hasEquality() {
            pointerTo(&self.d_equality)
        } else if self.hasDisequality() {
            pointerTo(&self.d_disequality)
        } else {
            NullConstraint
        }
    }

    pub fn getVariable(&self) -> ArithVar {
        Assert!(!self.empty());
        self.nonNull().get().getVariable()
    }
    pub fn getValue(&self) -> DeltaRational {
        Assert!(!self.empty());
        self.nonNull().get().getValue().clone()
    }
}

/// A Map of ValueCollections sorted by the associated DeltaRational values.
///
/// Discussion:
/// While it is more natural to consider this a set, this cannot be a set as
/// in sets the type of both iterator and const_iterator in sets are
/// "constant iterators".  We require iterators that dereference to
/// ValueCollection&.
///
/// See:
/// http://gcc.gnu.org/onlinedocs/libstdc++/ext/lwg-defects.html#103
pub type SortedConstraintMap = BTreeMap<DeltaRational, ValueCollection>;

/// A Pair associating a variables and a Sorted ConstraintSet.
pub struct PerVariableDatabase {
    pub d_var: ArithVar,
    pub d_constraints: SortedConstraintMap,
    // x ? c_1, x ? c_2, x ? c_3, ...
    // where ? is a non-empty subset of {lb, ub, eq}
    // c_1 < c_2 < c_3 < ...
}

impl PerVariableDatabase {
    pub fn new(v: ArithVar) -> PerVariableDatabase {
        PerVariableDatabase {
            d_var: v,
            d_constraints: SortedConstraintMap::new(),
        }
    }

    pub fn empty(&self) -> bool {
        self.d_constraints.is_empty()
    }
}

/// If proofs are on, there is a vector of rationals for farkas coefficients.
/// This is the owner of the memory for the vector, and calls delete upon
/// cleanup.
#[derive(Clone)]
pub struct ConstraintRule {
    pub d_constraint: ConstraintP,
    pub d_proofType: ArithProofType,
    pub d_antecedentEnd: AntecedentId,

    /// In this comment, we abbreviate ConstraintDatabase::d_antecedents
    /// and d_farkasCoefficients as ans and fc.
    ///
    /// This list is always empty if proofs are not enabled.
    ///
    /// If proofs are enabled, the proof of constraint c at p in ans[p] of
    /// length n is (NullConstraint, ans[p-(n-1)], ... , ans[p-1], ans[p])
    ///
    /// Farkas' proofs show a contradiction with the negation of c, c_not =
    /// c->getNegation().
    ///
    /// We treat the position for NullConstraint (p-n) as the position for the
    /// farkas coefficient for so we pretend c_not is ans[p-n]. So this
    /// correlation for the constraints we are going to use: (c_not,
    /// ans[p-n+(1)], ... , ans[p-n+(n-1)], ans[p-n+(n)]) With the
    /// coefficients at positions: (fc[0], fc[1)], ... fc[n])
    ///
    /// The index of the constraints in the proof are {i | i <= 0 <= n] }
    /// (with c_not being p-n). Partition the indices into L, U, and E, the
    /// lower bounds, the upper bounds and equalities.
    ///
    /// We standardize the proofs to be upper bound oriented following the
    /// convention: A x <= b with the proof witness of the form (lambda) Ax <=
    /// (lambda) b and lambda >= 0.
    ///
    /// To accomplish this cleanly, the fc coefficients must be negative for
    /// lower bounds. The signs of equalities can be either positive or
    /// negative.
    ///
    /// Thus the proof corresponds to (with multiplication over
    /// inequalities):
    /// ```text
    ///    \sum_{u in U} fc[u] ans[p-n+u] + \sum_{e in E} fc[e] ans[p-n+e]
    ///  + \sum_{l in L} fc[l] ans[p-n+l]
    /// |= 0 < 0
    /// ```
    /// where fc[u] > 0, fc[l] < 0, and fc[e] != 0 (i.e. it can be either
    /// +/-).
    ///
    /// There is no requirement that the proof is minimal.
    /// We do however use all of the constraints by requiring non-zero
    /// coefficients.
    pub d_farkasCoefficients: Option<Rc<RationalVector>>,
}

impl ConstraintRule {
    /// eikon: the constructors `ConstraintRule(con, pt)`,
    /// `ConstraintRule(con, pt, antecedentEnd)` and
    /// `ConstraintRule(con, pt, antecedentEnd, coeffs)`.
    pub fn new(
        con: &ConstraintP,
        pt: ArithProofType,
        antecedentEnd: Option<AntecedentId>,
        coeffs: Option<Rc<RationalVector>>,
    ) -> ConstraintRule {
        Assert!(con.get().isProofProducing() || coeffs.is_none());
        ConstraintRule {
            d_constraint: con.clone(),
            d_proofType: pt,
            d_antecedentEnd: antecedentEnd.unwrap_or(AntecedentIdSentinel),
            d_farkasCoefficients: coeffs,
        }
    }
}

#[derive(Default)]
pub struct ConstraintRuleCleanup;

impl CleanUp<ConstraintRule> for ConstraintRuleCleanup {
    fn call(&self, crp: &mut ConstraintRule) {
        let constraint = crp.d_constraint.get();
        Assert!(constraint.d_crid.get() != ConstraintRuleIdSentinel);
        constraint.d_crid.set(ConstraintRuleIdSentinel);
        if constraint.isProofProducing() && crp.d_farkasCoefficients.is_some() {
            crp.d_farkasCoefficients = None;
        }
    }
}

#[derive(Default)]
pub struct CanBePropagatedCleanup;

impl CleanUp<ConstraintP> for CanBePropagatedCleanup {
    fn call(&self, constraint: &mut ConstraintP) {
        let constraint = constraint.get();
        Assert!(constraint.d_canBePropagated.get());
        constraint.d_canBePropagated.set(false);
    }
}

#[derive(Default)]
pub struct AssertionOrderCleanup;

impl CleanUp<ConstraintP> for AssertionOrderCleanup {
    fn call(&self, constraint: &mut ConstraintP) {
        let constraint = constraint.get();
        Assert!(constraint.assertedToTheTheory());
        constraint.d_assertionOrder.set(AssertionOrderSentinel);
        *constraint.d_witness.borrow_mut() = TNode::null();
        Assert!(!constraint.assertedToTheTheory());
    }
}

#[derive(Default)]
pub struct SplitCleanup;

impl CleanUp<ConstraintP> for SplitCleanup {
    fn call(&self, constraint: &mut ConstraintP) {
        let constraint = constraint.get();
        Assert!(constraint.d_split.get());
        constraint.d_split.set(false);
    }
}

/// eikon: a proof that cvc5 would dereference, which must not be null.
fn nonNull(pf: Option<Pf>) -> Pf {
    pf.expect("a null proof dereferenced")
}

pub struct Constraint {
    d_this: Weak<Constraint>,

    /// The ArithVar associated with the constraint.
    d_variable: ArithVar,

    /// The type of the Constraint.
    d_type: ConstraintType,

    /// The DeltaRational value with the constraint.
    d_value: DeltaRational,

    /// A pointer to the associated database for the Constraint.
    d_database: RefCell<Option<Weak<ConstraintDatabase>>>,

    /// This is the Node that has been associated with the constraint.
    /// For pointer types, this is also the "witness" for the
    /// constraint.
    d_literal: RefCell<Node>,

    /// Pointer to the negation of the Constraint.
    d_negation: RefCell<ConstraintP>,

    /// This is true if the associated node can be propagated.
    ///
    /// This should be enabled if the node has been preregistered.
    ///
    /// Sat Context Dependent.
    /// This is initially false.
    d_canBePropagated: Cell<bool>,

    /// This is the order the constraint was asserted to the theory.
    /// If this has been set, the node can be used in conflicts.
    /// If this is c.d_assertedOrder < d.d_assertedOrder, then c can be used
    /// in the explanation of d.
    ///
    /// This should be set after the literal is dequeued by
    /// Theory::get().
    ///
    /// Sat Context Dependent.
    /// This is initially AssertionOrderSentinel.
    d_assertionOrder: Cell<AssertionOrder>,

    /// This is guaranteed to be on the fact queue.
    /// For example if x + y = x + 1 is on the fact queue, then use this
    d_witness: RefCell<TNode>,

    /// The position of the constraint in the constraint rule id.
    ///
    /// Sat Context Dependent.
    /// This is initially
    d_crid: Cell<ConstraintRuleID>,

    /// True if the equality has been split.
    /// Only meaningful if ConstraintType == Equality.
    ///
    /// User Context Dependent.
    /// This is initially false.
    d_split: Cell<bool>,

    /// Are we producing proofs?
    d_produceProofs: bool,
}

impl Constraint {
    /// This begins construction of a minimal constraint.
    ///
    /// This should only be called by ConstraintDatabase.
    ///
    /// Because of circular dependencies a Constraint is not fully valid until
    /// initialize has been called on it.
    pub fn new(
        x: ArithVar,
        t: ConstraintType,
        v: &DeltaRational,
        produceProofs: bool,
    ) -> Rc<Constraint> {
        let c = Rc::new_cyclic(|this: &Weak<Constraint>| Constraint {
            d_this: this.clone(),
            d_variable: x,
            d_type: t,
            d_value: v.clone(),
            d_database: RefCell::new(None),
            d_literal: RefCell::new(Node::null()),
            d_negation: RefCell::new(NullConstraint),
            d_canBePropagated: Cell::new(false),
            d_assertionOrder: Cell::new(AssertionOrderSentinel),
            d_witness: RefCell::new(TNode::null()),
            d_crid: Cell::new(ConstraintRuleIdSentinel),
            d_split: Cell::new(false),
            d_produceProofs: produceProofs,
        });
        Assert!(!c.initialized());
        c
    }

    /// eikon: `this`.
    pub fn this(&self) -> ConstraintP {
        ConstraintP::new(&self.d_this.get())
    }

    /// eikon: `d_database`, followed.
    fn database(&self) -> Rc<ConstraintDatabase> {
        self.d_database
            .borrow()
            .as_ref()
            .expect("a constraint without a database")
            .get()
    }

    /// Returns the constraint of the given type for the comparison.
    pub fn constraintTypeOfComparison(cmp: &Comparison) -> ConstraintType {
        let k = cmp.comparisonKind_self();
        match k {
            Kind::LT | Kind::LEQ => {
                let l = cmp.getLeft();
                if l.leadingCoefficientIsPositive() {
                    // (< x c)
                    UpperBound
                } else {
                    LowerBound // (< (-x) c)
                }
            }
            Kind::GT | Kind::GEQ => {
                let l = cmp.getLeft();
                if l.leadingCoefficientIsPositive() {
                    LowerBound // (> x c)
                } else {
                    UpperBound // (> (-x) c)
                }
            }
            Kind::EQUAL => Equality,
            Kind::DISTINCT => Disequality,
            _ => Unhandled!("{}", k.toString()),
        }
    }

    pub fn getType(&self) -> ConstraintType {
        self.d_type
    }

    pub fn getVariable(&self) -> ArithVar {
        self.d_variable
    }

    pub fn getValue(&self) -> &DeltaRational {
        &self.d_value
    }

    pub fn getNegation(&self) -> ConstraintP {
        self.d_negation.borrow().clone()
    }

    pub fn isEquality(&self) -> bool {
        self.d_type == Equality
    }
    pub fn isDisequality(&self) -> bool {
        self.d_type == Disequality
    }
    pub fn isLowerBound(&self) -> bool {
        self.d_type == LowerBound
    }
    pub fn isUpperBound(&self) -> bool {
        self.d_type == UpperBound
    }
    pub fn isStrictUpperBound(&self) -> bool {
        Assert!(self.isUpperBound());
        self.getValue().infinitesimalSgn() < 0
    }

    pub fn isStrictLowerBound(&self) -> bool {
        Assert!(self.isLowerBound());
        self.getValue().infinitesimalSgn() > 0
    }

    pub fn isSplit(&self) -> bool {
        self.d_split.get()
    }

    /// Splits the node in the user context.
    /// Returns a lemma that is assumed to be true for the rest of the user
    /// context. Constraint must be an equality or disequality.
    pub fn split(&self) -> TrustNode {
        Assert!(self.isEquality() || self.isDisequality());

        let isEq = self.isEquality();

        let eq = if isEq {
            self.this()
        } else {
            self.getNegation()
        };
        let diseq = if isEq {
            self.getNegation()
        } else {
            self.this()
        };

        let eqNode: TNode = TNode::from(&eq.get().getLiteral());
        Assert!(eqNode.getKind() == Kind::EQUAL);
        let lhs = eqNode[0].clone();
        let rhs = eqNode[1].clone();

        let db = self.database();
        let nm = db.base.nodeManager();
        let leqNode = NodeBuilder::new(&nm, Some(Kind::LEQ))
            .append(&lhs)
            .append(&rhs)
            .constructNode();
        let ltNode = NodeBuilder::new(&nm, Some(Kind::LT))
            .append(&lhs)
            .append(&rhs)
            .constructNode();
        let gtNode = NodeBuilder::new(&nm, Some(Kind::GT))
            .append(&lhs)
            .append(&rhs)
            .constructNode();
        let geqNode = NodeBuilder::new(&nm, Some(Kind::GEQ))
            .append(&lhs)
            .append(&rhs)
            .constructNode();

        let lemma = NodeBuilder::new(&nm, Some(Kind::OR))
            .append(&leqNode)
            .append(&geqNode)
            .constructNode();

        let trustedLemma = if db.isProofEnabled() {
            let pnm = db.d_pnm.as_ref().unwrap().get();
            // Farkas proof that this works.
            let nLeqPf = pnm.mkAssume(&leqNode.negate());
            let gtPf = nonNull(ensurePredTransform(&pnm, &nLeqPf, &gtNode));
            let nGeqPf = pnm.mkAssume(&geqNode.negate());
            let ltPf = nonNull(ensurePredTransform(&pnm, &nGeqPf, &ltNode));
            let args = vec![gtPf, ltPf];
            let coeffs = vec![
                nm.mkConstReal(&Rational::from(-1)),
                nm.mkConstReal(&Rational::from(1)),
            ];
            let coeffsUse = getMacroSumUbCoeff(&nm, &args, &coeffs);
            let sumPf = nonNull(pnm.mkNode(
                ProofRule::MACRO_ARITH_SCALE_SUM_UB,
                &args,
                &coeffsUse,
                &Node::null(),
            ));
            let botPf = nonNull(ensurePredTransform(&pnm, &sumPf, &nm.mkConst(&false)));
            let mut a = vec![leqNode.negate(), geqNode.negate()];
            let notAndNotPf = nonNull(pnm.mkScope(&botPf, &mut a, true, false, &Node::null()));
            // No need to ensure that the expected node aggrees with `a`
            // because we are not providing an expected node.
            let orNotNotPf =
                nonNull(pnm.mkNode(ProofRule::NOT_AND, &[notAndNotPf], &[], &Node::null()));
            let orPf = ensurePredTransform(&pnm, &orNotNotPf, &lemma);
            db.pfGen().mkTrustNode(&lemma, orPf.as_ref(), false)
        } else {
            TrustNode::mkTrustLemma(&lemma, None)
        };

        eq.get().database().pushSplitWatch(&eq);
        diseq.get().database().pushSplitWatch(&diseq);

        trustedLemma
    }

    /// Returns true if the node can be propagated.
    pub fn canBePropagated(&self) -> bool {
        self.d_canBePropagated.get()
    }

    /// Set the node as having a proof and being an assumption.
    /// The node must be assertedToTheTheory().
    ///
    /// Precondition: negationHasProof() == inConflict.
    pub fn setCanBePropagated(&self) {
        Assert!(!self.canBePropagated());
        self.database().pushCanBePropagatedWatch(&self.this());
    }

    /// Sets the node to be preregistered.
    pub fn setPreregistered(&self) {
        self.setCanBePropagated();
        self.getNegation().get().setCanBePropagated();
    }

    /// Returns true if the constraint has been asserted to the theory.
    pub fn assertedToTheTheory(&self) -> bool {
        Assert!(
            (self.d_assertionOrder.get() < AssertionOrderSentinel)
                != self.d_witness.borrow().isNull()
        );
        self.d_assertionOrder.get() < AssertionOrderSentinel
    }
    pub fn getWitness(&self) -> TNode {
        Assert!(self.assertedToTheTheory());
        self.d_witness.borrow().clone()
    }

    pub fn assertedBefore(&self, time: AssertionOrder) -> bool {
        self.d_assertionOrder.get() < time
    }

    /// Sets the witness literal for a node being on the assertion stack.
    ///
    /// If the negation of the node is true, inConflict must be true.
    /// If the negation of the node is false, inConflict must be false.
    /// Hence, negationHasProof() == inConflict.
    ///
    /// This replaces:
    ///   void setAssertedToTheTheory(TNode witness);
    ///   void setAssertedToTheTheoryWithNegationTrue(TNode witness);
    pub fn setAssertedToTheTheory(&self, witness: &TNode, nowInConflict: bool) {
        Assert!(self.hasLiteral());
        Assert!(!self.assertedToTheTheory());
        Assert!(self.negationHasProof() == nowInConflict);
        let _ = nowInConflict;
        self.database()
            .pushAssertionOrderWatch(&self.this(), witness);
    }

    pub fn hasLiteral(&self) -> bool {
        !self.d_literal.borrow().isNull()
    }

    /// Set the literal of this constraint, which is n, whose normal form is
    /// nn.
    pub fn setLiteral(&self, n: &Node, nn: &Node) {
        // Note that we check the normal form nn of the literal here, not the
        // literal n itself. The literal may be an equality that is not in
        // normal form, e.g. (= (+ x 1) 2), (= 1 x) or (= (to_real x) 0.0),
        // since the rewriter does not normalize equalities, see
        // rewriter::normalizeEquality.
        Assert!(Comparison::isNormalAtom(nn));
        Assert!(self.sanityChecking(nn));
        let _ = nn;
        let db = self.database();
        {
            let mut map = db.d_nodetoConstraintMap.borrow_mut();
            Assert!(!map.contains_key(n));
            map.insert(n.clone(), self.this());
        }
        if self.hasLiteral() {
            // Multiple atoms may normalize to the same constraint. This is
            // possible for equalities, whose rewritten form retains the type
            // of the original equality, e.g. both (= x 0) and
            // (= (to_real x) 0.0) may occur for an integer variable x. We
            // keep the first such atom as the literal of this constraint and
            // remember the others so that the node-to-constraint map can be
            // cleaned up when this constraint is deleted. Note the
            // constraint may still be asserted or explained using any of
            // these atoms, which is handled by tracking the witness of the
            // assertion.
            db.d_altLiterals
                .borrow_mut()
                .entry(self.this())
                .or_default()
                .push(n.clone());
            return;
        }
        *self.d_literal.borrow_mut() = n.clone();
    }

    pub fn getLiteral(&self) -> Node {
        Assert!(self.hasLiteral());
        self.d_literal.borrow().clone()
    }

    /// Gets a literal in the normal form suitable for proofs.
    /// That is, (sum of non-const monomials) >< const.
    ///
    /// This is a sort of canonical literal for this constraint.
    ///
    /// This is distinct from getLiteral, which returns the literal used for
    /// the SAT solver, which is not in this form.
    pub fn getProofLiteral(&self) -> Node {
        let db = self.database();
        let avariables = db.d_avariables.get();
        Assert!(avariables.hasNode(self.d_variable));
        let varPart = avariables.asNode(self.d_variable);
        let mut neg = false;
        let cmp = match self.d_type {
            UpperBound => {
                if self.d_value.infinitesimalIsZero() {
                    Kind::LEQ
                } else {
                    Kind::LT
                }
            }
            LowerBound => {
                if self.d_value.infinitesimalIsZero() {
                    Kind::GEQ
                } else {
                    Kind::GT
                }
            }
            Equality => Kind::EQUAL,
            Disequality => {
                neg = true;
                Kind::EQUAL
            }
        };
        let nm = db.base.nodeManager();
        let constPart = NodeManager::mkConstRealOrInt_type(
            &varPart.getType(None),
            self.d_value.getNoninfinitesimalPart(),
        );
        let posLit = nm.mkNode(cmp, (&varPart, &constPart));
        if neg { posLit.negate() } else { posLit }
    }

    /// Set the node as having a proof and being an assumption.
    /// The node must be assertedToTheTheory().
    ///
    /// Precondition: negationHasProof() == inConflict.
    ///
    /// Effect:
    ///  isAssumption() = true
    ///  inConflict() = inConflict
    pub fn setAssumption(&self, nowInConflict: bool) {
        Assert!(!self.hasProof());
        Assert!(self.negationHasProof() == nowInConflict);
        Assert!(self.hasLiteral());
        Assert!(self.assertedToTheTheory());

        self.database().pushConstraintRule(&ConstraintRule::new(
            &self.this(),
            AssumeAP,
            None,
            None,
        ));

        Assert!(self.inConflict() == nowInConflict);
    }

    /// True if the this constraint has a proof and is an assumption.
    pub fn isAssumption(&self) -> bool {
        self.getProofType() == AssumeAP
    }

    /// Returns true if the constraint is producing proofs.
    pub fn isProofProducing(&self) -> bool {
        self.d_produceProofs
    }

    /// Set the constraint to have an EqualityEngine proof.
    pub fn setEqualityEngineProof(&self) {
        Assert!(self.truthIsUnknown());
        Assert!(self.hasLiteral());
        self.database().pushConstraintRule(&ConstraintRule::new(
            &self.this(),
            EqualityEngineAP,
            None,
            None,
        ));
    }

    pub fn hasEqualityEngineProof(&self) -> bool {
        self.getProofType() == EqualityEngineAP
    }

    /// True if the constraint has a proof and is an internal assumption.
    pub fn isInternalAssumption(&self) -> bool {
        self.getProofType() == InternalAssumeAP
    }

    /// Writes an explanation of a constraint into the node builder.
    /// Pushes back an explanation that is acceptable to send to the sat
    /// solver. nb is assumed to be an AND.
    ///
    /// This is the minimum fringe of the implication tree s.t.
    /// every constraint is assertedToTheTheory() or hasEqualityEngineProof().
    ///
    /// This is not appropriate for propagation!
    /// Use explainForPropagation() instead.
    pub fn externalExplainByAssertions(&self, nb: &mut NodeBuilder) -> Option<Pf> {
        self.externalExplain(nb, AssertionOrderSentinel)
    }

    /// Equivalent to calling externalExplainByAssertions on all constraints
    /// in b
    pub fn externalExplainByAssertions_vec(nm: &NodeManager, b: &ConstraintCPVec) -> Node {
        Constraint::externalExplain_vec(nm, b, AssertionOrderSentinel)
    }

    /// The static overload of two constraints.
    pub fn externalExplainByAssertions_pair(
        nm: &NodeManager,
        a: &ConstraintCP,
        b: &ConstraintCP,
    ) -> Node {
        let mut nb = NodeBuilder::new(nm, Some(Kind::AND));
        a.get().externalExplainByAssertions(&mut nb);
        b.get().externalExplainByAssertions(&mut nb);
        nb.constructNode()
    }

    /// Returns a explanation of a propagation by the ConstraintDatabase.
    /// The constraint must have a proof.
    /// The constraint cannot be an assumption.
    ///
    /// This is the minimal fringe of the implication tree (excluding the
    /// constraint itself) s.t. every constraint is assertedToTheTheory() or
    /// hasEqualityEngineProof().
    ///
    /// All return antecedents must be < AssertionOrder(this).
    pub fn externalExplainForPropagation(&self, lit: &TNode) -> TrustNode {
        Assert!(self.hasProof());
        Assert!(!self.isAssumption());
        Assert!(!self.isInternalAssumption());
        let db = self.database();
        let nm = db.base.nodeManager();
        let mut nb = NodeBuilder::new(&nm, Some(Kind::AND));
        let mut pfFromAssumptions = self.externalExplain(&mut nb, self.d_assertionOrder.get());
        let n = mkAndFromBuilder(&nm, &mut nb);
        if db.isProofEnabled() {
            let mut assumptions: Vec<Node> = Vec::new();
            if n.getKind() == Kind::AND {
                assumptions.extend(n.begin().map(Node::from));
            } else {
                assumptions.push(n.clone());
            }
            let pnm = db.d_pnm.as_ref().unwrap().get();
            let lit = Node::from(lit);
            if self.getProofLiteral() != lit {
                pfFromAssumptions = ensurePredTransform(&pnm, &nonNull(pfFromAssumptions), &lit);
            }
            let pf = pnm.mkScope(
                &nonNull(pfFromAssumptions),
                &mut assumptions,
                true,
                false,
                &Node::null(),
            );
            db.pfGen()
                .mkTrustedPropagation(&lit, &nm.mkAnd(&assumptions), pf.as_ref())
        } else {
            TrustNode::mkTrustPropExp(&Node::from(lit), &n, None)
        }
    }

    /// Returns an explanation of that was used to prove the conflict.
    pub fn externalExplainConflict(&self) -> TrustNode {
        Assert!(self.inConflict());
        let db = self.database();
        let nm = db.base.nodeManager();
        let mut nb = NodeBuilder::new(&nm, Some(Kind::AND));
        let pf1 = self.externalExplainByAssertions(&mut nb);
        let neg = self.getNegation().get();
        let not2 = neg.getProofLiteral().negate();
        let pf2 = neg.externalExplainByAssertions(&mut nb);
        let n = mkAndFromBuilder(&nm, &mut nb);
        if db.isProofEnabled() {
            let pnm = db.d_pnm.as_ref().unwrap().get();
            let pfNot2 = nonNull(ensurePredTransform(&pnm, &nonNull(pf1), &not2));
            let mut lits: Vec<Node> = Vec::new();
            if n.getKind() == Kind::AND {
                lits.extend(n.begin().map(Node::from));
            } else {
                lits.push(n.clone());
            }
            let pf2 = nonNull(pf2);
            let bot = if not2.getKind() == Kind::NOT {
                pnm.mkNode(ProofRule::CONTRA, &[pf2, pfNot2], &[], &Node::null())
            } else {
                pnm.mkNode(ProofRule::CONTRA, &[pfNot2, pf2], &[], &Node::null())
            };
            let confPf = pnm.mkScope(&nonNull(bot), &mut lits, true, false, &Node::null());
            db.pfGen()
                .mkTrustNode(&nm.mkAnd(&lits), confPf.as_ref(), true)
        } else {
            TrustNode::mkTrustConflict(&n, None)
        }
    }

    /// The constraint is known to be true.
    pub fn hasProof(&self) -> bool {
        self.d_crid.get() != ConstraintRuleIdSentinel
    }

    /// The negation of the constraint is known to hold.
    pub fn negationHasProof(&self) -> bool {
        self.getNegation().get().hasProof()
    }

    /// Neither the contraint has a proof nor the negation has a proof.
    pub fn truthIsUnknown(&self) -> bool {
        !self.hasProof() && !self.negationHasProof()
    }

    /// This is a synonym for hasProof().
    pub fn isTrue(&self) -> bool {
        self.hasProof()
    }

    /// Both the constraint and its negation are true.
    pub fn inConflict(&self) -> bool {
        self.hasProof() && self.negationHasProof()
    }

    /// Returns the constraint that corresponds to taking
    ///    x r ceiling(getValue()) where r is the node's getType().
    /// Esstentially this is an up branch.
    pub fn getCeiling(&self) -> ConstraintP {
        Assert!(self.getValue().getInfinitesimalPart().sgn() > 0);

        let ceiling = DeltaRational::from(Rational::from(self.getValue().ceiling()));
        self.database()
            .getConstraint(self.getVariable(), self.getType(), &ceiling)
    }

    /// Returns the constraint that corresponds to taking
    ///    x r floor(getValue()) where r is the node's getType().
    /// Esstentially this is a down branch.
    pub fn getFloor(&self) -> ConstraintP {
        Assert!(self.getValue().getInfinitesimalPart().sgn() < 0);

        let floor = DeltaRational::from(Rational::from(self.getValue().floor()));
        self.database()
            .getConstraint(self.getVariable(), self.getType(), &floor)
    }

    /// eikon: returns the `Rc` of the new constraint.
    pub fn makeNegation(
        v: ArithVar,
        t: ConstraintType,
        r: &DeltaRational,
        produceProofs: bool,
    ) -> Rc<Constraint> {
        match t {
            LowerBound => {
                Assert!(r.infinitesimalSgn() >= 0);
                if r.infinitesimalSgn() > 0 {
                    Assert!(*r.getInfinitesimalPart() == 1);
                    // make (not (v > r)), which is (v <= r)
                    let dropInf =
                        DeltaRational::new(r.getNoninfinitesimalPart(), &Rational::from(0));
                    Constraint::new(v, UpperBound, &dropInf, produceProofs)
                } else {
                    Assert!(r.infinitesimalSgn() == 0);
                    // make (not (v >= r)), which is (v < r)
                    let addInf =
                        DeltaRational::new(r.getNoninfinitesimalPart(), &Rational::from(-1));
                    Constraint::new(v, UpperBound, &addInf, produceProofs)
                }
            }
            UpperBound => {
                Assert!(r.infinitesimalSgn() <= 0);
                if r.infinitesimalSgn() < 0 {
                    Assert!(*r.getInfinitesimalPart() == -1);
                    // make (not (v < r)), which is (v >= r)
                    let dropInf =
                        DeltaRational::new(r.getNoninfinitesimalPart(), &Rational::from(0));
                    Constraint::new(v, LowerBound, &dropInf, produceProofs)
                } else {
                    Assert!(r.infinitesimalSgn() == 0);
                    // make (not (v <= r)), which is (v > r)
                    let addInf =
                        DeltaRational::new(r.getNoninfinitesimalPart(), &Rational::from(1));
                    Constraint::new(v, LowerBound, &addInf, produceProofs)
                }
            }
            Equality => Constraint::new(v, Disequality, r, produceProofs),
            Disequality => Constraint::new(v, Equality, r, produceProofs),
        }
    }

    /// eikon: a copy of the ValueCollection that holds this constraint.
    pub fn getValueCollection(&self) -> ValueCollection {
        self.database().getVariableSCM(self.d_variable)[&self.d_value].clone()
    }

    pub fn getStrictlyWeakerUpperBound(&self, hasLiteral: bool, asserted: bool) -> ConstraintP {
        let db = self.database();
        let mut i = self.d_value.clone();
        while let Some((key, vc)) = db.scmNext(self.d_variable, Some(&i)) {
            i = key;
            if vc.hasUpperBound() {
                let weaker = vc.getUpperBound();
                let w = weaker.get();
                if (!hasLiteral || w.hasLiteral()) && (!asserted || w.assertedToTheTheory()) {
                    return weaker;
                }
            }
        }

        NullConstraint
    }

    pub fn getStrictlyWeakerLowerBound(&self, hasLiteral: bool, asserted: bool) -> ConstraintP {
        Assert!(self.initialized());
        Assert!(!asserted || hasLiteral);

        let db = self.database();
        let mut i = self.d_value.clone();
        while let Some((key, vc)) = db.scmPrev(self.d_variable, Some(&i)) {
            i = key;
            if vc.hasLowerBound() {
                let weaker = vc.getLowerBound();
                let w = weaker.get();

                // asserted -> hasLiteral
                // hasLiteral -> weaker->hasLiteral()
                // asserted -> weaker->assertedToTheTheory()
                if (!hasLiteral || w.hasLiteral()) && (!asserted || w.assertedToTheTheory()) {
                    return weaker;
                }
            }
        }
        NullConstraint
    }

    /// Marks a the constraint c as being entailed by a.
    /// The Farkas proof 1*(a) + -1 (c) |= 0<0
    ///
    /// After calling impliedByUnate(), the caller should either raise a
    /// conflict or try call tryToPropagate().
    ///
    /// Example:
    ///    x <= a and a < b
    /// |= x <= b
    /// ---
    ///  1*(x <= a) + (-1)*(x > b) => (0 <= a-b)
    pub fn impliedByUnate(&self, nm: &NodeManager, imp: &ConstraintCP, nowInConflict: bool) {
        Assert!(!self.hasProof());
        Assert!(imp.get().hasProof());
        Assert!(self.negationHasProof() == nowInConflict);
        let _ = nowInConflict;

        let db = self.database();
        db.d_antecedents.push_back(&NullConstraint);
        db.d_antecedents.push_back(imp);

        let antecedentEnd = db.d_antecedents.size() - 1;

        let coeffs = if self.d_produceProofs {
            let sgns = Constraint::unateFarkasSigns(&self.getNegation(), imp);

            let first = Rational::from(sgns.0);
            let second = Rational::from(sgns.1);

            Some(Rc::new(vec![first, second]))
        } else {
            None
        };

        // no need to delete coeffs the memory is owned by ConstraintRule
        db.pushConstraintRule(&ConstraintRule::new(
            &self.this(),
            FarkasAP,
            Some(antecedentEnd),
            coeffs,
        ));

        Assert!(self.inConflict() == nowInConflict);
        Assert!(self.wellFormedFarkasProof(nm));
        let _ = nm;
    }

    /// Marks a the constraint c as being entailed by a.
    /// The reason has to do with integer bound tightening.
    ///
    /// After calling impliedByIntTighten(), the caller should either raise a
    /// conflict or try call tryToPropagate().
    pub fn impliedByIntTighten(&self, a: &ConstraintCP, nowInConflict: bool) {
        Assert!(!self.hasProof());
        Assert!(self.negationHasProof() == nowInConflict);
        Assert!(a.get().hasProof());
        let _ = nowInConflict;

        let db = self.database();
        db.d_antecedents.push_back(&NullConstraint);
        db.d_antecedents.push_back(a);
        let antecedentEnd = db.d_antecedents.size() - 1;
        db.pushConstraintRule(&ConstraintRule::new(
            &self.this(),
            IntTightenAP,
            Some(antecedentEnd),
            None,
        ));

        Assert!(self.inConflict() == nowInConflict);
    }

    /// This is a lemma of the form:
    ///   x < d or x = d or x > d
    /// The current constraint c is one of the above constraints and {a,b}
    /// are the negation of the other two constraints.
    ///
    /// Preconditions:
    /// - negationHasProof() == inConflict.
    ///
    /// After calling impliedByTrichotomy(), the caller should either raise a
    /// conflict or try call tryToPropagate().
    pub fn impliedByTrichotomy(&self, a: &ConstraintCP, b: &ConstraintCP, nowInConflict: bool) {
        Assert!(!self.hasProof());
        Assert!(self.negationHasProof() == nowInConflict);
        Assert!(a.get().hasProof());
        Assert!(b.get().hasProof());
        let _ = nowInConflict;

        let db = self.database();
        db.d_antecedents.push_back(&NullConstraint);
        db.d_antecedents.push_back(a);
        db.d_antecedents.push_back(b);

        let antecedentEnd = db.d_antecedents.size() - 1;
        db.pushConstraintRule(&ConstraintRule::new(
            &self.this(),
            TrichotomyAP,
            Some(antecedentEnd),
            None,
        ));

        Assert!(self.inConflict() == nowInConflict);
    }

    /// Marks the node as having a Farkas proof.
    ///
    /// Preconditions:
    /// - coeffs == NULL if proofs are off.
    /// - See the comments for ConstraintRule for the form of coeffs when
    ///   proofs are on.
    /// - negationHasProof() == inConflict.
    ///
    /// After calling impliedByFarkas(), the caller should either raise a
    /// conflict or try call tryToPropagate().
    ///
    /// If proofs are off, coeffs == RationalVectorSentinal.
    /// If proofs are on,
    ///   coeffs != RationalVectorSentinal,
    ///   coeffs->size() = a.size() + 1,
    ///   for i in [0,a.size) : coeff[i] corresponds to a[i], and
    ///   coeff.back() corresponds to the current constraint.
    pub fn impliedByFarkas(
        &self,
        nm: &NodeManager,
        a: &ConstraintCPVec,
        coeffs: Option<&RationalVector>,
        nowInConflict: bool,
    ) {
        Assert!(!self.hasProof());
        Assert!(self.negationHasProof() == nowInConflict);
        Assert!(Constraint::allHaveProof(a));

        Assert!(self.d_produceProofs == coeffs.is_some());
        Assert!(!self.d_produceProofs || coeffs.unwrap().len() == a.len() + 1);

        Assert!(!a.is_empty());
        let _ = nowInConflict;

        let db = self.database();
        db.d_antecedents.push_back(&NullConstraint);
        for c_i in a {
            Assert!(c_i.get().hasProof());
            db.d_antecedents.push_back(c_i);
        }
        let antecedentEnd = db.d_antecedents.size() - 1;

        let coeffsCopy = if self.d_produceProofs {
            Assert!(coeffs.is_some());
            Some(Rc::new(coeffs.unwrap().clone()))
        } else {
            None
        };
        db.pushConstraintRule(&ConstraintRule::new(
            &self.this(),
            FarkasAP,
            Some(antecedentEnd),
            coeffsCopy,
        ));

        Assert!(self.inConflict() == nowInConflict);
        Assert!(self.wellFormedFarkasProof(nm));
        let _ = nm;
    }

    /// Generates an implication node, B => getLiteral(),
    /// where B is the result of externalExplainByAssertions(b).
    /// Does not guarantee b is the explanation of the constraint.
    pub fn externalImplication(&self, nm: &NodeManager, b: &ConstraintCPVec) -> Node {
        Assert!(self.hasLiteral());
        let antecedent = Constraint::externalExplainByAssertions_vec(nm, b);
        let implied = self.getLiteral();
        antecedent.impNode(&implied)
    }

    /// The node must have a proof already and be eligible for propagation!
    /// You probably want to call tryToPropagate() instead.
    ///
    /// Preconditions:
    /// - hasProof()
    /// - canBePropagated()
    /// - !assertedToTheTheory()
    pub fn propagate(&self) {
        Assert!(self.hasProof());
        Assert!(self.canBePropagated());
        Assert!(!self.assertedToTheTheory());
        Assert!(!self.isAssumption());
        Assert!(!self.isInternalAssumption());

        self.database().d_toPropagate.push(&self.this());
    }

    /// If the constraint
    ///   canBePropagated() and
    ///   !assertedToTheTheory(),
    /// the constraint is added to the database's propagation queue.
    ///
    /// Precondition:
    /// - hasProof()
    pub fn tryToPropagate(&self) {
        Assert!(self.hasProof());
        Assert!(!self.isAssumption());
        Assert!(!self.isInternalAssumption());

        if self.canBePropagated()
            && !self.assertedToTheTheory()
            && !self.isAssumption()
            && !self.isInternalAssumption()
        {
            self.propagate();
        }
    }

    /// Returns the constraint rule at the position.
    pub fn getConstraintRule(&self) -> ConstraintRule {
        Assert!(self.hasProof());
        let db = self.database();
        db.d_watches
            .as_ref()
            .unwrap()
            .d_constraintProofs
            .index(self.d_crid.get())
            .clone()
    }

    /// Returns true if the node is initialized.
    fn initialized(&self) -> bool {
        self.d_database.borrow().is_some()
    }

    /// This initializes the fields that cannot be set in the constructor due
    /// to circular dependencies.
    ///
    /// eikon: without the iterator `v` (the head of this module).
    fn initialize(&self, db: &Weak<ConstraintDatabase>, negation: &ConstraintP) {
        Assert!(!self.initialized());
        *self.d_database.borrow_mut() = Some(db.clone());
        *self.d_negation.borrow_mut() = negation.clone();
    }

    /// Returns true if the constraint's context-dependent data is not set,
    /// nor its negation's.
    fn safeToGarbageCollect(&self) -> bool {
        // Do not call during destructor as getNegation() may be Null by this
        // point
        Assert!(self.getNegation() != NullConstraint);
        !self.contextDependentDataIsSet() && !self.getNegation().get().contextDependentDataIsSet()
    }

    /// Returns true if the constraint has no context dependent data set.
    fn contextDependentDataIsSet(&self) -> bool {
        self.hasProof() || self.isSplit() || self.canBePropagated() || self.assertedToTheTheory()
    }

    /// Returns true if the node correctly corresponds to the constraint that
    /// is being set.
    fn sanityChecking(&self, n: &Node) -> bool {
        let cmp = Comparison::parseNormalForm(&TNode::from(n));
        let k = cmp.comparisonKind_self();
        let pleft = cmp.normalizedVariablePart();
        Assert!(k == Kind::EQUAL || k == Kind::DISTINCT || pleft.leadingCoefficientIsPositive());
        Assert!(
            k != Kind::EQUAL
                || Monomial::isMember(&if n[0].getKind() == Kind::TO_REAL {
                    n[0][0].clone()
                } else {
                    n[0].clone()
                })
        );
        Assert!(
            k != Kind::DISTINCT
                || Monomial::isMember(&if n[0][0].getKind() == Kind::TO_REAL {
                    n[0][0][0].clone()
                } else {
                    n[0][0].clone()
                })
        );

        let left = TNode::from(pleft.getNode());
        let right = cmp.normalizedDeltaRational();

        let db = self.database();
        let avariables = db.d_avariables.get();

        if avariables.hasArithVar(&left)
            && avariables.asArithVar(&left) == self.getVariable()
            && *self.getValue() == right
        {
            match self.getType() {
                LowerBound | UpperBound => {
                    // Be overapproximate
                    k == Kind::GT || k == Kind::GEQ || k == Kind::LT || k == Kind::LEQ
                }
                Equality => k == Kind::EQUAL,
                Disequality => k == Kind::DISTINCT,
            }
        } else {
            false
        }
    }

    /// Returns the farkas signs of the constraints a and b, the coefficients
    /// of a unate implication proof.
    fn unateFarkasSigns(ca: &ConstraintCP, cb: &ConstraintCP) -> (i32, i32) {
        let ca = ca.get();
        let cb = cb.get();
        let a = ca.getType();
        let b = cb.getType();

        Assert!(a != Disequality);
        Assert!(b != Disequality);

        let mut a_sgn = if a == LowerBound {
            -1
        } else if a == UpperBound {
            1
        } else {
            0
        };
        let mut b_sgn = if b == LowerBound {
            -1
        } else if b == UpperBound {
            1
        } else {
            0
        };

        if a_sgn == 0 && b_sgn == 0 {
            Assert!(a == Equality);
            Assert!(b == Equality);
            Assert!(ca.getValue() != cb.getValue());
            if ca.getValue() < cb.getValue() {
                a_sgn = 1;
                b_sgn = -1;
            } else {
                a_sgn = -1;
                b_sgn = 1;
            }
        } else if a_sgn == 0 {
            Assert!(b_sgn != 0);
            Assert!(a == Equality);
            a_sgn = -b_sgn;
        } else if b_sgn == 0 {
            Assert!(a_sgn != 0);
            Assert!(b == Equality);
            b_sgn = -a_sgn;
        }
        Assert!(a_sgn != 0);
        Assert!(b_sgn != 0);

        (a_sgn, b_sgn)
    }

    /// Returns a explanation of the constraint that is appropriate for
    /// conflicts, built in nb, with its proof.
    ///
    /// This is the minimum fringe of the implication tree s.t. every
    /// constraint is assertedBefore(order) or hasEqualityEngineProof().
    fn externalExplain(&self, nb: &mut NodeBuilder, order: AssertionOrder) -> Option<Pf> {
        Assert!(self.hasProof());
        Assert!(!self.isAssumption() || self.assertedToTheTheory());
        Assert!(!self.isInternalAssumption());
        let mut pf: Option<Pf> = None;

        let db = self.database();
        let pnm = db.d_pnm.as_ref().map(|p| p.get());

        if self.assertedBefore(order) {
            nb.append(self.getWitness());
            if db.isProofEnabled() {
                let pnm = pnm.as_ref().unwrap();
                let assume = pnm.mkAssume(&Node::from(&self.getWitness()));
                // If the witness and literal differ, prove the difference
                // through a rewrite.
                pf = ensurePredTransform(pnm, &assume, &self.getProofLiteral());
            }
        } else if self.hasEqualityEngineProof() {
            // just assume, it will be explained again
            let lit = self.getLiteral();
            if db.isProofEnabled() {
                let pnm = pnm.as_ref().unwrap();
                let a = pnm.mkAssume(&self.getLiteral());
                let plit = self.getProofLiteral();
                pf = ensurePredTransform(pnm, &a, &plit);
            }
            Assert!(lit.getKind() != Kind::AND);
            nb.append(&lit);
        } else {
            Assert!(!self.isAssumption());
            let mut p = self.getEndAntecedent();
            let mut antecedent = db.d_antecedents.index(p).clone();
            let mut children: Vec<Pf> = Vec::new();

            while antecedent != NullConstraint {
                let pn = antecedent.get().externalExplain(nb, order);
                if db.isProofEnabled() {
                    children.push(nonNull(pn));
                }
                p -= 1;
                antecedent = db.d_antecedents.index(p).clone();
            }

            if db.isProofEnabled() {
                let pnm = pnm.as_ref().unwrap();
                match self.getProofType() {
                    AssumeAP | EqualityEngineAP => {
                        Unreachable!("These should be handled above");
                    }
                    FarkasAP => {
                        // Per docs in constraint.h,
                        // the 0th farkas coefficient is for the negation of
                        // the deduced constraint the 1st corresponds to the
                        // last antecedent the nth corresponds to the first
                        // antecedent Then, the farkas coefficients and the
                        // antecedents are in the same order.

                        // Enumerate child proofs (negation included) in
                        // d_farkasCoefficients order
                        let plit = self.getNegation().get().getProofLiteral();
                        let mut farkasChildren: Vec<Pf> = Vec::new();
                        farkasChildren.push(pnm.mkAssume(&plit));
                        farkasChildren.extend(children.iter().rev().cloned());

                        let nm = db.base.nodeManager();

                        // Enumerate d_farkasCoefficients as nodes.
                        let mut farkasCoeffs: Vec<Node> = Vec::new();
                        for r in self.getFarkasCoefficients().unwrap().iter() {
                            farkasCoeffs.push(nm.mkConstRealOrInt(r));
                        }
                        let farkasCoeffsUse =
                            getMacroSumUbCoeff(&nm, &farkasChildren, &farkasCoeffs);

                        // Apply the scaled-sum rule.
                        let sumPf = nonNull(pnm.mkNode(
                            ProofRule::MACRO_ARITH_SCALE_SUM_UB,
                            &farkasChildren,
                            &farkasCoeffsUse,
                            &Node::null(),
                        ));

                        // Provable rewrite the result
                        let falsen = nm.mkConst(&false);
                        let botPf = nonNull(ensurePredTransform(pnm, &sumPf, &falsen));

                        // Scope out the negated constraint, yielding a proof
                        // of the constraint.
                        let mut assump = vec![plit];
                        let maybeDoubleNotPf =
                            nonNull(pnm.mkScope(&botPf, &mut assump, false, false, &Node::null()));

                        // No need to ensure that the expected node aggrees
                        // with `assump` because we are not providing an
                        // expected node.
                        //
                        // Prove that this is the literal (may need to clean a
                        // double-not)
                        let plit2 = self.getProofLiteral();
                        pf = ensurePredTransform(pnm, &maybeDoubleNotPf, &plit2);
                    }
                    IntTightenAP => {
                        if self.isUpperBound() {
                            pf = pnm.mkNode(
                                ProofRule::INT_TIGHT_UB,
                                &children,
                                &[],
                                &self.getProofLiteral(),
                            );
                        } else if self.isLowerBound() {
                            pf = pnm.mkNode(
                                ProofRule::INT_TIGHT_LB,
                                &children,
                                &[],
                                &self.getProofLiteral(),
                            );
                        } else {
                            Unreachable!();
                        }
                    }
                    IntHoleAP => {
                        // Use proofLit to ensure deterministic node ID
                        // assignments
                        let proofLit = self.getProofLiteral();
                        pf = pnm.mkTrustedNode(
                            TrustId::THEORY_INFERENCE_ARITH,
                            &children,
                            std::slice::from_ref(&proofLit),
                            &proofLit,
                        );
                    }
                    TrichotomyAP => {
                        pf = pnm.mkNode(
                            ProofRule::ARITH_TRICHOTOMY,
                            &children,
                            &[],
                            &self.getProofLiteral(),
                        );
                    }
                    InternalAssumeAP | NoAP => {
                        Unreachable!("{:?}", self.getProofType());
                    }
                }
            }
        }
        pf
    }

    /// Returns an explanation of a set of constraints, the conjunction of
    /// their explanations, whose antecedents are all assertedBefore(order).
    fn externalExplain_vec(nm: &NodeManager, v: &ConstraintCPVec, order: AssertionOrder) -> Node {
        let mut nb = NodeBuilder::new(nm, Some(Kind::AND));
        for v_i in v {
            v_i.get().externalExplain(&mut nb, order);
        }
        mkAndFromBuilder(nm, &mut nb)
    }

    fn getProofType(&self) -> ArithProofType {
        self.getConstraintRule().d_proofType
    }
    fn getEndAntecedent(&self) -> AntecedentId {
        self.getConstraintRule().d_antecedentEnd
    }
    fn getFarkasCoefficients(&self) -> Option<Rc<RationalVector>> {
        if self.d_produceProofs {
            self.getConstraintRule().d_farkasCoefficients
        } else {
            None
        }
    }

    /// Returns true if all of the constraints have proofs.
    fn allHaveProof(b: &ConstraintCPVec) -> bool {
        for cp in b {
            if !cp.get().hasProof() {
                return false;
            }
        }
        true
    }

    /// Debugging check for the well-formedness of a Farkas proof.
    fn wellFormedFarkasProof(&self, nm: &NodeManager) -> bool {
        Assert!(self.hasProof());

        let cr = self.getConstraintRule();
        if cr.d_constraint != self.this() {
            return false;
        }
        if cr.d_proofType != FarkasAP {
            return false;
        }

        let db = self.database();
        let mut p = cr.d_antecedentEnd;

        // must have at least one antecedent
        let mut antecedent = db.d_antecedents.index(p).clone();
        if antecedent == NullConstraint {
            return false;
        }

        if !self.d_produceProofs {
            return cr.d_farkasCoefficients.is_none();
        }
        Assert!(self.d_produceProofs);

        let Some(coeffs) = cr.d_farkasCoefficients.as_ref() else {
            return false;
        };
        if coeffs.len() < 2 {
            return false;
        }

        let vars = db.d_avariables.get();

        let mut rhs = DeltaRational::from(Rational::from(0));
        let mut lhs = Polynomial::mkZero(nm).getNode().clone();

        let mut coeffIterator = coeffs.len() - 1;
        let coeffBegin = 0;

        while antecedent != NullConstraint {
            Assert!(lhs.isNull() || Polynomial::isMember(&lhs));

            let coeff = &coeffs[coeffIterator];
            let coeffSgn = coeff.sgn();

            let ant = antecedent.get();
            rhs += &(ant.getValue() * coeff);

            let antVar = ant.getVariable();
            if !lhs.isNull() && vars.hasNode(antVar) {
                let antAsNode = vars.asNode(antVar);
                if Polynomial::isMember(&antAsNode) {
                    let lhsPoly = Polynomial::parsePolynomial(&TNode::from(&lhs));
                    let antPoly = Polynomial::parsePolynomial(&TNode::from(&antAsNode));
                    let sum = &lhsPoly + &(&antPoly * coeff);
                    lhs = sum.getNode().clone();
                } else {
                    lhs = Node::null();
                }
            } else {
                lhs = Node::null();
            }

            match ant.getType() {
                LowerBound => {
                    // fc[l] < 0, therefore return false if coeffSgn >= 0
                    if coeffSgn >= 0 {
                        return false;
                    }
                }
                UpperBound => {
                    // fc[u] > 0, therefore return false if coeffSgn <= 0
                    if coeffSgn <= 0 {
                        return false;
                    }
                }
                Equality => {
                    if coeffSgn == 0 {
                        return false;
                    }
                }
                Disequality => return false,
            }

            if coeffIterator == coeffBegin {
                return false;
            }
            coeffIterator -= 1;
            p -= 1;
            antecedent = db.d_antecedents.index(p).clone();
        }
        if coeffIterator != coeffBegin {
            return false;
        }

        let firstCoeff = &coeffs[coeffBegin];
        let firstCoeffSgn = firstCoeff.sgn();
        let negation = self.getNegation().get();
        rhs += &(negation.getValue() * firstCoeff);
        if !lhs.isNull() && vars.hasNode(self.getVariable()) {
            let firstAsNode = vars.asNode(self.getVariable());
            if Polynomial::isMember(&firstAsNode) {
                let lhsPoly = Polynomial::parsePolynomial(&TNode::from(&lhs));
                let firstPoly = Polynomial::parsePolynomial(&TNode::from(&firstAsNode));
                let sum = &lhsPoly + &(&firstPoly * firstCoeff);
                lhs = sum.getNode().clone();
            } else {
                lhs = Node::null();
            }
        } else {
            lhs = Node::null();
        }

        match negation.getType() {
            LowerBound => {
                // fc[l] < 0, therefore return false if coeffSgn >= 0
                if firstCoeffSgn >= 0 {
                    return false;
                }
            }
            UpperBound => {
                // fc[u] > 0, therefore return false if coeffSgn <= 0
                if firstCoeffSgn <= 0 {
                    return false;
                }
            }
            Equality => {
                if firstCoeffSgn == 0 {
                    return false;
                }
            }
            Disequality => return false,
        }
        // 0 = lhs <= rhs < 0
        (lhs.isNull()
            || (Constant::isMember(&lhs) && Constant::mkConstant(&TNode::from(&lhs)).isZero()))
            && rhs.sgn() < 0
    }
}

pub struct Watches {
    /// Contains the exact list of constraints that have a proof.
    /// Upon pop, this unsets d_crid to NoAP.
    ///
    /// The index in this list is the proper ordering of the proofs.
    pub d_constraintProofs: CDList<ConstraintRule, ConstraintRuleCleanup>,

    /// Contains the exact list of constraints that can be used for
    /// propagation.
    pub d_canBePropagatedWatches: CDList<ConstraintP, CanBePropagatedCleanup>,

    /// Contains the exact list of constraints that have been asserted to the
    /// theory.
    pub d_assertionOrderWatches: CDList<ConstraintP, AssertionOrderCleanup>,

    /// Contains the exact list of atoms that have been preregistered.
    /// This is a pointer as it must be destroyed before the elements of
    /// d_varDatabases.
    pub d_splitWatches: CDList<ConstraintP, SplitCleanup>,
}

impl Watches {
    fn new(
        satContext: &crate::context::context::Context,
        userContext: &crate::context::context::Context,
    ) -> Watches {
        Watches {
            d_constraintProofs: CDList::new(satContext, None, None),
            d_canBePropagatedWatches: CDList::new(satContext, None, None),
            d_assertionOrderWatches: CDList::new(satContext, None, None),
            d_splitWatches: CDList::new(userContext, None, None),
        }
    }
}

struct Statistics {
    d_unatePropagateCalls: IntStat,
    d_unatePropagateImplications: IntStat,
}

pub struct ConstraintDatabase {
    pub(crate) base: EnvObj,
    d_this: Weak<ConstraintDatabase>,

    /// The map from ArithVars to their unique databases.
    /// When the vector changes size, we cannot allow the maps to move so this
    /// is a vector of pointers.
    pub(crate) d_varDatabases: RefCell<Vec<PerVariableDatabase>>,

    /// Maps literals to constraints
    pub(crate) d_nodetoConstraintMap: RefCell<NodetoConstraintMap>,

    /// Alternative literals of constraints, see Constraint::setLiteral.
    pub(crate) d_altLiterals: RefCell<HashMap<ConstraintP, Vec<Node>>>,

    /// A queue of propagated constraints.
    /// ConstraintCP are pointers.
    /// The elements of the queue do not require destruction.
    pub(crate) d_toPropagate: CDQueue<ConstraintCP>,

    /// Proofs are lists of valid constraints terminated by the first null
    /// sentinel value in the proof list.
    /// We abbreviate d_antecedents as ans in the comment.
    ///
    /// The proof at p in ans[p] of length n is
    ///  (NullConstraint, ans[p-(n-1)], ... , ans[p-1], ans[p])
    ///
    /// The proof at p corresponds to the conjunction:
    ///  (and x_i)
    ///
    /// So the proof of a Constraint c corresponds to the horn clause:
    ///  (implies (and x_i) c)
    /// where (and x_i) is the proof at c.d_crid d_antecedentEnd.
    ///
    /// Constraints are pointers so this list is designed not to require any
    /// destruction.
    pub(crate) d_antecedents: CDConstraintList,

    /// eikon: `Watches* d_watches`, destroyed first.
    pub(crate) d_watches: Option<Watches>,

    pub(crate) d_avariables: Weak<ArithVariables>,

    /// eikon: there is one only with a proof node manager (see
    /// congruence_manager.rs), which is what proofs need.
    pub(crate) d_pfGen: Option<Weak<EagerProofGenerator>>,
    pub(crate) d_pnm: Option<Weak<ProofNodeManager>>,

    /// Callback that is used to raise a conflict.
    d_raiseConflict: RaiseConflict,

    d_reclaimable: RefCell<DenseSet>,

    d_statistics: Statistics,
}

impl ConstraintDatabase {
    pub fn new(
        env: &Rc<Env>,
        avars: &Rc<ArithVariables>,
        raiseConflict: RaiseConflict,
        pfGen: Option<&Rc<EagerProofGenerator>>,
    ) -> Rc<ConstraintDatabase> {
        let base = EnvObj::new(env);
        let context = base.context();
        let userContext = base.userContext();
        let sr = base.statisticsRegistry();
        Rc::new_cyclic(|this: &Weak<ConstraintDatabase>| ConstraintDatabase {
            d_this: this.clone(),
            d_varDatabases: RefCell::new(Vec::new()),
            d_nodetoConstraintMap: RefCell::new(NodetoConstraintMap::default()),
            d_altLiterals: RefCell::new(HashMap::default()),
            d_toPropagate: CDQueue::new(&context, None, None),
            d_antecedents: CDConstraintList::new(&context, Some(false), None),
            d_watches: Some(Watches::new(&context, &userContext)),
            d_avariables: Rc::downgrade(avars),
            d_pfGen: pfGen.map(Rc::downgrade),
            d_pnm: if env.isTheoryProofProducing() {
                env.getProofNodeManager().map(|p| Rc::downgrade(&p))
            } else {
                None
            },
            d_raiseConflict: raiseConflict,
            d_reclaimable: RefCell::new(DenseSet::default()),
            d_statistics: Statistics {
                d_unatePropagateCalls: sr
                    .registerInt("theory::arith::cd::unatePropagateCalls", None),
                d_unatePropagateImplications: sr
                    .registerInt("theory::arith::cd::unatePropagateImplications", None),
            },
            base,
        })
    }

    /// eikon: `d_pfGen`, followed.
    fn pfGen(&self) -> Rc<EagerProofGenerator> {
        self.d_pfGen.as_ref().expect("no proof generator").get()
    }

    fn getVariableSCM(&self, v: ArithVar) -> RefMut<'_, SortedConstraintMap> {
        Assert!(self.variableDatabaseIsSetup(v));
        RefMut::map(self.d_varDatabases.borrow_mut(), |d| {
            &mut d[v as usize].d_constraints
        })
    }

    /// eikon: the entry of v's map after `key`, or its first, copied: a
    /// step of a `std::map` iterator.
    fn scmNext(
        &self,
        v: ArithVar,
        key: Option<&DeltaRational>,
    ) -> Option<(DeltaRational, ValueCollection)> {
        let scm = self.getVariableSCM(v);
        let next = match key {
            None => scm.iter().next(),
            Some(key) => scm.range((Excluded(key), Unbounded)).next(),
        };
        next.map(|(k, vc)| (k.clone(), vc.clone()))
    }

    /// eikon: the entry of v's map before `key`, or its last, copied.
    fn scmPrev(
        &self,
        v: ArithVar,
        key: Option<&DeltaRational>,
    ) -> Option<(DeltaRational, ValueCollection)> {
        let scm = self.getVariableSCM(v);
        let prev = match key {
            None => scm.iter().next_back(),
            Some(key) => scm.range((Unbounded, Excluded(key))).next_back(),
        };
        prev.map(|(k, vc)| (k.clone(), vc.clone()))
    }

    fn pushSplitWatch(&self, c: &ConstraintP) {
        let cc = c.get();
        Assert!(!cc.d_split.get());
        cc.d_split.set(true);
        self.d_watches.as_ref().unwrap().d_splitWatches.push_back(c);
    }

    fn pushCanBePropagatedWatch(&self, c: &ConstraintP) {
        let cc = c.get();
        Assert!(!cc.d_canBePropagated.get());
        cc.d_canBePropagated.set(true);
        self.d_watches
            .as_ref()
            .unwrap()
            .d_canBePropagatedWatches
            .push_back(c);
    }

    fn pushAssertionOrderWatch(&self, c: &ConstraintP, witness: &TNode) {
        let cc = c.get();
        Assert!(!cc.assertedToTheTheory());
        let watches = self.d_watches.as_ref().unwrap();
        cc.d_assertionOrder
            .set(watches.d_assertionOrderWatches.size());
        *cc.d_witness.borrow_mut() = witness.clone();
        watches.d_assertionOrderWatches.push_back(c);
    }

    fn pushConstraintRule(&self, crp: &ConstraintRule) {
        let c = crp.d_constraint.get();
        Assert!(c.d_crid.get() == ConstraintRuleIdSentinel);
        Assert!(!c.hasProof());
        let watches = self.d_watches.as_ref().unwrap();
        c.d_crid.set(watches.d_constraintProofs.size());
        watches.d_constraintProofs.push_back(crp);
    }

    /// Adds a literal to the database.
    pub fn addLiteral(&self, literal: &TNode, nliteral: &TNode) -> ConstraintP {
        Assert!(!self.hasLiteral(literal));
        let isNot = literal.getKind() == Kind::NOT;
        let atomNode = Node::from(if isNot { &literal[0] } else { literal });
        let negationNode = atomNode.notNode();
        // The normal form of the atom, which determines the constraint this
        // literal maps to. Note this may be distinct from atomNode.
        let nAtomNode = Node::from(if nliteral.getKind() == Kind::NOT {
            &nliteral[0]
        } else {
            nliteral
        });
        Assert!((nliteral.getKind() == Kind::NOT) == isNot);

        Assert!(!self.hasLiteral(&atomNode));
        Assert!(!self.hasLiteral(&negationNode));
        let posCmp = Comparison::parseNormalForm(&TNode::from(&nAtomNode));

        let posType = Constraint::constraintTypeOfComparison(&posCmp);

        let nvp = posCmp.normalizedVariablePart();
        let v = self
            .d_avariables
            .get()
            .asArithVar(&TNode::from(nvp.getNode()));

        let posDR = posCmp.normalizedDeltaRational();

        let posC = Constraint::new(v, posType, &posDR, self.base.env().isTheoryProofProducing());

        let posKey = posC.getValue().clone();
        let hit = {
            let mut scm = self.getVariableSCM(posC.getVariable());
            let posVc = scm.entry(posKey.clone()).or_default();
            // If the attempt succeeds, i points to a new empty
            // ValueCollection If the attempt fails, i points to a
            // pre-existing ValueCollection
            if posVc.hasConstraintOfType(posC.getType()) {
                Some(posVc.getConstraintOfType(posC.getType()))
            } else {
                None
            }
        };

        if let Some(hit) = hit {
            // This is the situation where the ConstraintP exists, but
            // the literal has not been  associated with it.
            drop(posC);

            let hitc = hit.get();
            hitc.setLiteral(&atomNode, &nAtomNode);
            hitc.getNegation()
                .get()
                .setLiteral(&negationNode, &nAtomNode.notNode());
            if isNot { hitc.getNegation() } else { hit }
        } else {
            let negCmp = Comparison::parseNormalForm(&TNode::from(&nAtomNode.notNode()));

            let negType = Constraint::constraintTypeOfComparison(&negCmp);
            let negDR = negCmp.normalizedDeltaRational();

            let negC =
                Constraint::new(v, negType, &negDR, self.base.env().isTheoryProofProducing());

            let posP = ConstraintP::new(&posC);
            let negP = ConstraintP::new(&negC);
            {
                let mut scm = self.getVariableSCM(posC.getVariable());
                if !posC.isEquality() {
                    Assert!(posC.isLowerBound() || posC.isUpperBound());

                    // This should always succeed as the DeltaRational for the
                    // negation is unique!
                    Assert!(!scm.contains_key(negC.getValue()));
                    scm.insert(negC.getValue().clone(), ValueCollection::new());
                }

                scm.get_mut(&posKey).unwrap().add(&posP);
                scm.get_mut(negC.getValue()).unwrap().add(&negP);
            }

            posC.initialize(&self.d_this, &negP);
            negC.initialize(&self.d_this, &posP);

            posC.setLiteral(&atomNode, &nAtomNode);
            negC.setLiteral(&negationNode, &nAtomNode.notNode());

            if isNot { negP } else { posP }
        }
    }

    /// If hasLiteral() is true, returns the constraint.
    /// Otherwise, returns NullConstraint.
    pub fn lookup(&self, literal: &TNode) -> ConstraintP {
        match self.d_nodetoConstraintMap.borrow().get(literal) {
            None => NullConstraint,
            Some(c) => c.clone(),
        }
    }

    /// Returns true if the literal has been added to the database.
    /// This is a hash table lookup.
    /// It does not look in the database for an equivalent corresponding
    /// constraint.
    pub fn hasLiteral(&self, literal: &TNode) -> bool {
        self.lookup(literal) != NullConstraint
    }

    pub fn hasMorePropagations(&self) -> bool {
        !self.d_toPropagate.empty()
    }

    pub fn nextPropagation(&self) -> ConstraintCP {
        Assert!(self.hasMorePropagations());

        let p = self.d_toPropagate.front().clone();
        self.d_toPropagate.pop();
        p
    }

    pub fn addVariable(&self, v: ArithVar) {
        if self.d_reclaimable.borrow().isMember(v) {
            let mut constraintList: Vec<ConstraintP> = Vec::new();

            for vc in self.getVariableSCM(v).values() {
                vc.push_into(&mut constraintList);
            }
            while let Some(c) = constraintList.pop() {
                let c = c.get();
                Assert!(c.safeToGarbageCollect());
                self.deleteConstraint(&c);
            }
            Assert!(self.getVariableSCM(v).is_empty());

            self.d_reclaimable.borrow_mut().remove(v);
        } else {
            Assert!(v as usize == self.d_varDatabases.borrow().len());
            self.d_varDatabases
                .borrow_mut()
                .push(PerVariableDatabase::new(v));
        }
    }

    pub fn variableDatabaseIsSetup(&self, v: ArithVar) -> bool {
        (v as usize) < self.d_varDatabases.borrow().len()
    }

    pub fn removeVariable(&self, v: ArithVar) {
        Assert!(!self.d_reclaimable.borrow().isMember(v));
        self.d_reclaimable.borrow_mut().add(v);
    }

    /// Returns a constraint with the variable v, the constraint type t, and
    /// a value dominated by r (explained below) if such a constraint exists
    /// in the database. If no such constraint exists, NullConstraint is
    /// returned.
    ///
    /// t must be either UpperBound or LowerBound.
    /// The returned value v is dominated:
    ///  If t is UpperBound, r <= v
    ///  If t is LowerBound, r >= v
    ///
    /// variableDatabaseIsSetup(v) must be true.
    pub fn getBestImpliedBound(
        &self,
        v: ArithVar,
        t: ConstraintType,
        r: &DeltaRational,
    ) -> ConstraintP {
        Assert!(self.variableDatabaseIsSetup(v));
        Assert!(t == UpperBound || t == LowerBound);

        let scm = self.getVariableSCM(v);
        if t == UpperBound {
            for (key, vc) in scm.range(r..) {
                Assert!(r <= key);
                if vc.hasUpperBound() {
                    return vc.getUpperBound();
                }
            }
            NullConstraint
        } else {
            Assert!(t == LowerBound);
            for (key, vc) in scm.range(..=r).rev() {
                Assert!(r >= key);
                if vc.hasLowerBound() {
                    return vc.getLowerBound();
                }
            }
            NullConstraint
        }
    }

    /// Returns a constraint with the variable v, the constraint type t and
    /// the value r. If there is such a constraint in the database already,
    /// it is returned. If there is no such constraint, this constraint is
    /// created and returned.
    pub fn getConstraint(&self, v: ArithVar, t: ConstraintType, r: &DeltaRational) -> ConstraintP {
        // This must always return a constraint.

        {
            let mut scm = self.getVariableSCM(v);
            let vc = scm.entry(r.clone()).or_default();
            if vc.hasConstraintOfType(t) {
                return vc.getConstraintOfType(t);
            }
        }
        let produceProofs = self.base.env().isTheoryProofProducing();
        let c = Constraint::new(v, t, r, produceProofs);
        let negC = Constraint::makeNegation(v, t, r, produceProofs);
        let cP = ConstraintP::new(&c);
        let negP = ConstraintP::new(&negC);

        if !(t == Equality || t == Disequality) {
            let mut scm = self.getVariableSCM(v);
            let negVc = scm.entry(negC.getValue().clone()).or_default();
            Assert!(!negVc.hasConstraintOfType(negC.getType()));
            let _ = negVc;
        }

        c.initialize(&self.d_this, &negP);
        negC.initialize(&self.d_this, &cP);

        {
            let mut scm = self.getVariableSCM(v);
            scm.get_mut(r).unwrap().add(&cP);
            scm.get_mut(negC.getValue()).unwrap().add(&negP);
        }

        cP
    }

    /// Returns a constraint of the given type for the value and variable
    /// for the given ValueCollection, vc.
    /// This is made if there is no such constraint.
    pub fn ensureConstraint(&self, vc: &ValueCollection, t: ConstraintType) -> ConstraintP {
        if vc.hasConstraintOfType(t) {
            vc.getConstraintOfType(t)
        } else {
            self.getConstraint(vc.getVariable(), t, &vc.getValue())
        }
    }

    /// eikon: `Constraint::~Constraint()`, what `delete c` does before the
    /// constraint goes: it is removed from its ValueCollection, which drops
    /// it once its caller lets go of it, and its literals from the maps.
    fn deleteConstraint(&self, c: &Rc<Constraint>) {
        // Call this instead of safeToGarbageCollect()
        Assert!(!c.contextDependentDataIsSet());

        if c.initialized() {
            {
                let mut scm = self.getVariableSCM(c.getVariable());
                let vc = scm.get_mut(c.getValue()).unwrap();

                vc.remove(c.getType());

                if vc.empty() {
                    scm.remove(c.getValue());
                }
            }

            if c.hasLiteral() {
                self.d_nodetoConstraintMap
                    .borrow_mut()
                    .remove(&c.getLiteral());
            }
            let alts = self.d_altLiterals.borrow_mut().remove(&c.this());
            if let Some(alts) = alts {
                for l in &alts {
                    self.d_nodetoConstraintMap.borrow_mut().remove(l);
                }
            }
        }
    }

    /// Outputs a minimal set of unate implications onto the vector for the
    /// variable. This outputs lemmas of the general forms
    ///     (= p c) implies (<= p d) s.t. c <= d
    ///     (= p c) implies (>= p d) s.t. c >= d
    ///     (= p c) implies (not (= p d)) s.t. c != d
    pub fn outputUnateEqualityLemmas(&self, lemmas: &mut Vec<TrustNode>) {
        let N = self.d_varDatabases.borrow().len();
        for v in 0..N {
            self.outputUnateEqualityLemmas_v(lemmas, v as ArithVar);
        }
    }

    /// The overload for one variable.
    pub fn outputUnateEqualityLemmas_v(&self, out: &mut Vec<TrustNode>, v: ArithVar) {
        let mut equalities: Vec<ConstraintP> = Vec::new();

        let mut scm_iter: Option<DeltaRational> = None;
        while let Some((key, vc)) = self.scmNext(v, scm_iter.as_ref()) {
            scm_iter = Some(key);
            if vc.hasEquality() {
                let eq = vc.getEquality();
                if eq.get().hasLiteral() {
                    equalities.push(eq);
                }
            }
        }

        for (i, at_i) in equalities.iter().enumerate() {
            for at_j in &equalities[i + 1..] {
                self.mutuallyExclusive(out, at_i, at_j);
            }
        }

        for eq in &equalities {
            let eqc = eq.get();
            let vc = eqc.getValueCollection();
            Assert!(vc.hasEquality() && vc.getEquality().get().hasLiteral());

            let hasLB = vc.hasLowerBound() && vc.getLowerBound().get().hasLiteral();
            let hasUB = vc.hasUpperBound() && vc.getUpperBound().get().hasLiteral();

            let lb = if hasLB {
                vc.getLowerBound()
            } else {
                eqc.getStrictlyWeakerLowerBound(true, false)
            };
            let ub = if hasUB {
                vc.getUpperBound()
            } else {
                eqc.getStrictlyWeakerUpperBound(true, false)
            };

            if hasUB && hasLB && !eqc.isSplit() {
                out.push(eqc.split());
            }
            if lb != NullConstraint {
                self.implies(out, eq, &lb);
            }
            if ub != NullConstraint {
                self.implies(out, eq, &ub);
            }
        }
    }

    /// Outputs a minimal set of unate implications onto the vector for the
    /// variable.
    ///
    /// If ineqs is true, this outputs lemmas of the general form
    ///     (<= p c) implies (<= p d) s.t. c < d
    ///     (>= p c) implies (>= p d) s.t. c > d
    pub fn outputUnateInequalityLemmas(&self, lemmas: &mut Vec<TrustNode>) {
        let N = self.d_varDatabases.borrow().len();
        for v in 0..N {
            self.outputUnateInequalityLemmas_v(lemmas, v as ArithVar);
        }
    }

    /// The overload for one variable.
    pub fn outputUnateInequalityLemmas_v(&self, out: &mut Vec<TrustNode>, v: ArithVar) {
        let mut prev = NullConstraint;
        // get transitive unates
        // Only lower bounds or upperbounds should be done.
        let mut scm_iter: Option<DeltaRational> = None;
        while let Some((key, vc)) = self.scmNext(v, scm_iter.as_ref()) {
            scm_iter = Some(key);
            if vc.hasUpperBound() {
                let ub = vc.getUpperBound();
                if ub.get().hasLiteral() {
                    if prev != NullConstraint {
                        self.implies(out, &prev, &ub);
                    }
                    prev = ub;
                }
            }
        }
    }

    pub fn unatePropLowerBound(&self, curr: &ConstraintP, prev: &ConstraintP) {
        Assert!(curr != prev);
        Assert!(*curr != NullConstraint);
        let hasPrev = *prev != NullConstraint;
        let currc = curr.get();
        Assert!(!hasPrev || currc.getValue() > prev.get().getValue());

        self.d_statistics.d_unatePropagateCalls.inc();

        // Ignore the first ValueCollection
        //  NOPE: (>= p c) then (= p c) NOPE
        //  NOPE: (>= p c) then (not (= p c)) NOPE

        let mut scm_i = currc.getValue().clone();
        while let Some((key, vc)) = self.scmPrev(currc.getVariable(), Some(&scm_i)) {
            scm_i = key; // move the iterator back

            // If it has the previous element, do nothing and stop!
            if hasPrev
                && vc.hasConstraintOfType(prev.get().getType())
                && vc.getConstraintOfType(prev.get().getType()) == *prev
            {
                break;
            }

            // Don't worry about implying the negation of upperbound.
            // These should all be handled by propagating the LowerBounds!
            if vc.hasLowerBound() {
                let lb = vc.getLowerBound();
                if self.handleUnateProp(curr, &lb) {
                    return;
                }
            }
            if vc.hasDisequality() {
                let dis = vc.getDisequality();
                if self.handleUnateProp(curr, &dis) {
                    return;
                }
            }
        }
    }

    pub fn unatePropUpperBound(&self, curr: &ConstraintP, prev: &ConstraintP) {
        Assert!(curr != prev);
        Assert!(*curr != NullConstraint);
        let hasPrev = *prev != NullConstraint;
        let currc = curr.get();
        Assert!(!hasPrev || currc.getValue() < prev.get().getValue());

        self.d_statistics.d_unatePropagateCalls.inc();

        let mut scm_i = currc.getValue().clone();
        while let Some((key, vc)) = self.scmNext(currc.getVariable(), Some(&scm_i)) {
            scm_i = key;

            // If it has the previous element, do nothing and stop!
            if hasPrev
                && vc.hasConstraintOfType(prev.get().getType())
                && vc.getConstraintOfType(prev.get().getType()) == *prev
            {
                break;
            }
            // Don't worry about implying the negation of upperbound.
            // These should all be handled by propagating the UpperBounds!
            if vc.hasUpperBound() {
                let ub = vc.getUpperBound();
                if self.handleUnateProp(curr, &ub) {
                    return;
                }
            }
            if vc.hasDisequality() {
                let dis = vc.getDisequality();
                if self.handleUnateProp(curr, &dis) {
                    return;
                }
            }
        }
    }

    pub fn unatePropEquality(
        &self,
        curr: &ConstraintP,
        prevLB: &ConstraintP,
        prevUB: &ConstraintP,
    ) {
        Assert!(curr != prevLB);
        Assert!(curr != prevUB);
        Assert!(*curr != NullConstraint);
        let hasPrevLB = *prevLB != NullConstraint;
        let hasPrevUB = *prevUB != NullConstraint;
        let currc = curr.get();
        Assert!(!hasPrevLB || currc.getValue() >= prevLB.get().getValue());
        Assert!(!hasPrevUB || currc.getValue() <= prevUB.get().getValue());

        self.d_statistics.d_unatePropagateCalls.inc();

        let v = currc.getVariable();
        // eikon: positions are keys, `None` being the end.
        let scm_curr = Some(currc.getValue().clone());
        let scm_last = if hasPrevUB {
            Some(prevUB.get().getValue().clone())
        } else {
            None
        };
        let mut scm_i: Option<DeltaRational> = if hasPrevLB {
            let lbKey = prevLB.get().getValue().clone();
            if Some(&lbKey) != scm_curr.as_ref() {
                // If this does not move this past scm_curr, move it one
                // forward
                self.scmNext(v, Some(&lbKey)).map(|(k, _)| k)
            } else {
                Some(lbKey)
            }
        } else {
            self.scmNext(v, None).map(|(k, _)| k)
        };

        while scm_i != scm_curr {
            let key = scm_i.clone().unwrap();
            // between the previous LB and the curr
            let vc = self.getVariableSCM(v)[&key].clone();

            // Don't worry about implying the negation of upperbound.
            // These should all be handled by propagating the LowerBounds!
            if vc.hasLowerBound() {
                let lb = vc.getLowerBound();
                if self.handleUnateProp(curr, &lb) {
                    return;
                }
            }
            if vc.hasDisequality() {
                let dis = vc.getDisequality();
                if self.handleUnateProp(curr, &dis) {
                    return;
                }
            }
            scm_i = self.scmNext(v, Some(&key)).map(|(k, _)| k);
        }
        Assert!(scm_i == scm_curr);
        if !hasPrevUB || scm_i != scm_last {
            scm_i = self.scmNext(v, scm_i.as_ref()).map(|(k, _)| k);
        } // hasPrevUB implies scm_i != scm_last

        while scm_i != scm_last {
            let key = scm_i.clone().unwrap();
            // between the curr and the previous UB imply the upperbounds and
            // disequalities.
            let vc = self.getVariableSCM(v)[&key].clone();

            // Don't worry about implying the negation of upperbound.
            // These should all be handled by propagating the UpperBounds!
            if vc.hasUpperBound() {
                let ub = vc.getUpperBound();
                if self.handleUnateProp(curr, &ub) {
                    return;
                }
            }
            if vc.hasDisequality() {
                let dis = vc.getDisequality();
                if self.handleUnateProp(curr, &dis) {
                    return;
                }
            }
            scm_i = self.scmNext(v, Some(&key)).map(|(k, _)| k);
        }
    }

    /// Returns true if proofs are enabled.
    pub fn isProofEnabled(&self) -> bool {
        self.d_pnm.is_some()
    }

    /// Returns true if a conflict was raised.
    fn handleUnateProp(&self, ant: &ConstraintP, cons: &ConstraintP) -> bool {
        let consc = cons.get();
        if consc.negationHasProof() {
            consc.impliedByUnate(&self.base.nodeManager(), ant, true);
            self.d_raiseConflict
                .raiseConflict(cons, InferenceId::ARITH_CONF_UNATE_PROP);
            true
        } else if !consc.isTrue() {
            self.d_statistics.d_unatePropagateImplications.inc();
            consc.impliedByUnate(&self.base.nodeManager(), ant, false);
            consc.tryToPropagate();
            false
        } else {
            false
        }
    }

    /// Adds a lemma the disjunction of a and b (b negated if negateSecond)
    /// with its proof to out.
    fn proveOr(
        &self,
        out: &mut Vec<TrustNode>,
        a: &ConstraintP,
        b: &ConstraintP,
        negateSecond: bool,
    ) {
        let la = a.get().getLiteral();
        let lb = b.get().getLiteral();
        let orN = if la < lb {
            la.orNode(&lb)
        } else {
            lb.orNode(&la)
        };
        if self.isProofEnabled() {
            Assert!(b.get().getNegation().get().getType() != Disequality);
            let nm = self.base.nodeManager();
            let pnm = self.d_pnm.as_ref().unwrap().get();
            let alit = a.get().getNegation().get().getProofLiteral();
            let pf_neg_la = pnm.mkAssume(&la.negate());
            let pf_neg_la = nonNull(ensurePredTransform(&pnm, &pf_neg_la, &alit));
            let blit = b.get().getNegation().get().getProofLiteral();
            let pf_neg_lb = pnm.mkAssume(&lb.negate());
            let pf_neg_lb = nonNull(ensurePredTransform(&pnm, &pf_neg_lb, &blit));
            let sndSign = if negateSecond { -1 } else { 1 };
            let args = vec![pf_neg_la, pf_neg_lb];
            let coeffs = vec![
                nm.mkConstReal(&Rational::from(-sndSign)),
                nm.mkConstReal(&Rational::from(sndSign)),
            ];
            let coeffsUse = getMacroSumUbCoeff(&nm, &args, &coeffs);
            let sumubpf = nonNull(pnm.mkNode(
                ProofRule::MACRO_ARITH_SCALE_SUM_UB,
                &args,
                &coeffsUse,
                &Node::null(),
            ));
            let bot_pf = nonNull(ensurePredTransform(&pnm, &sumubpf, &nm.mkConst(&false)));
            let mut as_: Vec<Node> = orN.begin().map(|n| n.negate()).collect();
            // No need to ensure that the expected node aggrees with `as`
            // because we are not providing an expected node.
            let scope = nonNull(pnm.mkScope(&bot_pf, &mut as_, true, false, &Node::null()));
            let pf = nonNull(pnm.mkNode(ProofRule::NOT_AND, &[scope], &[], &Node::null()));
            let pf = ensurePredTransform(&pnm, &pf, &orN);
            out.push(self.pfGen().mkTrustNode(&orN, pf.as_ref(), false));
        } else {
            out.push(TrustNode::mkTrustLemma(&orN, None));
        }
    }

    /// Adds the lemma a implies b to out.
    fn implies(&self, out: &mut Vec<TrustNode>, a: &ConstraintP, b: &ConstraintP) {
        let la = a.get().getLiteral();
        let lb = b.get().getLiteral();

        let neg_la = if la.getKind() == Kind::NOT {
            Node::from(&la[0])
        } else {
            la.notNode()
        };

        Assert!(lb != neg_la);
        let _ = (lb, neg_la);
        let bNegType = b.get().getNegation().get().getType();
        Assert!(bNegType == LowerBound || bNegType == UpperBound);
        self.proveOr(out, &a.get().getNegation(), b, bNegType == LowerBound);
    }

    /// Adds the lemma that a and b are mutually exclusive to out.
    fn mutuallyExclusive(&self, out: &mut Vec<TrustNode>, a: &ConstraintP, b: &ConstraintP) {
        let la = a.get().getLiteral();
        let lb = b.get().getLiteral();

        let _neg_la = la.negate();
        let _neg_lb = lb.negate();
        self.proveOr(out, &a.get().getNegation(), &b.get().getNegation(), true);
    }
}

impl Drop for ConstraintDatabase {
    fn drop(&mut self) {
        drop(self.d_watches.take());

        let mut constraintList: Vec<ConstraintP> = Vec::new();

        loop {
            let Some(back) = self.d_varDatabases.borrow().last().map(|b| b.d_var) else {
                break;
            };
            for vc in self.getVariableSCM(back).values() {
                vc.push_into(&mut constraintList);
            }
            while let Some(c) = constraintList.pop() {
                let c = c.get();
                self.deleteConstraint(&c);
            }
            Assert!(self.getVariableSCM(back).is_empty());
            self.d_varDatabases.borrow_mut().pop();
        }

        Assert!(self.d_nodetoConstraintMap.borrow().is_empty());
    }
}
