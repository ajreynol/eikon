//! Port of src/theory/arith/linear/partial_model.{h,cpp}: the variables of
//! the linear solver, their assignments and their bounds.
//!
//! ArithVariables is shared by the linear solver's modules, so it lives in
//! an `Rc`, its methods take `&self`, and its state is in cells
//! (docs/porting.md, "Mutual references"). An accessor that returns a
//! `const DeltaRational&` into its maps returns a `Ref`; getUpperBound and
//! getLowerBound, whose value is the bound constraint's, return a copy. The
//! clean-ups of the bound histories point back to the ArithVariables; when
//! the histories are destroyed with it, they find it gone and do nothing,
//! as what they would change is destroyed with it (docs/porting.md,
//! "Mutual references"). `var_begin()` is a Rust iterator over the
//! initialized variables, which is also its end (`var_end()` is not
//! ported); it reads the map by position at each step. The overloads of
//! getAssignment, whose second parameter is trailing, are one function; the
//! second setAssignment is `setAssignment_safe`.
//!
//! Left out: printModel and printEntireModel, which only tracing calls,
//! omitted as in the safe build.

use std::cell::{Cell, Ref, RefCell};
use std::rc::{Rc, Weak};

use crate::context::cdlist::{CDList, CleanUp};
use crate::context::context::Context;
use crate::expr::node::{Node, TNode};
use crate::theory::arith::delta_rational::DeltaRational;
use crate::theory::arith::linear::arithvar::{ARITHVAR_SENTINEL, ArithVar};
use crate::theory::arith::linear::arithvar_node_map::NodeToArithVarMap;
use crate::theory::arith::linear::bound_counts::{BoundCounts, BoundUpdateCallback, BoundsInfo};
use crate::theory::arith::linear::callbacks::{DeltaComputeCallback, RationalCallBack};
use crate::theory::arith::linear::constraint_forward::{ConstraintP, NullConstraint};
use crate::theory::arith::linear::normal_form::Polynomial;
use crate::util::dense_map::DenseMap;
use crate::util::rational::Rational;
use crate::{Assert, AssertArgument};

/// (For the moment) the type hierarchy goes as:
/// Integer <: Real
/// The type number of a variable is an integer representing the most
/// specific type of the variable. The possible values of type number are:
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub enum ArithType {
    #[default]
    Unset,
    Real,
    Integer,
}

#[derive(Clone)]
struct VarInfo {
    d_var: ArithVar,
    d_assignment: DeltaRational,
    d_lb: ConstraintP,
    d_ub: ConstraintP,
    d_cmpAssignmentLB: i32,
    d_cmpAssignmentUB: i32,

    d_pushCount: u32,
    d_type: ArithType,
    d_node: Node,
    d_auxiliary: bool,
}

impl Default for VarInfo {
    fn default() -> VarInfo {
        VarInfo {
            d_var: ARITHVAR_SENTINEL,
            d_assignment: DeltaRational::from(Rational::from(0)),
            d_lb: NullConstraint,
            d_ub: NullConstraint,
            d_cmpAssignmentLB: 1,
            d_cmpAssignmentUB: -1,
            d_pushCount: 0,
            d_type: ArithType::Unset,
            d_node: Node::null(),
            d_auxiliary: false,
        }
    }
}

impl VarInfo {
    fn setAssignment(&mut self, a: &DeltaRational, prev: &mut BoundsInfo) -> bool {
        Assert!(self.initialized());
        self.d_assignment = a.clone();
        let cmpUB = if self.d_ub == NullConstraint {
            -1
        } else {
            self.d_assignment.cmp(self.d_ub.get().getValue())
        };

        let cmpLB = if self.d_lb == NullConstraint {
            1
        } else {
            self.d_assignment.cmp(self.d_lb.get().getValue())
        };

        let lbChanged =
            cmpLB != self.d_cmpAssignmentLB && (cmpLB == 0 || self.d_cmpAssignmentLB == 0);
        let ubChanged =
            cmpUB != self.d_cmpAssignmentUB && (cmpUB == 0 || self.d_cmpAssignmentUB == 0);

        if lbChanged || ubChanged {
            *prev = self.boundsInfo();
        }

        self.d_cmpAssignmentUB = cmpUB;
        self.d_cmpAssignmentLB = cmpLB;
        lbChanged || ubChanged
    }

    fn setLowerBound(&mut self, lb: &ConstraintP, prev: &mut BoundsInfo) -> bool {
        Assert!(self.initialized());
        let wasNull = self.d_lb == NullConstraint;
        let isNull = *lb == NullConstraint;

        let cmpLB = if isNull {
            1
        } else {
            self.d_assignment.cmp(lb.get().getValue())
        };

        let lbChanged = (wasNull != isNull)
            || (cmpLB != self.d_cmpAssignmentLB && (cmpLB == 0 || self.d_cmpAssignmentLB == 0));
        if lbChanged {
            *prev = self.boundsInfo();
        }

        self.d_lb = lb.clone();
        self.d_cmpAssignmentLB = cmpLB;
        lbChanged
    }

    fn setUpperBound(&mut self, ub: &ConstraintP, prev: &mut BoundsInfo) -> bool {
        Assert!(self.initialized());
        let wasNull = self.d_ub == NullConstraint;
        let isNull = *ub == NullConstraint;

        let cmpUB = if isNull {
            -1
        } else {
            self.d_assignment.cmp(ub.get().getValue())
        };

        let ubChanged = (wasNull != isNull)
            || (cmpUB != self.d_cmpAssignmentUB && (cmpUB == 0 || self.d_cmpAssignmentUB == 0));
        if ubChanged {
            *prev = self.boundsInfo();
        }

        self.d_ub = ub.clone();
        self.d_cmpAssignmentUB = cmpUB;
        ubChanged
    }

    /// Returns true if this VarInfo has been initialized.
    fn initialized(&self) -> bool {
        self.d_var != ARITHVAR_SENTINEL
    }

    /// Initializes the VarInfo with the ArithVar index it is associated
    /// with, the node that the variable represents, and whether it is an
    /// auxillary variable.
    fn initialize(&mut self, v: ArithVar, n: &Node, aux: bool) {
        Assert!(!self.initialized());
        Assert!(self.d_lb == NullConstraint);
        Assert!(self.d_ub == NullConstraint);
        Assert!(self.d_cmpAssignmentLB > 0);
        Assert!(self.d_cmpAssignmentUB < 0);
        self.d_var = v;
        self.d_node = n.clone();
        self.d_auxiliary = aux;

        if self.d_auxiliary {
            // The type computation is not quite accurate for Rationals that
            // are integral.
            // We'll use the isIntegral check from the polynomial package
            // instead.
            let p = Polynomial::parsePolynomial(&TNode::from(n));
            self.d_type = if p.isIntegral() {
                ArithType::Integer
            } else {
                ArithType::Real
            };
        } else {
            self.d_type = if n.getType(None).isInteger() {
                ArithType::Integer
            } else {
                ArithType::Real
            };
        }

        Assert!(self.initialized());
    }

    /// Uninitializes the VarInfo.
    fn uninitialize(&mut self) {
        self.d_var = ARITHVAR_SENTINEL;
        self.d_node = Node::null();
    }

    fn canBeReclaimed(&self) -> bool {
        self.d_pushCount == 0
    }

    /// Indicator variables for if the assignment is equal to the upper
    /// and lower bounds.
    fn atBoundCounts(&self) -> BoundCounts {
        let lbIndc = if self.d_cmpAssignmentLB == 0 { 1 } else { 0 };
        let ubIndc = if self.d_cmpAssignmentUB == 0 { 1 } else { 0 };
        BoundCounts::new(lbIndc, ubIndc)
    }

    /// Combination of indicator variables for whether it has upper and
    /// lower bounds.
    fn hasBoundCounts(&self) -> BoundCounts {
        let lbIndc = if self.d_lb != NullConstraint { 1 } else { 0 };
        let ubIndc = if self.d_ub != NullConstraint { 1 } else { 0 };
        BoundCounts::new(lbIndc, ubIndc)
    }

    /// Stores both atBoundCounts() and hasBoundCounts().
    fn boundsInfo(&self) -> BoundsInfo {
        BoundsInfo::new(self.atBoundCounts(), self.hasBoundCounts())
    }
}

/// Whether c is a constraint whose value has a non-zero infinitesimal part
fn isNonStandardBound(c: &ConstraintP) -> bool {
    *c != NullConstraint && !c.get().getValue().infinitesimalIsZero()
}

/// Maps from ArithVar -> VarInfo
type VarInfoVec = DenseMap<VarInfo>;

type AVCPair = (ArithVar, ConstraintP);

#[derive(Default)]
pub struct LowerBoundCleanUp {
    d_pm: Weak<ArithVariables>,
}

impl CleanUp<AVCPair> for LowerBoundCleanUp {
    fn call(&self, restore: &mut AVCPair) {
        // eikon: gone when the history is destroyed with it.
        if let Some(pm) = self.d_pm.upgrade() {
            pm.popLowerBound(restore);
        }
    }
}

#[derive(Default)]
pub struct UpperBoundCleanUp {
    d_pm: Weak<ArithVariables>,
}

impl CleanUp<AVCPair> for UpperBoundCleanUp {
    fn call(&self, restore: &mut AVCPair) {
        // eikon: gone when the history is destroyed with it.
        if let Some(pm) = self.d_pm.upgrade() {
            pm.popUpperBound(restore);
        }
    }
}

type LBReverts = CDList<AVCPair, LowerBoundCleanUp>;
type UBReverts = CDList<AVCPair, UpperBoundCleanUp>;

pub struct ArithVariables {
    /// This maps an ArithVar to its Variable information.
    d_vars: RefCell<VarInfoVec>,

    /// Partial Map from Arithvar -> PreviousAssignment
    d_safeAssignment: RefCell<DenseMap<DeltaRational>>,

    /// if d_vars.isKey(x), then x < d_numberOfVariables
    d_numberOfVariables: Cell<ArithVar>,

    /// [0, d_numberOfVariables) \intersect d_vars.keys == d_pool
    // Everything in the pool is fair game.
    // There must NOT be outstanding references to these constraints.
    d_pool: RefCell<Vec<ArithVar>>,

    // Everything in deleted is not yet fair game.
    // There may be outstanding references to the constraints.
    d_released: RefCell<Vec<ArithVar>>,
    /// The number of variables, including released ones that have not been
    /// reclaimed yet, whose assignment has a non-zero infinitesimal part.
    d_numNonStandardAssignments: Cell<usize>,
    /// The number of lower and upper bounds of variables, including released
    /// ones, whose value has a non-zero infinitesimal part.
    d_numNonStandardBounds: Cell<usize>,

    d_nodeToArithVarMap: RefCell<NodeToArithVarMap>,

    /// The queue of constraints where the assignment is at the bound.
    d_boundsQueue: RefCell<DenseMap<BoundsInfo>>,

    /// If this is true, record the incoming changes to the bound information.
    /// If this is false, the responsibility of recording the changes is
    /// LinearEqualities's.
    d_enqueueingBoundCounts: Cell<bool>,

    d_lbRevertHistory: LBReverts,

    d_ubRevertHistory: UBReverts,

    d_deltaIsSafe: Cell<bool>,
    d_delta: RefCell<Rational>,

    d_deltaComputingFunc: DeltaComputeCallback,
}

/// `ArithVariables::var_iterator`: the initialized variables, in the order
/// of the map's keys.
pub struct var_iterator<'a> {
    d_vars: &'a RefCell<VarInfoVec>,
    d_wrapped: usize,
}

impl Iterator for var_iterator<'_> {
    type Item = ArithVar;

    fn next(&mut self) -> Option<ArithVar> {
        let d_vars = self.d_vars.borrow();
        let keys = d_vars.getKeys();
        while self.d_wrapped < keys.len() {
            let v = keys[self.d_wrapped];
            self.d_wrapped += 1;
            if d_vars[v].initialized() {
                return Some(v);
            }
        }
        None
    }
}

impl ArithVariables {
    pub fn new(c: &Context, deltaComputingFunc: DeltaComputeCallback) -> Rc<ArithVariables> {
        Rc::new_cyclic(|this: &Weak<ArithVariables>| ArithVariables {
            d_vars: RefCell::new(VarInfoVec::default()),
            d_safeAssignment: RefCell::new(DenseMap::default()),
            d_numberOfVariables: Cell::new(0),
            d_pool: RefCell::new(Vec::new()),
            d_released: RefCell::new(Vec::new()),
            d_numNonStandardAssignments: Cell::new(0),
            d_numNonStandardBounds: Cell::new(0),
            d_nodeToArithVarMap: RefCell::new(NodeToArithVarMap::default()),
            d_boundsQueue: RefCell::new(DenseMap::default()),
            d_enqueueingBoundCounts: Cell::new(true),
            d_lbRevertHistory: LBReverts::new(
                c,
                Some(true),
                Some(LowerBoundCleanUp { d_pm: this.clone() }),
            ),
            d_ubRevertHistory: UBReverts::new(
                c,
                Some(true),
                Some(UpperBoundCleanUp { d_pm: this.clone() }),
            ),
            d_deltaIsSafe: Cell::new(false),
            d_delta: RefCell::new(Rational::new_frac(-1, 1)),
            d_deltaComputingFunc: deltaComputingFunc,
        })
    }

    /// Returns the number of variables.
    pub fn getNumberOfVariables(&self) -> ArithVar {
        self.d_numberOfVariables.get()
    }

    /// Returns true if the node has an associated variables.
    pub fn hasArithVar(&self, x: &TNode) -> bool {
        self.d_nodeToArithVarMap.borrow().contains_key(x)
    }

    /// Returns true if the variable has a defining node.
    pub fn hasNode(&self, a: ArithVar) -> bool {
        self.d_vars.borrow().isKey(a)
    }

    /// Returns the ArithVar associated with a node.
    pub fn asArithVar(&self, x: &TNode) -> ArithVar {
        Assert!(self.hasArithVar(x));
        // eikon: cvc5 also asserts v <= ARITHVAR_SENTINEL, which always
        // holds.
        self.d_nodeToArithVarMap.borrow()[x]
    }

    /// Returns the node associated with an ArithVar.
    pub fn asNode(&self, a: ArithVar) -> Node {
        Assert!(self.hasNode(a));
        self.d_vars.borrow()[a].d_node.clone()
    }

    pub fn var_begin(&self) -> var_iterator<'_> {
        var_iterator {
            d_vars: &self.d_vars,
            d_wrapped: 0,
        }
    }

    /// Is this variable guaranteed to have an integer assignment?
    /// (Should agree with the type system.)
    pub fn isInteger(&self, x: ArithVar) -> bool {
        self.d_vars.borrow()[x].d_type >= ArithType::Integer
    }

    /// Is the assignment to x integral?
    pub fn integralAssignment(&self, x: ArithVar) -> bool {
        self.getAssignment(x, None).isIntegral()
    }

    /// Is this variable defined as a linear sum of other variables?
    pub fn isAuxiliary(&self, x: ArithVar) -> bool {
        self.d_vars.borrow()[x].d_auxiliary
    }

    /// Is the variable both input and not auxiliary?
    pub fn isIntegerInput(&self, x: ArithVar) -> bool {
        self.isInteger(x) && !self.isAuxiliary(x)
    }

    /// Whether the assignment or a bound of some variable may have a non-zero
    /// infinitesimal part. If this returns false, no variable has one. This
    /// may return true when only released variables have one.
    pub fn hasNonStandardValues(&self) -> bool {
        self.d_numNonStandardAssignments.get() > 0 || self.d_numNonStandardBounds.get() > 0
    }

    /// Calls vi.setAssignment, maintaining d_numNonStandardAssignments
    fn setAssignmentCounted(
        &self,
        vi: &mut VarInfo,
        a: &DeltaRational,
        prev: &mut BoundsInfo,
    ) -> bool {
        let wasNonStandard = !vi.d_assignment.infinitesimalIsZero();
        let ret = vi.setAssignment(a, prev);
        let isNonStandard = !vi.d_assignment.infinitesimalIsZero();
        if wasNonStandard != isNonStandard {
            let n = &self.d_numNonStandardAssignments;
            n.set(if isNonStandard {
                n.get() + 1
            } else {
                n.get() - 1
            });
        }
        ret
    }

    /// Calls vi.setLowerBound, maintaining d_numNonStandardBounds
    fn setLowerBoundCounted(
        &self,
        vi: &mut VarInfo,
        c: &ConstraintP,
        prev: &mut BoundsInfo,
    ) -> bool {
        let wasNonStandard = isNonStandardBound(&vi.d_lb);
        let ret = vi.setLowerBound(c, prev);
        let isNonStandard = isNonStandardBound(&vi.d_lb);
        if wasNonStandard != isNonStandard {
            let n = &self.d_numNonStandardBounds;
            n.set(if isNonStandard {
                n.get() + 1
            } else {
                n.get() - 1
            });
        }
        ret
    }

    /// Calls vi.setUpperBound, maintaining d_numNonStandardBounds
    fn setUpperBoundCounted(
        &self,
        vi: &mut VarInfo,
        c: &ConstraintP,
        prev: &mut BoundsInfo,
    ) -> bool {
        let wasNonStandard = isNonStandardBound(&vi.d_ub);
        let ret = vi.setUpperBound(c, prev);
        let isNonStandard = isNonStandardBound(&vi.d_ub);
        if wasNonStandard != isNonStandard {
            let n = &self.d_numNonStandardBounds;
            n.set(if isNonStandard {
                n.get() + 1
            } else {
                n.get() - 1
            });
        }
        ret
    }

    pub fn releaseArithVar(&self, v: ArithVar) {
        let (node, canBeReclaimed) = {
            let mut d_vars = self.d_vars.borrow_mut();
            let vi = d_vars.get(v);
            let node = vi.d_node.clone();
            vi.uninitialize();
            (node, vi.canBeReclaimed())
        };
        let removed = self.d_nodeToArithVarMap.borrow_mut().remove(&node);
        Assert!(removed.is_some());
        drop(node);

        if self.d_safeAssignment.borrow().isKey(v) {
            self.d_safeAssignment.borrow_mut().remove(v);
        }
        if canBeReclaimed {
            self.d_pool.borrow_mut().push(v);
        } else {
            self.d_released.borrow_mut().push(v);
        }
    }

    pub fn canBeReleased(&self, v: ArithVar) -> bool {
        self.d_vars.borrow()[v].canBeReclaimed()
    }

    pub fn attemptToReclaimReleased(&self) {
        let mut d_released = self.d_released.borrow_mut();
        let mut writePos = 0;
        let N = d_released.len();
        for readPos in 0..N {
            let v = d_released[readPos];
            if self.canBeReleased(v) {
                self.d_pool.borrow_mut().push(v);
            } else {
                d_released[writePos] = v;
                writePos += 1;
            }
        }
        d_released.truncate(writePos);
    }

    /// Allocates a freshly allocated variables.
    pub fn allocateVariable(&self) -> ArithVar {
        if self.d_pool.borrow().is_empty() {
            self.attemptToReclaimReleased();
        }
        let pooled = self.d_pool.borrow_mut().pop();
        let varX = match pooled {
            Some(varX) => {
                // the assignment of varX is reset below, which we account for
                // here
                let d_vars = self.d_vars.borrow();
                let old = &d_vars[varX];
                Assert!(old.d_lb == NullConstraint && old.d_ub == NullConstraint);
                if !old.d_assignment.infinitesimalIsZero() {
                    let n = &self.d_numNonStandardAssignments;
                    Assert!(n.get() > 0);
                    n.set(n.get() - 1);
                }
                varX
            }
            None => {
                let varX = self.d_numberOfVariables.get();
                self.d_numberOfVariables.set(varX + 1);
                varX
            }
        };
        self.d_vars.borrow_mut().set(varX, &VarInfo::default());
        varX
    }

    pub fn getDelta(&self) -> Ref<'_, Rational> {
        if !self.d_deltaIsSafe.get() {
            let nextDelta = self.d_deltaComputingFunc.call();
            self.setDelta(&nextDelta);
        }
        Assert!(self.d_deltaIsSafe.get());
        self.d_delta.borrow()
    }

    pub fn boundsAreEqual(&self, x: ArithVar) -> bool {
        if self.hasLowerBound(x) && self.hasUpperBound(x) {
            self.getUpperBound(x) == self.getLowerBound(x)
        } else {
            false
        }
    }

    /// Precondition: assumes boundsAreEqual(x).
    /// If the either the lower/ upper bound is an equality, eq,
    /// this returns make_pair(eq, NullConstraint).
    /// Otherwise, this returns make_pair(lb, ub).
    pub fn explainEqualBounds(&self, x: ArithVar) -> (ConstraintP, ConstraintP) {
        Assert!(self.boundsAreEqual(x));

        let lb = self.getLowerBoundConstraint(x);
        let ub = self.getUpperBoundConstraint(x);
        if lb.get().isEquality() {
            (lb, NullConstraint)
        } else if ub.get().isEquality() {
            (ub, NullConstraint)
        } else {
            (lb, ub)
        }
    }

    /// Sets an unsafe variable assignment
    pub fn setAssignment(&self, x: ArithVar, r: &DeltaRational) {
        let mut prev = BoundsInfo::default();
        let changed = {
            let mut d_vars = self.d_vars.borrow_mut();
            let vi = d_vars.get(x);
            if !self.d_safeAssignment.borrow().isKey(x) {
                self.d_safeAssignment.borrow_mut().set(x, &vi.d_assignment);
            }
            self.invalidateDelta();
            self.setAssignmentCounted(vi, r, &mut prev)
        };
        if changed {
            self.addToBoundQueue(x, &prev);
        }
    }

    /// The overload `setAssignment(x, safe, r)`.
    pub fn setAssignment_safe(&self, x: ArithVar, safe: &DeltaRational, r: &DeltaRational) {
        if safe == r {
            if self.d_safeAssignment.borrow().isKey(x) {
                self.d_safeAssignment.borrow_mut().remove(x);
            }
        } else {
            self.d_safeAssignment.borrow_mut().set(x, safe);
        }

        self.invalidateDelta();
        let mut prev = BoundsInfo::default();
        let changed = self.setAssignmentCounted(self.d_vars.borrow_mut().get(x), r, &mut prev);
        if changed {
            self.addToBoundQueue(x, &prev);
        }
    }

    /// Initializes a variable to a safe value.
    pub fn initialize(&self, x: ArithVar, n: &Node, aux: bool) {
        self.d_vars.borrow_mut().get(x).initialize(x, n, aux);
        self.d_nodeToArithVarMap.borrow_mut().insert(n.clone(), x);
    }

    pub fn allocate(&self, n: &Node, aux: Option<bool>) -> ArithVar {
        let v = self.allocateVariable();
        self.initialize(v, n, aux.unwrap_or(false));
        v
    }

    /// Must know that the bound exists before calling this!
    pub fn getUpperBound(&self, x: ArithVar) -> DeltaRational {
        Assert!(self.inMaps(x));
        Assert!(self.hasUpperBound(x));
        self.getUpperBoundConstraint(x).get().getValue().clone()
    }

    pub fn getLowerBound(&self, x: ArithVar) -> DeltaRational {
        Assert!(self.inMaps(x));
        Assert!(self.hasLowerBound(x));
        self.getLowerBoundConstraint(x).get().getValue().clone()
    }

    /// Gets the last assignment to a variable that is known to be
    /// consistent.
    pub fn getSafeAssignment(&self, x: ArithVar) -> Ref<'_, DeltaRational> {
        Assert!(self.inMaps(x));
        if self.d_safeAssignment.borrow().isKey(x) {
            Ref::map(self.d_safeAssignment.borrow(), |m| &m[x])
        } else {
            Ref::map(self.d_vars.borrow(), |m| &m[x].d_assignment)
        }
    }

    /// eikon: without `safe`, the overload `getAssignment(x)`, which is
    /// `getAssignment(x, false)`.
    pub fn getAssignment(&self, x: ArithVar, safe: Option<bool>) -> Ref<'_, DeltaRational> {
        Assert!(self.inMaps(x));
        if safe == Some(true) && self.d_safeAssignment.borrow().isKey(x) {
            Ref::map(self.d_safeAssignment.borrow(), |m| &m[x])
        } else {
            Ref::map(self.d_vars.borrow(), |m| &m[x].d_assignment)
        }
    }

    /// This sets the lower bound for a variable in the current context.
    /// This must be stronger the previous constraint.
    pub fn setLowerBoundConstraint(&self, c: &ConstraintP) {
        AssertArgument!(
            *c != NullConstraint,
            c,
            "Cannot set a lower bound to NullConstraint."
        );
        AssertArgument!(
            c.get().isEquality() || c.get().isLowerBound(),
            c,
            "Constraint type must be set to an equality or UpperBound."
        );
        let x = c.get().getVariable();
        Assert!(self.inMaps(x));
        Assert!(self.greaterThanLowerBound(x, c.get().getValue()));

        self.invalidateDelta();
        self.pushLowerBound(x);
        let mut prev = BoundsInfo::default();
        let changed = self.setLowerBoundCounted(self.d_vars.borrow_mut().get(x), c, &mut prev);
        if changed {
            self.addToBoundQueue(x, &prev);
        }
    }

    /// This sets the upper bound for a variable in the current context.
    /// This must be stronger the previous constraint.
    pub fn setUpperBoundConstraint(&self, c: &ConstraintP) {
        AssertArgument!(
            *c != NullConstraint,
            c,
            "Cannot set a upper bound to NullConstraint."
        );
        AssertArgument!(
            c.get().isEquality() || c.get().isUpperBound(),
            c,
            "Constraint type must be set to an equality or UpperBound."
        );

        let x = c.get().getVariable();
        Assert!(self.inMaps(x));
        Assert!(self.lessThanUpperBound(x, c.get().getValue()));

        self.invalidateDelta();
        self.pushUpperBound(x);
        let mut prev = BoundsInfo::default();
        let changed = self.setUpperBoundCounted(self.d_vars.borrow_mut().get(x), c, &mut prev);
        if changed {
            self.addToBoundQueue(x, &prev);
        }
    }

    /// Returns the constraint for the upper bound of a variable.
    pub fn getUpperBoundConstraint(&self, x: ArithVar) -> ConstraintP {
        self.d_vars.borrow()[x].d_ub.clone()
    }
    /// Returns the constraint for the lower bound of a variable.
    pub fn getLowerBoundConstraint(&self, x: ArithVar) -> ConstraintP {
        self.d_vars.borrow()[x].d_lb.clone()
    }

    /// If lowerbound > - \infty:
    ///   return getAssignment(x).cmp(getLowerBound(x))
    /// If lowerbound = - \infty:
    ///   return 1
    pub fn cmpToLowerBound(&self, x: ArithVar, c: &DeltaRational) -> i32 {
        if !self.hasLowerBound(x) {
            // l = -\intfy
            // ? c < -\infty |-  _|_
            1
        } else {
            c.cmp(&self.getLowerBound(x))
        }
    }

    pub fn strictlyLessThanLowerBound(&self, x: ArithVar, c: &DeltaRational) -> bool {
        self.cmpToLowerBound(x, c) < 0
    }
    pub fn lessThanLowerBound(&self, x: ArithVar, c: &DeltaRational) -> bool {
        self.cmpToLowerBound(x, c) <= 0
    }
    pub fn strictlyGreaterThanLowerBound(&self, x: ArithVar, c: &DeltaRational) -> bool {
        self.cmpToLowerBound(x, c) > 0
    }
    pub fn greaterThanLowerBound(&self, x: ArithVar, c: &DeltaRational) -> bool {
        self.cmpToLowerBound(x, c) >= 0
    }

    /// If upperbound < \infty:
    ///   return getAssignment(x).cmp(getUpperBound(x))
    /// If upperbound = \infty:
    ///   return -1
    pub fn cmpToUpperBound(&self, x: ArithVar, c: &DeltaRational) -> i32 {
        if !self.hasUpperBound(x) {
            // u = \intfy
            //  ? c > \infty |-  _|_
            -1
        } else {
            c.cmp(&self.getUpperBound(x))
        }
    }

    pub fn strictlyLessThanUpperBound(&self, x: ArithVar, c: &DeltaRational) -> bool {
        self.cmpToUpperBound(x, c) < 0
    }
    pub fn lessThanUpperBound(&self, x: ArithVar, c: &DeltaRational) -> bool {
        self.cmpToUpperBound(x, c) <= 0
    }
    pub fn strictlyGreaterThanUpperBound(&self, x: ArithVar, c: &DeltaRational) -> bool {
        self.cmpToUpperBound(x, c) > 0
    }
    pub fn greaterThanUpperBound(&self, x: ArithVar, c: &DeltaRational) -> bool {
        self.cmpToUpperBound(x, c) >= 0
    }

    pub fn cmpAssignmentLowerBound(&self, x: ArithVar) -> i32 {
        self.d_vars.borrow()[x].d_cmpAssignmentLB
    }
    pub fn cmpAssignmentUpperBound(&self, x: ArithVar) -> i32 {
        self.d_vars.borrow()[x].d_cmpAssignmentUB
    }

    pub fn atBoundCounts(&self, x: ArithVar) -> BoundCounts {
        self.d_vars.borrow()[x].atBoundCounts()
    }
    pub fn hasBoundCounts(&self, x: ArithVar) -> BoundCounts {
        self.d_vars.borrow()[x].hasBoundCounts()
    }
    pub fn boundsInfo(&self, x: ArithVar) -> BoundsInfo {
        self.d_vars.borrow()[x].boundsInfo()
    }

    pub fn equalsLowerBound(&self, x: ArithVar, c: &DeltaRational) -> bool {
        if !self.hasLowerBound(x) {
            false
        } else {
            *c == self.getLowerBound(x)
        }
    }
    pub fn equalsUpperBound(&self, x: ArithVar, c: &DeltaRational) -> bool {
        if !self.hasUpperBound(x) {
            false
        } else {
            *c == self.getUpperBound(x)
        }
    }

    /// returns true iff x has both a lower and upper bound.
    pub fn hasEitherBound(&self, x: ArithVar) -> bool {
        self.hasLowerBound(x) || self.hasUpperBound(x)
    }

    pub fn hasLowerBound(&self, x: ArithVar) -> bool {
        self.d_vars.borrow()[x].d_lb != NullConstraint
    }
    pub fn hasUpperBound(&self, x: ArithVar) -> bool {
        self.d_vars.borrow()[x].d_ub != NullConstraint
    }

    pub fn strictlyBelowUpperBound(&self, x: ArithVar) -> bool {
        self.d_vars.borrow()[x].d_cmpAssignmentUB < 0
    }

    pub fn strictlyAboveLowerBound(&self, x: ArithVar) -> bool {
        self.d_vars.borrow()[x].d_cmpAssignmentLB > 0
    }

    pub fn assignmentIsConsistent(&self, x: ArithVar) -> bool {
        let d_vars = self.d_vars.borrow();
        d_vars[x].d_cmpAssignmentLB >= 0 && d_vars[x].d_cmpAssignmentUB <= 0
    }

    fn clearSafeAssignments(&self, revert: bool) {
        if revert && !self.d_safeAssignment.borrow().empty() {
            self.invalidateDelta();
        }

        while !self.d_safeAssignment.borrow().empty() {
            let atBack = self.d_safeAssignment.borrow().back();
            if revert {
                let safe = self.d_safeAssignment.borrow()[atBack].clone();
                let mut prev = BoundsInfo::default();
                let changed = self.setAssignmentCounted(
                    self.d_vars.borrow_mut().get(atBack),
                    &safe,
                    &mut prev,
                );
                if changed {
                    self.addToBoundQueue(atBack, &prev);
                }
            }
            self.d_safeAssignment.borrow_mut().pop_back();
        }
    }

    /// Reverts all variable assignments to their safe values.
    pub fn revertAssignmentChanges(&self) {
        self.clearSafeAssignments(true);
    }

    /// Commits all variables assignments as safe.
    pub fn commitAssignmentChanges(&self) {
        self.clearSafeAssignments(false);
    }

    pub fn lowerBoundIsZero(&self, x: ArithVar) -> bool {
        self.hasLowerBound(x) && self.getLowerBound(x).sgn() == 0
    }

    pub fn upperBoundIsZero(&self, x: ArithVar) -> bool {
        self.hasUpperBound(x) && self.getUpperBound(x).sgn() == 0
    }

    fn pushUpperBound(&self, x: ArithVar) {
        let pair = {
            let mut d_vars = self.d_vars.borrow_mut();
            let vi = d_vars.get(x);
            vi.d_pushCount += 1;
            (vi.d_var, vi.d_ub.clone())
        };
        self.d_ubRevertHistory.push_back(&pair);
    }
    fn pushLowerBound(&self, x: ArithVar) {
        let pair = {
            let mut d_vars = self.d_vars.borrow_mut();
            let vi = d_vars.get(x);
            vi.d_pushCount += 1;
            (vi.d_var, vi.d_lb.clone())
        };
        self.d_lbRevertHistory.push_back(&pair);
    }

    fn popUpperBound(&self, c: &AVCPair) {
        let x = c.0;
        let mut prev = BoundsInfo::default();
        let changed = {
            let mut d_vars = self.d_vars.borrow_mut();
            let vi = d_vars.get(x);
            let changed = self.setUpperBoundCounted(vi, &c.1, &mut prev);
            vi.d_pushCount -= 1;
            changed
        };
        if changed {
            self.addToBoundQueue(x, &prev);
        }
    }
    fn popLowerBound(&self, c: &AVCPair) {
        let x = c.0;
        let mut prev = BoundsInfo::default();
        let changed = {
            let mut d_vars = self.d_vars.borrow_mut();
            let vi = d_vars.get(x);
            let changed = self.setLowerBoundCounted(vi, &c.1, &mut prev);
            vi.d_pushCount -= 1;
            changed
        };
        if changed {
            self.addToBoundQueue(x, &prev);
        }
    }

    pub fn addToBoundQueue(&self, v: ArithVar, prev: &BoundsInfo) {
        if self.d_enqueueingBoundCounts.get() && !self.d_boundsQueue.borrow().isKey(v) {
            self.d_boundsQueue.borrow_mut().set(v, prev);
        }
    }

    pub fn selectBoundsInfo(&self, v: ArithVar, old: bool) -> BoundsInfo {
        if old && self.d_boundsQueue.borrow().isKey(v) {
            self.d_boundsQueue.borrow()[v]
        } else {
            self.boundsInfo(v)
        }
    }

    pub fn boundsQueueEmpty(&self) -> bool {
        self.d_boundsQueue.borrow().empty()
    }

    pub fn processBoundsQueue(&self, changed: &dyn BoundUpdateCallback) {
        while !self.boundsQueueEmpty() {
            let (v, prev) = {
                let mut d_boundsQueue = self.d_boundsQueue.borrow_mut();
                let v = d_boundsQueue.back();
                let prev = d_boundsQueue[v];
                d_boundsQueue.pop_back();
                (v, prev)
            };
            let curr = self.boundsInfo(v);
            if prev != curr {
                changed.call(v, &prev);
            }
        }
    }

    pub fn invalidateDelta(&self) {
        self.d_deltaIsSafe.set(false);
    }

    pub fn setDelta(&self, d: &Rational) {
        *self.d_delta.borrow_mut() = d.clone();
        self.d_deltaIsSafe.set(true);
    }

    pub fn startQueueingBoundCounts(&self) {
        self.d_enqueueingBoundCounts.set(true);
    }
    pub fn stopQueueingBoundCounts(&self) {
        self.d_enqueueingBoundCounts.set(false);
    }

    fn inMaps(&self, x: ArithVar) -> bool {
        x < self.getNumberOfVariables()
    }
}

impl Drop for ArithVariables {
    /// eikon: C++ destroys the members from the last; of those that hold
    /// nodes, the map from nodes goes before d_vars (docs/porting.md,
    /// "Order of destruction").
    fn drop(&mut self) {
        drop(self.d_nodeToArithVarMap.take());
    }
}
