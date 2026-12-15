//! Port of src/theory/arith/linear/callbacks.{h,cpp}.
//!
//! The callbacks that point to the TheoryArithPrivate that builds them hold
//! a `Weak` to it (docs/porting.md, "Mutual references"). The abstract
//! classes are traits, whose `operator()` is `call`.
//!
//! Left out: NodeCallBack, which no class implements and nothing uses
//! (docs/cvc5-changes.md, "Code that nothing reaches").

use std::rc::Weak;

use crate::Assert;
use crate::Kind;
use crate::base::pointer::Pointer;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::proof::proof_node::Pf;
use crate::theory::arith::linear::arithvar::ArithVar;
use crate::theory::arith::linear::bound_counts::{BoundCounts, BoundsInfo};
use crate::theory::arith::linear::constraint_forward::{
    ConstraintCP, ConstraintCPVec, ConstraintP, NullConstraint, RationalVector,
};
use crate::theory::arith::linear::theory_arith_private::TheoryArithPrivate;
use crate::theory::inference_id::InferenceId;
use crate::util::rational::Rational;

/// ArithVarCallBack provides a mechanism for agreeing on callbacks while
/// breaking mutual recursion inclusion order problems.
pub trait ArithVarCallBack {
    fn call(&self, x: ArithVar);
}

/// Requests arithmetic variables for internal use,
/// and releases arithmetic variables that are no longer being used.
pub trait ArithVarMalloc {
    fn request(&self) -> ArithVar;
    fn release(&self, v: ArithVar);
}

pub trait TNodeCallBack {
    fn call(&self, n: &TNode);
}

pub trait RationalCallBack {
    fn call(&self) -> Rational;
}

#[derive(Clone)]
pub struct SetupLiteralCallBack {
    d_arith: Weak<TheoryArithPrivate>,
}

impl SetupLiteralCallBack {
    pub fn new(ta: &Weak<TheoryArithPrivate>) -> SetupLiteralCallBack {
        SetupLiteralCallBack {
            d_arith: ta.clone(),
        }
    }
}

impl TNodeCallBack for SetupLiteralCallBack {
    fn call(&self, lit: &TNode) {
        let atom = if lit.getKind() == Kind::NOT {
            lit[0].clone()
        } else {
            lit.clone()
        };
        let d_arith = self.d_arith.get();
        if !d_arith.isSetup(&Node::from(&atom)) {
            d_arith.setupAtom(&atom);
        }
    }
}

#[derive(Clone)]
pub struct DeltaComputeCallback {
    d_ta: Weak<TheoryArithPrivate>,
}

impl DeltaComputeCallback {
    pub fn new(ta: &Weak<TheoryArithPrivate>) -> DeltaComputeCallback {
        DeltaComputeCallback { d_ta: ta.clone() }
    }
}

impl RationalCallBack for DeltaComputeCallback {
    fn call(&self) -> Rational {
        self.d_ta.get().deltaValueForTotalOrder()
    }
}

#[derive(Clone)]
pub struct BasicVarModelUpdateCallBack {
    d_ta: Weak<TheoryArithPrivate>,
}

impl BasicVarModelUpdateCallBack {
    pub fn new(ta: &Weak<TheoryArithPrivate>) -> BasicVarModelUpdateCallBack {
        BasicVarModelUpdateCallBack { d_ta: ta.clone() }
    }
}

impl ArithVarCallBack for BasicVarModelUpdateCallBack {
    fn call(&self, x: ArithVar) {
        self.d_ta.get().signal(x);
    }
}

#[derive(Clone)]
pub struct TempVarMalloc {
    d_ta: Weak<TheoryArithPrivate>,
}

impl TempVarMalloc {
    pub fn new(ta: &Weak<TheoryArithPrivate>) -> TempVarMalloc {
        TempVarMalloc { d_ta: ta.clone() }
    }
}

impl ArithVarMalloc for TempVarMalloc {
    fn request(&self) -> ArithVar {
        let d_ta = self.d_ta.get();
        let nm = d_ta.base.nodeManager();
        let skolem = NodeManager::mkDummySkolem("tmpVar", &nm.realType(), None);
        d_ta.requestArithVar(&skolem, false, true)
    }
    fn release(&self, v: ArithVar) {
        self.d_ta.get().releaseArithVar(v);
    }
}

#[derive(Clone)]
pub struct RaiseConflict {
    d_ta: Weak<TheoryArithPrivate>,
}

impl RaiseConflict {
    pub fn new(ta: &Weak<TheoryArithPrivate>) -> RaiseConflict {
        RaiseConflict { d_ta: ta.clone() }
    }

    /// Calls d_ta.raiseConflict(c)
    pub fn raiseConflict(&self, c: &ConstraintCP, id: InferenceId) {
        Assert!(c.get().inConflict());
        self.d_ta.get().raiseConflict(c, id);
    }
}

pub struct FarkasConflictBuilder {
    d_farkas: RationalVector,
    d_constraints: ConstraintCPVec,
    d_consequent: ConstraintCP,
    d_consequentSet: bool,
    d_produceProofs: bool,
}

impl FarkasConflictBuilder {
    /// Constructs a new FarkasConflictBuilder.
    pub fn new(produceProofs: bool) -> FarkasConflictBuilder {
        let mut b = FarkasConflictBuilder {
            d_farkas: RationalVector::new(),
            d_constraints: ConstraintCPVec::new(),
            d_consequent: NullConstraint,
            d_consequentSet: false,
            d_produceProofs: produceProofs,
        };
        b.reset();
        b
    }

    /// Returns true if a conflict has been pushed back since the last reset.
    pub fn underConstruction(&self) -> bool {
        self.d_consequent != NullConstraint
    }

    /// Returns true if the consequent has been set since the last reset.
    pub fn consequentIsSet(&self) -> bool {
        self.d_consequentSet
    }

    /// Resets the state of the buffer.
    pub fn reset(&mut self) {
        self.d_consequent = NullConstraint;
        self.d_constraints.clear();
        self.d_consequentSet = false;
        if self.d_produceProofs {
            self.d_farkas.clear();
        }
        Assert!(!self.underConstruction());
    }

    /// Adds an antecedent constraint to the conflict under construction
    /// with the farkas coefficient fc * mult.
    ///
    /// The value mult is either 1 or -1.
    ///
    /// eikon: without `mult`, the overload that adds it with the farkas
    /// coefficient fc.
    pub fn addConstraint(&mut self, c: &ConstraintCP, fc: &Rational, mult: Option<&Rational>) {
        if let Some(mult) = mult {
            Assert!(!mult.isZero());
            if self.d_produceProofs && !mult.isOne() {
                let prod = fc * mult;
                self.addConstraint(c, &prod, None);
            } else {
                self.addConstraint(c, fc, None);
            }
            return;
        }
        Assert!(
            !self.d_produceProofs
                || (!self.underConstruction()
                    && self.d_constraints.is_empty()
                    && self.d_farkas.is_empty())
                || (self.underConstruction()
                    && self.d_constraints.len() + 1 == self.d_farkas.len())
        );
        Assert!(self.d_produceProofs || self.d_farkas.is_empty());
        Assert!(c.get().isTrue());

        if self.d_consequent == NullConstraint {
            self.d_consequent = c.clone();
        } else {
            self.d_constraints.push(c.clone());
        }
        if self.d_produceProofs {
            self.d_farkas.push(fc.clone());
        }
        Assert!(!self.d_produceProofs || self.d_constraints.len() + 1 == self.d_farkas.len());
        Assert!(self.d_produceProofs || self.d_farkas.is_empty());
    }

    /// Makes the last constraint added the consequent.
    /// Can be done exactly once per reset().
    pub fn makeLastConsequent(&mut self) {
        Assert!(!self.d_consequentSet);
        Assert!(self.underConstruction());

        if self.d_constraints.is_empty() {
            // no-op
            self.d_consequentSet = true;
        } else {
            Assert!(self.d_consequent != NullConstraint);
            let last = self.d_constraints.last().unwrap().clone();
            *self.d_constraints.last_mut().unwrap() = self.d_consequent.clone();
            self.d_consequent = last;
            if self.d_produceProofs {
                let n = self.d_farkas.len();
                self.d_farkas.swap(0, n - 1);
            }
            self.d_consequentSet = true;
        }

        Assert!(!self.d_consequent.get().negationHasProof());
        Assert!(self.d_consequentSet);
    }

    /// Turns the antecendents into a proof of the negation of one of the
    /// antecedents.
    ///
    /// The buffer is no longer underConstruction afterwards.
    ///
    /// precondition:
    /// - At least two constraints have been asserted.
    /// - makeLastConsequent() has been called.
    ///
    /// postcondition: The returned constraint is in conflict.
    pub fn commitConflict(&mut self, nm: &NodeManager) -> ConstraintCP {
        Assert!(self.underConstruction());
        Assert!(!self.d_constraints.is_empty());
        Assert!(
            !self.d_produceProofs
                || (!self.underConstruction()
                    && self.d_constraints.is_empty()
                    && self.d_farkas.is_empty())
                || (self.underConstruction()
                    && self.d_constraints.len() + 1 == self.d_farkas.len())
        );
        Assert!(self.d_produceProofs || self.d_farkas.is_empty());
        Assert!(self.d_consequentSet);

        let not_c: ConstraintP = self.d_consequent.get().getNegation();
        let coeffs = if self.d_produceProofs {
            Some(&self.d_farkas)
        } else {
            None
        };
        not_c
            .get()
            .impliedByFarkas(nm, &self.d_constraints, coeffs, true);

        self.reset();
        Assert!(!self.underConstruction());
        Assert!(not_c.get().inConflict());
        Assert!(!self.d_consequentSet);
        not_c
    }
}

#[derive(Clone)]
pub struct RaiseEqualityEngineConflict {
    d_ta: Weak<TheoryArithPrivate>,
}

impl RaiseEqualityEngineConflict {
    pub fn new(ta: &Weak<TheoryArithPrivate>) -> RaiseEqualityEngineConflict {
        RaiseEqualityEngineConflict { d_ta: ta.clone() }
    }

    /// If you are not an equality engine, don't use this!
    ///
    /// The proof should prove that `n` is a conflict.
    pub fn raiseEEConflict(&self, n: &Node, pf: Option<Pf>) {
        self.d_ta.get().raiseBlackBoxConflict(n, pf);
    }
}

#[derive(Clone)]
pub struct BoundCountingLookup {
    d_ta: Weak<TheoryArithPrivate>,
}

impl BoundCountingLookup {
    pub fn new(ta: &Weak<TheoryArithPrivate>) -> BoundCountingLookup {
        BoundCountingLookup { d_ta: ta.clone() }
    }

    pub fn boundsInfo(&self, basic: ArithVar) -> BoundsInfo {
        self.d_ta.get().boundsInfo(basic)
    }
    pub fn atBounds(&self, basic: ArithVar) -> BoundCounts {
        self.boundsInfo(basic).atBounds()
    }
    pub fn hasBounds(&self, basic: ArithVar) -> BoundCounts {
        self.boundsInfo(basic).hasBounds()
    }
}
