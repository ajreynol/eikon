//! Port of src/theory/quantifiers/quant_bound_inference.{h,cpp}.
//!
//! Quantifiers bound inference.
//!
//! The bounded integers module (`d_bint`), which QuantifiersModules owns, is
//! a `Weak`. `d_may_complete` is a `HashMap`, as cvc5's is an
//! `unordered_map`; nothing iterates over it.

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;
use crate::theory::quantifiers::fmf::bounded_integers::BoundedIntegers;
use crate::theory::rep_set_iterator::RepSetIterator;
use crate::util::cardinality_class::isCardinalityClassFinite;

/// Types of bounds that can be inferred for quantified formulas
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BoundVarType {
    /// a variable has a finite bound because it has finite cardinality
    BOUND_FINITE,
    /// a variable has a finite bound because it is in an integer range, e.g.
    ///   forall x. u <= x <= l => P(x)
    BOUND_INT_RANGE,
    /// a variable has a finite bound because it is a member of a set, e.g.
    ///   forall x. x in S => P(x)
    BOUND_SET_MEMBER,
    /// a variable has a finite bound because only a fixed set of terms are
    /// relevant for it in the domain of the quantified formula, e.g.
    ///   forall x. ( x = t1 OR ... OR x = tn ) => P(x)
    BOUND_FIXED_SET,
    /// a bound has not been inferred for the variable
    BOUND_NONE,
}
pub use BoundVarType::*;

/// This class is the central utility for determining if the domain of a
/// quantified formula is finite, or whether its domain can be restricted to
/// a finite subdomain based on one of the above types.
pub struct QuantifiersBoundInference {
    /// The maximum cardinality for which we complete
    d_cardMax: u32,
    /// Whether finite model finding is enabled
    d_isFmf: bool,
    /// may complete
    d_may_complete: RefCell<HashMap<TypeNode, bool>>,
    /// The bounded integers module, which may help infer bounds
    d_bint: RefCell<Option<Weak<BoundedIntegers>>>,
}

impl QuantifiersBoundInference {
    /// @param cardMax The maximum cardinality we consider to be small enough
    /// to "complete" below.
    /// @param isFmf Whether finite model finding (for uninterpreted sorts) is
    /// enabled.
    pub fn new(cardMax: u32, isFmf: Option<bool>) -> Self {
        Self {
            d_cardMax: cardMax,
            d_isFmf: isFmf.unwrap_or(false),
            d_may_complete: RefCell::new(HashMap::new()),
            d_bint: RefCell::new(None),
        }
    }

    /// finish initialize
    pub fn finishInit(&self, b: Option<&Rc<BoundedIntegers>>) {
        *self.d_bint.borrow_mut() = b.map(Rc::downgrade);
    }

    /// eikon: `d_bint`, counted, or `None` if there is none.
    fn bint(&self) -> Option<Rc<BoundedIntegers>> {
        self.d_bint
            .borrow()
            .as_ref()
            .map(|b| b.upgrade().expect("the bounded integers module"))
    }

    /// may complete type
    ///
    /// Returns true if the type tn is closed enumerable, is interpreted as a
    /// finite type, and has cardinality less than some reasonable value
    /// (currently < 1000). This method caches the results of whether each type
    /// may be completed.
    pub fn mayComplete(&self, tn: &TypeNode) -> bool {
        if let Some(mc) = self.d_may_complete.borrow().get(tn) {
            return *mc;
        }
        // cache
        let mc = Self::mayComplete_card(tn, self.d_cardMax);
        self.d_may_complete.borrow_mut().insert(tn.clone(), mc);
        mc
    }

    /// Static version of the above method where maximum cardinality is
    /// configurable.
    pub fn mayComplete_card(tn: &TypeNode, maxCard: u32) -> bool {
        if !tn.isClosedEnumerable() {
            return false;
        }
        let mut mc = false;
        // we cannot use FMF to complete interpreted types, thus we pass
        // false for fmfEnabled here
        if isCardinalityClassFinite(tn.getCardinalityClass(), false) {
            let c = tn.getCardinality();
            if !c.isLargeFinite() {
                // check if less than fixed upper bound
                mc = c.getFiniteCardinality() < maxCard;
            }
        }
        mc
    }

    /// does variable v of quantified formula q have a finite bound?
    pub fn isFiniteBound(&self, q: &Node, v: &Node) -> bool {
        if let Some(bint) = self.bint()
            && bint.isBound(q, v)
        {
            return true;
        }
        let tn = v.getType(None);
        (tn.isUninterpretedSort() && self.d_isFmf) || self.mayComplete(&tn)
    }

    /// get bound var type
    ///
    /// This returns the type of bound that was inferred for variable v of
    /// quantified formula q.
    pub fn getBoundVarType(&self, q: &Node, v: &Node) -> BoundVarType {
        if let Some(bint) = self.bint() {
            let bvt = bint.getBoundVarType(q, v);
            // If the bounded integer module has a bound, use it. Otherwise, we fall
            // through.
            if bvt != BOUND_NONE {
                return bvt;
            }
        }
        if self.isFiniteBound(q, v) {
            BOUND_FINITE
        } else {
            BOUND_NONE
        }
    }

    /// Get the indices of bound variables, in the order they should be
    /// processed in a RepSetIterator.
    ///
    /// For details, see BoundedIntegers::getBoundVarIndices.
    pub fn getBoundVarIndices(&self, q: &Node, indices: &mut Vec<usize>) {
        Assert!(indices.is_empty());
        // we take the bounded variables first
        if let Some(bint) = self.bint() {
            bint.getBoundVarIndices(q, indices);
        }
        // then get the remaining ones
        for i in 0..q[0].getNumChildren() {
            if !indices.contains(&i) {
                indices.push(i);
            }
        }
    }

    /// Get bound elements
    ///
    /// This gets the (finite) enumeration of the range of variable v of
    /// quantified formula q and adds it into the vector elements in the
    /// context of the iteration being performed by rsi. It returns true if it
    /// could successfully determine this range.
    ///
    /// For details, see BoundedIntegers::getBoundElements.
    pub fn getBoundElements(
        &self,
        rsi: &RepSetIterator<'_>,
        initial: bool,
        q: &Node,
        v: &Node,
        elements: &mut Vec<Node>,
    ) -> bool {
        if let Some(bint) = self.bint() {
            return bint.getBoundElements(rsi, initial, q, v, elements);
        }
        false
    }
}
