//! Port of src/theory/quantifiers/cegqi/ceg_utils.{h,cpp}.
//!
//! Utilities for counterexample-guided quantifier instantiation.
//!
//! eikon: the enumerations are unscoped in cvc5, so their values are
//! exported beside them. `operator<<` of each is `Display`. A solved form
//! is copied in `CegInstantiator::constructInstantiation`, so it and the
//! term properties are `Clone`.

use std::fmt;

use crate::Assert;
use crate::AssertEqual;
use crate::expr::kind::Kind;
use crate::expr::node::Node;
use crate::theory::arith::arith_utilities as arith;

/// Descriptions of the types of constraints that a term was solved for in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CegTermType {
    // invalid
    CEG_TT_INVALID,
    // term was the result of solving an equality
    CEG_TT_EQUAL,
    // term was the result of solving a non-strict lower bound x >= t
    CEG_TT_LOWER,
    // term was the result of solving a strict lower bound x > t
    CEG_TT_LOWER_STRICT,
    // term was the result of solving a non-strict upper bound x <= t
    CEG_TT_UPPER,
    // term was the result of solving a strict upper bound x < t
    CEG_TT_UPPER_STRICT,
}
pub use CegTermType::*;

/// make (non-strict term type) c a strict term type
pub fn mkStrictCTT(c: CegTermType) -> CegTermType {
    Assert!(!isStrictCTT(c));
    if c == CEG_TT_LOWER {
        return CEG_TT_LOWER_STRICT;
    } else if c == CEG_TT_UPPER {
        return CEG_TT_UPPER_STRICT;
    }
    c
}

/// negate c (lower/upper bounds are swapped)
pub fn mkNegateCTT(c: CegTermType) -> CegTermType {
    if c == CEG_TT_LOWER {
        return CEG_TT_UPPER;
    } else if c == CEG_TT_UPPER {
        return CEG_TT_LOWER;
    } else if c == CEG_TT_LOWER_STRICT {
        return CEG_TT_UPPER_STRICT;
    } else if c == CEG_TT_UPPER_STRICT {
        return CEG_TT_LOWER_STRICT;
    }
    c
}

/// is c a strict term type?
pub fn isStrictCTT(c: CegTermType) -> bool {
    c == CEG_TT_LOWER_STRICT || c == CEG_TT_UPPER_STRICT
}

/// is c a lower bound?
pub fn isLowerBoundCTT(c: CegTermType) -> bool {
    c == CEG_TT_LOWER || c == CEG_TT_LOWER_STRICT
}

/// is c an upper bound?
pub fn isUpperBoundCTT(c: CegTermType) -> bool {
    c == CEG_TT_UPPER || c == CEG_TT_UPPER_STRICT
}

/// Term Properties
///
/// Stores properties for a variable to solve for in counterexample-guided
/// instantiation.
///
/// For LIA, this includes the coefficient of the variable, and the bound type
/// for the variable.
#[derive(Clone, Debug)]
pub struct TermProperties {
    /// Type for the solution term. For arithmetic this corresponds to bound type
    /// of the constraint that the constraint the term was solved for in.
    pub d_type: CegTermType,
    // for arithmetic
    pub d_coeff: Node,
}

impl Default for TermProperties {
    fn default() -> Self {
        Self::new()
    }
}

impl TermProperties {
    pub fn new() -> Self {
        Self {
            d_type: CEG_TT_EQUAL,
            d_coeff: Node::null(),
        }
    }

    // get cache node
    // we consider terms + TermProperties that are unique up to their cache node
    // (see constructInstantiationInc)
    pub fn getCacheNode(&self) -> Node {
        self.d_coeff.clone()
    }

    // is non-basic
    pub fn isBasic(&self) -> bool {
        self.d_coeff.isNull()
    }

    // get modified term
    pub fn getModifiedTerm(&self, pv: &Node) -> Node {
        if !self.d_coeff.isNull() {
            pv.getNodeManager().mkNode(Kind::MULT, (&self.d_coeff, pv))
        } else {
            pv.clone()
        }
    }

    // compose property, should be such that:
    //   p.getModifiedTerm( this.getModifiedTerm( x ) ) =
    //   this_updated.getModifiedTerm( x )
    pub fn composeProperty(&mut self, p: &TermProperties) {
        if p.d_coeff.isNull() {
            return;
        }
        if self.d_coeff.isNull() {
            self.d_coeff = p.d_coeff.clone();
        } else {
            self.d_coeff = arith::multConstants(&self.d_coeff, &p.d_coeff);
        }
    }
}

/// Solved form
///  This specifies a substitution:
///  { d_props[i].getModifiedTerm(d_vars[i]) -> d_subs[i] | i = 0...|d_vars| }
#[derive(Clone, Debug, Default)]
pub struct SolvedForm {
    // list of variables
    pub d_vars: Vec<Node>,
    // list of terms that they are substituted to
    pub d_subs: Vec<Node>,
    // properties for each variable
    pub d_props: Vec<TermProperties>,
    // the variables that have non-basic information regarding how they are
    // substituted
    //   an example is for linear arithmetic, we store "substitution with
    //   coefficients".
    pub d_non_basic: Vec<Node>,
    // theta values (for LIA, see Section 4 of Reynolds/King/Kuncak FMSD 2017)
    pub d_theta: Vec<Node>,
}

impl SolvedForm {
    // push the substitution pv_prop.getModifiedTerm(pv) -> n
    pub fn push_back(&mut self, pv: &Node, n: &Node, pv_prop: &TermProperties) {
        AssertEqual!(n.getType(None), pv.getType(None));
        self.d_vars.push(pv.clone());
        self.d_subs.push(n.clone());
        self.d_props.push(pv_prop.clone());
        if pv_prop.isBasic() {
            return;
        }
        self.d_non_basic.push(pv.clone());
        // update theta value
        let mut new_theta = self.getTheta();
        if new_theta.isNull() {
            new_theta = pv_prop.d_coeff.clone();
        } else {
            new_theta = arith::multConstants(&new_theta, &pv_prop.d_coeff);
        }
        self.d_theta.push(new_theta);
    }

    // pop the substitution pv_prop.getModifiedTerm(pv) -> n
    pub fn pop_back(&mut self, pv_prop: &TermProperties) {
        self.d_vars.pop();
        self.d_subs.pop();
        self.d_props.pop();
        if pv_prop.isBasic() {
            return;
        }
        self.d_non_basic.pop();
        // update theta value
        self.d_theta.pop();
    }

    // is this solved form empty?
    pub fn empty(&self) -> bool {
        self.d_vars.is_empty()
    }

    // get the current value for theta (for LIA, see Section 4 of
    // Reynolds/King/Kuncak FMSD 2017)
    pub fn getTheta(&self) -> Node {
        match self.d_theta.last() {
            None => Node::null(),
            Some(t) => t.clone(),
        }
    }
}

/// instantiation effort levels
///
/// This effort is used to stratify the construction of
/// instantiations for some theories that may result to
/// using model value instantiations.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum CegInstEffort {
    // uninitialized
    CEG_INST_EFFORT_NONE,
    // standard effort level
    CEG_INST_EFFORT_STANDARD,
    // standard effort level, but we have used model values
    CEG_INST_EFFORT_STANDARD_MV,
    // full effort level
    CEG_INST_EFFORT_FULL,
}
pub use CegInstEffort::*;

impl fmt::Display for CegInstEffort {
    fn fmt(&self, os: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CEG_INST_EFFORT_NONE => write!(os, "?"),
            CEG_INST_EFFORT_STANDARD => write!(os, "STANDARD"),
            CEG_INST_EFFORT_STANDARD_MV => write!(os, "STANDARD_MV"),
            CEG_INST_EFFORT_FULL => write!(os, "FULL"),
        }
    }
}

/// instantiation phase for variables
///
/// This indicates the phase in which we constructed
/// a substitution for individual variables.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CegInstPhase {
    // uninitialized
    CEG_INST_PHASE_NONE,
    // instantiation constructed during traversal of equivalence classes
    CEG_INST_PHASE_EQC,
    // instantiation constructed during solving equalities
    CEG_INST_PHASE_EQUAL,
    // instantiation constructed by looking at theory assertions
    CEG_INST_PHASE_ASSERTION,
    // instantiation constructed by querying model value
    CEG_INST_PHASE_MVALUE,
}
pub use CegInstPhase::*;

impl fmt::Display for CegInstPhase {
    fn fmt(&self, os: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CEG_INST_PHASE_NONE => write!(os, "?"),
            CEG_INST_PHASE_EQC => write!(os, "eqc"),
            CEG_INST_PHASE_EQUAL => write!(os, "eq"),
            CEG_INST_PHASE_ASSERTION => write!(os, "as"),
            CEG_INST_PHASE_MVALUE => write!(os, "mv"),
        }
    }
}

/// The handled status of a sort/term/quantified formula, indicating whether
/// counterexample-guided instantiation handles it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum CegHandledStatus {
    // the sort/term/quantified formula is unhandled by cegqi
    CEG_UNHANDLED,
    // the sort/term/quantified formula is partially handled by cegqi
    CEG_PARTIALLY_HANDLED,
    // the sort/term/quantified formula is handled by cegqi
    CEG_HANDLED,
    // the sort/term/quantified formula is handled by cegqi, regardless of
    // additional factors
    CEG_HANDLED_UNCONDITIONAL,
}
pub use CegHandledStatus::*;

impl fmt::Display for CegHandledStatus {
    fn fmt(&self, os: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CEG_UNHANDLED => write!(os, "unhandled"),
            CEG_PARTIALLY_HANDLED => write!(os, "partially_handled"),
            CEG_HANDLED => write!(os, "handled"),
            CEG_HANDLED_UNCONDITIONAL => write!(os, "handled_unc"),
        }
    }
}
