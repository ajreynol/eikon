//! Port of src/theory/quantifiers/ieval/quant_info.{h,cpp}.
//!
//! Information for a quantified formula in the instantiation evaluator.
//!
//! The count of unassigned variables (d_unassignedVars,
//! getNumUnassignedVars, decrementUnassignedVar) is left out: it is read only
//! when an evaluator tracks the quantified formulas that are fully assigned,
//! which no evaluator does (inst_evaluator.rs). toStringDebug, which only
//! tracing calls, is left out too. `initialize` is called before the info is
//! shared, so it takes `&mut self`.

use std::collections::{BTreeMap, HashSet};

use crate::Assert;
use crate::context::cdo::CDO;
use crate::context::context::Context;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};

/// Stores all static information for a quantified formula. Also maintains
/// context-dependent state information for the quantified formula when using
/// the instantiation evaluator.
pub struct QuantInfo {
    //------------------- static
    /// The quantified formula
    d_quant: Node,
    /// The body of the quantified formula, which is provided in initialize.
    d_body: Node,
    /// The match terms mapped to their requirements. A requirement for p is a
    /// Boolean, indicating what value the term must be for the body of the
    /// quantified formula to be a conflict. Having the opposite value of
    /// the requirement implies the instance is redundant.
    d_req: BTreeMap<TNode, bool>,
    //------------------- within search
    /// is alive, false if we know it is not possible to construct a
    /// propagating instance for this quantified formula
    d_isActive: CDO<bool>,
    /// False if a constraint was not entailed; a fully assigned quantified
    /// formula with this flag set to flag corresponds to one with a
    /// propagating instance.
    d_maybeConflict: CDO<bool>,
    /// The failure constraint
    d_failReq: CDO<Node>,
}

impl QuantInfo {
    pub fn new(c: &Context) -> Self {
        Self {
            d_quant: Node::null(),
            d_body: Node::null(),
            d_req: BTreeMap::new(),
            d_isActive: CDO::new(c, Some(&true)),
            d_maybeConflict: CDO::new(c, Some(&true)),
            d_failReq: CDO::new(c, None),
        }
    }

    /// Initialize, called once.
    /// @param q The quantified formula
    /// @param body The form of the body of q we are considering. This formula
    /// may be different from the body of q (i.e. q[1]) if we are canonizing
    /// formula bodies.
    pub fn initialize(&mut self, q: &TNode, body: &Node) {
        Assert!(q.getKind() == Kind::FORALL);
        self.d_quant = Node::from(q);

        // canonize the body of the quantified formula
        self.d_body = body.clone();

        // compute matching requirements
        let mut processed: HashSet<TNode> = HashSet::new();
        let mut visit: Vec<TNode> = vec![TNode::from(&self.d_body)];
        while let Some(cur) = visit.pop() {
            if processed.insert(cur.clone()) {
                // process the match requirement for (disjunct) cur
                self.computeMatchReq(cur, &mut visit);
            }
        }
    }

    //-------------------------- static information
    /// Get the constraints, which maps (Boolean) pattern terms to a flag
    /// corresponding to the required value for making the quantified formula
    /// have a propagating instance. For details on the range of constraints,
    /// see d_req.
    pub fn getConstraints(&self) -> &BTreeMap<TNode, bool> {
        &self.d_req
    }

    //-------------------------- queries local to round
    /// Is active? True if the current substitution for this quantified
    /// formula does not generate an redundant instance.
    pub fn isActive(&self) -> bool {
        *self.d_isActive.get()
    }

    /// set active
    pub fn setActive(&self, val: bool) {
        self.d_isActive.set(&val);
    }

    /// Is maybe conflict? True if it may be possible to generate a conflicting
    /// instance for this quantified formula for the current substitution.
    pub fn isMaybeConflict(&self) -> bool {
        *self.d_maybeConflict.get()
    }

    /// Set no conflict
    pub fn setNoConflict(&self) {
        self.d_maybeConflict.set(&false);
    }

    /// Get the failure constraint. This is a term in the domain of d_req
    /// that was the reason why this quantified formula is inactive.
    pub fn getFailureConstraint(&self) -> Node {
        self.d_failReq.get().clone()
    }

    /// Set the failure constraint
    pub fn setFailureConstraint(&self, c: &TNode) {
        self.d_failReq.set(&Node::from(c));
    }

    //-------------------------- utilities
    /// Do we traverse this node when considering evaluation?
    pub fn isTraverseTerm(n: &TNode) -> bool {
        !n.isClosure()
    }

    /// Process matching requirement for subterm cur which is a disjunct in the
    /// quantified formula of this class.
    fn computeMatchReq(&mut self, mut cur: TNode, visit: &mut Vec<TNode>) {
        Assert!(cur.getType(None).isBoolean());
        let mut pol = true;
        let mut k = cur.getKind();
        Assert!(k != Kind::IMPLIES);
        if k == Kind::OR {
            // decompose OR
            visit.extend((&cur).into_iter().cloned());
            return;
        } else if k == Kind::NOT {
            pol = false;
            cur = cur[0].clone();
            k = cur.getKind();
            // double negations should already be eliminated
            Assert!(k != Kind::NOT);
            // should be NNF
            Assert!(k != Kind::AND);
        }
        let _ = k;
        // required to falsify
        self.d_req.insert(cur, !pol);
    }
}
