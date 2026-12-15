//! Port of src/theory/quantifiers/ieval/pattern_term_info.{h,cpp}.
//!
//! Pattern term info.
//!
//! The term a pattern is equal to and the child that explains it are kept as
//! `Node`s where cvc5 keeps `TNode`s (term_evaluator.rs). `initialize` is
//! called before the info is shared, so it takes `&mut self`.

use std::rc::Rc;

use crate::Assert;
use crate::context::cdlist::CDList;
use crate::context::cdo::CDO;
use crate::context::context::Context;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm::hasFreeVar;
use crate::theory::quantifiers::ieval::state::State;
use crate::theory::quantifiers::ieval::term_evaluator::TermEvaluator;

/// Information for a pattern term in the instantiation evaluator. This
/// tracks what term the pattern is currently entailed to be equal to,
/// and the child (if any) that explains why it is.
pub struct PatTermInfo {
    /// This pattern term.
    pub d_pattern: Node,
    //---------------------- during search
    /// The ground term we are currently equal to, if any. This may also be
    /// the none node.
    pub d_eq: CDO<Node>,
    /// The number of unassigned children.
    pub d_numUnassigned: CDO<usize>,
    /// The list of pattern terms that are the parent of this. For pattern p,
    /// this is either:
    /// (1) A term of the form f( ... p ... ), where f may be a Boolean
    /// connective.
    /// (2) A quantified formula Q whose body has p as a disjunct.
    pub d_parentNotify: CDList<Node>,
    /// The child that caused us to evaluate, which is used for tracking
    /// explanations. If this is null and d_eq is non-null, then we assume
    /// that all children were required for evaluation.
    /// Note that a more advanced implementation could track a subset of
    /// children used for evaluation, which we don't consider here. Instead,
    /// for simplicity, we only consider cases where a single child forced the
    /// evaluation.
    pub d_evalExpChild: CDO<Node>,
}

impl PatTermInfo {
    pub fn new(c: &Context) -> Self {
        Self {
            d_pattern: Node::null(),
            d_eq: CDO::new(c, None),
            d_numUnassigned: CDO::new(c, Some(&0)),
            d_parentNotify: CDList::new(c, None, None),
            d_evalExpChild: CDO::new(c, None),
        }
    }

    /// initialize
    pub fn initialize(&mut self, pattern: &TNode) {
        Assert!(!pattern.isNull());
        self.d_pattern = Node::from(pattern);
    }

    /// Is active, return false if d_eq has been set to a ground term, possibly
    /// the "none" term (indicating that this pattern is not entailed to be
    /// equal to any known ground term).
    pub fn isActive(&self) -> bool {
        self.d_eq.get().isNull()
    }

    /// Notify that child was assigned value val, set d_eq if possible.
    /// Return true if we set eq during this call.
    /// This call is not responsible for notifying parents.
    pub fn notifyChild(
        &self,
        s: &State,
        child: &TNode,
        val: &TNode,
        tec: &Rc<dyn TermEvaluator>,
    ) -> bool {
        Assert!(!val.isNull());
        Assert!(!hasFreeVar(val));
        if !self.d_eq.get().isNull() {
            // already set
            return false;
        }
        // ============================ handle short circuiting
        // maybe remember the child for explanations
        let mut exp = Node::null();
        let eq = tec.partialEvaluateChild(s, &self.d_pattern, child, val, &mut exp);
        let set = !eq.isNull();
        self.d_eq.set(&eq);
        if set {
            self.d_evalExpChild.set(&exp);
            return true;
        }

        // ============================ decrement number of unassigned children
        let numUnassigned = *self.d_numUnassigned.get();
        Assert!(numUnassigned > 0);
        self.d_numUnassigned.set(&(numUnassigned - 1));
        if numUnassigned - 1 > 0 {
            // not ready to evaluate
            return false;
        }

        // ============================ if fully evaluated, get values
        let mut childValues: Vec<TNode> = Vec::new();
        for pc in &*self.d_pattern {
            let pcv = s.getValue(pc);
            Assert!(!pcv.isNull());
            childValues.push(TNode::from(&pcv));
        }
        // call the evaluator
        let eq = tec.evaluate(s, &self.d_pattern, &childValues);
        Assert!(!eq.isNull());
        self.d_eq.set(&eq);
        true
    }
}
