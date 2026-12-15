//! Port of src/theory/quantifiers/inst_match.{h,cpp}.
//!
//! Inst match class.
//!
//! eikon: the state and the term registry, which the quantifiers theory
//! owns, are `Weak`s, and so is the instantiation evaluator, which the term
//! registry's evaluator manager owns. `toStream` is `Display`, and the
//! overload of `get` that returns the values is `get_all`. `debugPrint` only
//! traces, and is left out.

use std::fmt;
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::base::pointer::Pointer;
use crate::expr::node::{Node, TNode};
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::quantifiers::ieval::inst_evaluator::InstEvaluator;
use crate::theory::quantifiers::ieval::term_evaluator::TermEvaluatorMode;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::theory_state::TheoryState;

/// Inst match
/// This is the basic class specifying an instantiation. Its domain size (the
/// size of d_vals) is the number of bound variables of the quantified formula
/// that is passed to its constructor.
/// The values of d_vals may be null, which indicate that the field has
/// yet to be initialized.
pub struct InstMatch {
    #[allow(dead_code)]
    base: EnvObj,
    /// Reference to the state
    d_qs: Weak<QuantifiersState>,
    /// Reference to the term registry
    d_tr: Weak<TermRegistry>,
    /// Ground terms for each variable of the quantified formula, in order.
    /// Null nodes indicate the variable has not been set.
    d_vals: Vec<Node>,
    /// The quantified formula
    d_quant: Node,
    /// The instantiation evaluator
    d_ieval: Option<Weak<InstEvaluator>>,
}

impl InstMatch {
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        tr: &Weak<TermRegistry>,
        q: &TNode,
    ) -> Self {
        // resize must initialize with null nodes
        let d_vals = vec![Node::null(); q[0].getNumChildren()];
        Assert!(!d_vals.is_empty());
        Self {
            base: EnvObj::new(env),
            d_qs: qs.clone(),
            d_tr: tr.clone(),
            d_vals,
            d_quant: Node::from(q),
            d_ieval: None,
        }
    }

    fn ieval(&self) -> Option<Rc<InstEvaluator>> {
        self.d_ieval.as_ref().map(|ie| ie.get())
    }

    /// Set evaluator mode. This can be modified if there are no variable
    /// assignments.
    pub fn setEvaluatorMode(&mut self, tev: TermEvaluatorMode) {
        // should only do this if we are empty
        Assert!(self.empty());
        // get the instantiation evaluator and reset it
        let ieval = self.d_tr.get().getEvaluator(&self.d_quant, tev);
        self.d_ieval = ieval.as_ref().map(Rc::downgrade);
        if let Some(ieval) = ieval {
            ieval.resetAll(None);
        }
    }

    /// is this complete, i.e. are all fields non-null?
    pub fn isComplete(&self) -> bool {
        self.d_vals.iter().all(|v| !v.isNull())
    }

    /// is this empty, i.e. are all fields the null node?
    pub fn empty(&self) -> bool {
        self.d_vals.iter().all(|v| v.isNull())
    }

    /// Clear the instantiation, i.e. set all fields to the null node.
    /// Note that this does not clear information regarding the instantiation
    /// evaluator, e.g. its evaluation mode and watched information.
    pub fn resetAll(&mut self) {
        for v in &mut self.d_vals {
            *v = Node::null();
        }
        // clear information from the evaluator
        if let Some(ieval) = self.ieval() {
            ieval.resetAll(None);
        }
    }

    /// get the i^th term in the instantiation
    pub fn get(&self, i: usize) -> Node {
        Assert!(i < self.d_vals.len());
        self.d_vals[i].clone()
    }

    /// set the i^th term in the instantiation to n
    ///
    /// If the d_vals[i] is not null, then this return true iff it is equal to
    /// n based on the quantifiers state.
    ///
    /// If the d_vals[i] is null, then this sets d_vals[i] to n, and pushes a
    /// context scope in the inst evaluator (if used).
    pub fn set(&mut self, i: usize, n: &TNode) -> bool {
        Assert!(i < self.d_vals.len());
        let qs = self.d_qs.get();
        if !self.d_vals[i].isNull() {
            // if they are equal, we do nothing
            return qs.areEqual(&TNode::from(&self.d_vals[i]), n);
        }
        if let Some(ieval) = self.ieval() {
            // if applicable, check if the instantiation evaluator is ok
            if !ieval.push(&self.d_quant[0][i], n) {
                return false;
            }
            // The above checks may also have triggered a conflict due to term
            // indexing, we fail in this case as well.
            if qs.isInConflict() {
                return false;
            }
        }
        // otherwise, we update the value
        self.d_vals[i] = Node::from(n);
        true
    }

    /// Resets index i, which sets d_vals[i] to null, and pops a context scope in
    /// the inst evaluator (if used).
    pub fn reset(&mut self, i: usize) {
        Assert!(!self.d_vals[i].isNull());
        if let Some(ieval) = self.ieval() {
            ieval.pop();
        }
        self.d_vals[i] = Node::null();
    }

    /// Get the values
    pub fn get_all(&self) -> &Vec<Node> {
        &self.d_vals
    }
}

impl fmt::Display for InstMatch {
    /// to stream
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out, "INST_MATCH( ")?;
        let mut printed = false;
        for (i, v) in self.d_vals.iter().enumerate() {
            if !v.isNull() {
                if printed {
                    write!(out, ", ")?;
                }
                write!(out, "{} -> {}", i, v.toString())?;
                printed = true;
            }
        }
        write!(out, " )")
    }
}
