//! Port of src/proof/proof_step_buffer.{h,cpp}.
//!
//! Speculative proof steps, optional checking and symmetry-aware uniqueness.
//! Tracing is omitted. Getters return snapshots
//! as for proof-node steps, so addSteps may safely read another buffer.

use crate::base::ostream::{StreamOut, ostream};
use crate::expr::node::Node;
use crate::proof::proof::CDProof;
use crate::proof::proof_checker::ProofChecker;
use crate::proof::trust_id::{TrustId, mkTrustId};
use crate::util::hash::HashSet;
use crate::{Assert, DebugUnhandled, ProofRule, stream};
use std::cell::RefCell;
use std::rc::Rc;

#[derive(Clone)]
pub struct ProofStep {
    pub d_rule: ProofRule,
    pub d_children: Vec<Node>,
    pub d_args: Vec<Node>,
}
impl Default for ProofStep {
    fn default() -> Self {
        Self {
            d_rule: ProofRule::UNKNOWN,
            d_children: Vec::new(),
            d_args: Vec::new(),
        }
    }
}
impl ProofStep {
    pub fn new() -> Self {
        Self::default()
    }
    pub fn new_rule(r: ProofRule, children: &[Node], args: &[Node]) -> Self {
        Self {
            d_rule: r,
            d_children: children.to_vec(),
            d_args: args.to_vec(),
        }
    }
}
impl Drop for ProofStep {
    fn drop(&mut self) {
        while self.d_args.pop().is_some() {}
        while self.d_children.pop().is_some() {}
    }
}
impl StreamOut for ProofStep {
    fn stream_out(&self, out: &mut dyn ostream) {
        stream!(out, "(step ", self.d_rule);
        for c in &self.d_children {
            stream!(out, " ", c);
        }
        if !self.d_args.is_empty() {
            stream!(out, " :args");
            for a in &self.d_args {
                stream!(out, " ", a);
            }
        }
        stream!(out, ")");
    }
}

pub struct ProofStepBuffer {
    pub(super) d_autoSym: bool,
    d_checker: Option<Rc<ProofChecker>>,
    d_steps: RefCell<Vec<(Node, ProofStep)>>,
    d_ensureUnique: bool,
    d_allSteps: RefCell<HashSet<Node>>,
}
impl ProofStepBuffer {
    pub fn new(pc: Option<&Rc<ProofChecker>>, ensureUnique: bool, autoSym: bool) -> Self {
        Self {
            d_autoSym: autoSym,
            d_checker: pc.cloned(),
            d_steps: RefCell::default(),
            d_ensureUnique: ensureUnique,
            d_allSteps: RefCell::default(),
        }
    }
    pub fn tryStep(
        &self,
        id: ProofRule,
        children: &[Node],
        args: &[Node],
        expected: &Node,
    ) -> Node {
        self.tryStep_added(&mut false, id, children, args, expected)
    }
    pub fn tryStep_added(
        &self,
        added: &mut bool,
        id: ProofRule,
        children: &[Node],
        args: &[Node],
        expected: &Node,
    ) -> Node {
        let Some(checker) = &self.d_checker else {
            *added = false;
            DebugUnhandled!("ProofStepBuffer: no proof checker");
            return Node::null();
        };
        let res = checker.checkDebug(id, children, args, expected);
        *added = if res.isNull() {
            false
        } else {
            self.addStep(id, children, args, &res)
        };
        res
    }
    pub fn addStep(
        &self,
        id: ProofRule,
        children: &[Node],
        args: &[Node],
        expected: &Node,
    ) -> bool {
        if self.d_ensureUnique {
            if !self.d_allSteps.borrow_mut().insert(expected.clone()) {
                return false;
            }
            if self.d_autoSym {
                let sym = CDProof::getSymmFact(expected);
                if !sym.isNull() {
                    self.d_allSteps.borrow_mut().insert(sym);
                }
            }
        }
        self.d_steps
            .borrow_mut()
            .push((expected.clone(), ProofStep::new_rule(id, children, args)));
        true
    }
    pub fn addTrustedStep(
        &self,
        id: TrustId,
        children: &[Node],
        args: &[Node],
        conc: &Node,
    ) -> bool {
        let mut sargs = vec![mkTrustId(&conc.getNodeManager(), id), conc.clone()];
        sargs.extend_from_slice(args);
        self.addStep(ProofRule::TRUST, children, &sargs, conc)
    }
    pub fn addSteps(&self, psb: &ProofStepBuffer) {
        for (fact, step) in psb.getSteps() {
            self.addStep(step.d_rule, &step.d_children, &step.d_args, &fact);
        }
    }
    pub fn popStep(&self) {
        Assert!(!self.d_steps.borrow().is_empty());
        let last = self.d_steps.borrow().last().map(|(fact, _)| fact.clone());
        if let Some(fact) = last {
            if self.d_ensureUnique {
                self.d_allSteps.borrow_mut().remove(&fact);
                // cvc5 leaves the symmetric fact marked present after pop.
                // See "Popping a proof step leaves its symmetric conclusion in
                // the uniqueness set" in docs/cvc5-changes.md.
                if self.d_autoSym {
                    let sym = CDProof::getSymmFact(&fact);
                    if !sym.isNull() {
                        self.d_allSteps.borrow_mut().remove(&sym);
                    }
                }
            }
            if let Some((fact, step)) = self.d_steps.borrow_mut().pop() {
                drop(step);
                drop(fact);
            }
        }
    }
    pub fn getNumSteps(&self) -> usize {
        self.d_steps.borrow().len()
    }
    pub fn getSteps(&self) -> Vec<(Node, ProofStep)> {
        self.d_steps.borrow().clone()
    }
    pub fn clear(&self) {
        while let Some((fact, step)) = self.d_steps.borrow_mut().pop() {
            drop(step);
            drop(fact);
        }
        self.d_allSteps.borrow_mut().clear();
    }
}

impl Drop for ProofStepBuffer {
    fn drop(&mut self) {
        // The set is declared last in C++; each vector pair then drops its
        // ProofStep before its conclusion, from the back (docs/porting.md).
        self.d_allSteps.get_mut().clear();
        while let Some((fact, step)) = self.d_steps.get_mut().pop() {
            drop(step);
            drop(fact);
        }
    }
}
