//! Port of src/theory/quantifiers/ieval/inst_evaluator.{h,cpp}.
//!
//! Inst evaluator class.
//!
//! The only evaluators made are InstEvaluatorManager's, which neither
//! canonize the bodies of quantified formulas nor track the quantified
//! formulas that are fully assigned. So the parameters `canonize` and
//! `trackAssignedQuant`, and what only they reach, are left out: the term
//! canonizer and its visited map, lookupCanonicalTerm (the identity without
//! canonization), and the overload of push that returns the assigned
//! quantified formulas. They are recorded in docs/cvc5-changes.md, "Code
//! that nothing reaches".
//!
//! The evaluator owns its context, which is dropped after the objects that
//! depend on it, as cvc5 destroys its first member last.

use std::cell::RefCell;
use std::collections::HashSet;
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::context::cdhashmap::CDHashMap;
use crate::context::cdlist::CDList;
use crate::context::context::Context;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::quantifiers::ieval::state::State;
use crate::theory::quantifiers::ieval::term_evaluator::TermEvaluatorMode;
use crate::theory::quantifiers::index_trie::IndexTrie;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::term_database::TermDb;

/// Inst evaluator
/// Incrementally maintains the state of the evaluated form of the quantified
/// formula under a substitution. In other words, substitutions can
/// be added one variable at a time with push, and removed with pop. This
/// class tracks whether the evaluated form of a quantified formula meets
/// a certain criteria based on the term evaluation mode (e.g. is not entailed,
/// is false in model, etc.).
///
/// To use this class, after construction, you must:
/// - Watch quantified formulas.
/// - Push/pop variable assignments.
///
/// The main information that is provided by this class is whether the
/// current variable assignment is feasible, which is based on the evaluation
/// mode.
pub struct InstEvaluator {
    _base: EnvObj,
    /// do generalized learning
    d_genLearning: bool,
    /// The state object
    d_state: State,
    /// Variable mapping
    d_varMap: CDHashMap<Node, Node>,
    /// The list of quantified formulas we are tracking
    d_quantList: CDList<Node>,
    /// The (canonical) variables of the quantified formulas we are tracking
    d_varList: CDList<Node>,
    /// An index trie, if we are using generalized learning
    d_itrie: RefCell<Option<IndexTrie>>,
    /// A context object
    d_context: Rc<Context>,
}

impl InstEvaluator {
    /// Constructor
    /// @param env Reference to the env
    /// @param qs Reference to the quantifiers state
    /// @param tev The evaluation mode for this inst evaluator
    /// @param genLearning If this flag is true, then whenever we discover
    /// that the set of quantified formulas watched by this class is
    /// infeasible, we learn a generalized substitution from the current one
    /// that explains the failure. This is tracked in a data structure, which
    /// is subsequently used for fast lookups for future assignments.
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        tdb: &Weak<TermDb>,
        tev: TermEvaluatorMode,
        genLearning: Option<bool>,
    ) -> Self {
        let d_context = Context::new();
        let ret = Self {
            _base: EnvObj::new(env),
            d_genLearning: genLearning.unwrap_or(false),
            d_state: State::new(env, &d_context, qs, tdb),
            d_varMap: CDHashMap::new(&d_context),
            d_quantList: CDList::new(&d_context, None, None),
            d_varList: CDList::new(&d_context, None, None),
            d_itrie: RefCell::new(None),
            d_context,
        };
        ret.setEvaluatorMode(tev);
        ret
    }

    /// Set that we are watching quantified formula q. This can only be done
    /// if there are no variable assignments yet.
    pub fn watch(&self, q: &Node) {
        Assert!(q.getKind() == Kind::FORALL);
        self.watch_body(q, &Node::from(&q[1]));
    }

    /// Same as above, with possibly preprocessed body.
    pub fn watch_body(&self, q: &Node, body: &Node) {
        Assert!(q.getKind() == Kind::FORALL);
        // must provide all quantified formulas before initializing the state
        Assert!(self.d_context.getLevel() == 0);
        // if we aren't canonizing, we should never add more than one
        // quantified formula
        Assert!(self.d_quantList.size() == 0);
        Assert!(self.d_varList.size() == 0);
        let vars: Vec<Node> = (&q[0]).into_iter().map(Node::from).collect();
        self.d_quantList.push_back(q);
        for v in &vars {
            self.d_varList.push_back(v);
        }
        self.d_state.watch(&self.d_context, q, &vars, body);
    }

    /// Set that we are considering instantiations v -> s.
    /// Return false if all quantified formulas watched by this class are
    /// infeasible.
    pub fn push(&self, v: &TNode, s: &TNode) -> bool {
        self.pushInternal(v, s)
    }

    /// pop the last (successful) push
    pub fn pop(&self) {
        self.d_context.pop();
    }

    /// Reset all variable assignments.
    /// If isSoft is true, this saves the state initialization of ground
    /// terms, the learned failures, and the watched quantifier information.
    /// If isSoft is false, this saves the watched quantifier information
    /// only.
    pub fn resetAll(&self, isSoft: Option<bool>) {
        if !self.d_state.hasInitialized() {
            // not necessary to reset if we have not initialized
            return;
        }
        // pop to level one if soft, zero if not soft
        Assert!(self.d_context.getLevel() >= 1);
        self.d_context
            .popto(if isSoft.unwrap_or(true) { 1 } else { 0 });
    }

    /// Get current instantiation for quantified formula q.
    pub fn getInstantiationFor(&self, q: &Node) -> Vec<Node> {
        let mut inst: Vec<Node> = Vec::new();
        for v in &q[0] {
            let v = Node::from(v);
            match self.d_varMap.find(&v) {
                Some(r) => inst.push(r.get().clone()),
                None => inst.push(v),
            }
        }
        inst
    }

    /// Is feasible, return true if at least one watched quantified formula is
    /// feasible.
    /// A quantified formula is feasible if it has not failed the criteria
    /// specified by the evaluation mode. For example, if this class was
    /// initialized with tev NO_ENTAIL, then the quantified formula is
    /// infeasible if all extensions of the current variable assignment
    /// lead to instantiations that are entailed by the ground context.
    pub fn isFeasible(&self) -> bool {
        !self.d_state.isFinished()
    }

    /// Set evaluator mode.
    fn setEvaluatorMode(&self, tev: TermEvaluatorMode) {
        Assert!(self.d_context.getLevel() == 0);
        self.d_state.setEvaluatorMode(tev);
    }

    /// Initialize the state, return false if we are infeasible.
    fn initialize(&self) -> bool {
        // We ensure initialized before we push, since it is context
        // independent. This does the initial evaluations of (ground) subterms
        // in quantified formulas.
        if self.d_state.hasInitialized() {
            return !self.d_state.isFinished();
        }
        // Always push an outermost context here. This is because the
        // initialization of ground terms depends on the (SAT) context.
        self.d_context.push();
        // clear what we have learned
        if self.d_genLearning {
            *self.d_itrie.borrow_mut() = Some(IndexTrie::new(None));
        }
        if !self.d_state.initialize() {
            self.learnFailure();
            return false;
        }
        Assert!(self.d_state.hasInitialized());
        true
    }

    /// Push internal, helper for push methods above
    fn pushInternal(&self, v: &TNode, s: &TNode) -> bool {
        // initialize if not done so already
        if !self.initialize() {
            return false;
        }
        // push the context
        self.d_context.push();
        // evaluate the term
        let r = self.d_state.evaluate(s);
        // store the variable mapping
        self.d_varMap.index(&Node::from(v)).set(&r);
        // if we are generalizing failures, check if there is a learned failure
        if self.checkLearnedFailure() {
            self.d_context.pop();
            return false;
        }
        // note that the first assigned variable will force an initialization
        // of the state
        if !self.d_state.assignVar(v, &r) {
            self.learnFailure();
            self.d_context.pop();
            return false;
        }
        true
    }

    /// Learn failure, called immediately after the state is finished. Adds
    /// the current assignment to the database.
    fn learnFailure(&self) {
        if !self.d_genLearning {
            return;
        }
        let mut processed: HashSet<Node> = HashSet::new();
        for q in self.d_quantList.begin() {
            self.d_state.getFailureExp(&q, &mut processed);
        }
        let cterms = self.getCurrentTerms();
        let mask: Vec<bool> = self
            .d_varList
            .begin()
            .map(|v| processed.contains(&*v))
            .collect();
        let mut itrie = self.d_itrie.borrow_mut();
        Assert!(itrie.is_some());
        if let Some(itrie) = itrie.as_mut() {
            itrie.add(&mask, &cterms);
        }
    }

    /// Check if there is currently a learned failure for the current
    /// assignment.
    fn checkLearnedFailure(&self) -> bool {
        if !self.d_genLearning {
            return false;
        }
        // see if the current terms exist
        let cterms = self.getCurrentTerms();
        let itrie = self.d_itrie.borrow();
        Assert!(itrie.is_some());
        let mut nonBlankLength = 0;
        itrie
            .as_ref()
            .is_some_and(|t| t.find(&cterms, &mut nonBlankLength))
    }

    /// Get the current list of assigned terms, based on the ordering in
    /// d_varList.
    fn getCurrentTerms(&self) -> Vec<Node> {
        self.d_varList
            .begin()
            .map(|v| {
                // unassigned is null
                self.d_varMap
                    .find(&v)
                    .map(|r| r.get().clone())
                    .unwrap_or_else(Node::null)
            })
            .collect()
    }
}
