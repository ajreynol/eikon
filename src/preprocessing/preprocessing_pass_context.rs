//! Port of src/preprocessing/preprocessing_pass_context.{h,cpp}.
//!
//! Preprocessing pass context for passes.
//!
//! eikon: `printSubstitution`, which cvc5 declares and never defines or
//! calls, is left out (docs/cvc5-changes.md, "Code that nothing reaches").
//! The theory engine, prop engine and circuit propagator, which cvc5's
//! context points to without owning, are `Weak`s.

use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::context::cdhashset::CDHashSet;
use crate::expr::node_algorithm::getSymbols_visited;
use crate::preprocessing::learned_literal_manager::LearnedLiteralManager;
use crate::proof::proof_generator::ProofGenerator;
use crate::prop::prop_engine::PropEngine;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::booleans::circuit_propagator::CircuitPropagator;
use crate::theory::theory_engine::TheoryEngine;
use crate::theory::trust_substitutions::TrustSubstitutionMap;
use crate::util::hash::HashSet;
use crate::util::resource_manager::Resource;
use crate::{Node, ProofRule, TNode};

pub struct PreprocessingPassContext {
    base: EnvObj,
    /// Pointer to the theory engine associated with this context.
    d_theoryEngine: Weak<TheoryEngine>,
    /// Pointer to the prop engine associated with this context.
    d_propEngine: Weak<PropEngine>,
    /// Instance of the circuit propagator
    d_circuitPropagator: Weak<CircuitPropagator>,
    /// The learned literal manager
    d_llm: LearnedLiteralManager,
    /// The (user-context-dependent) set of symbols that occur in at least one
    /// assertion in the current user context.
    d_symsInAssertions: CDHashSet<Node>,
}

impl PreprocessingPassContext {
    /// Constructor.
    pub fn new(
        env: &Rc<Env>,
        te: &Rc<TheoryEngine>,
        pe: &Rc<PropEngine>,
        circuitPropagator: &Rc<CircuitPropagator>,
    ) -> Self {
        let base = EnvObj::new(env);
        let d_symsInAssertions = CDHashSet::new(&base.userContext());
        Self {
            base,
            d_theoryEngine: Rc::downgrade(te),
            d_propEngine: Rc::downgrade(pe),
            d_circuitPropagator: Rc::downgrade(circuitPropagator),
            d_llm: LearnedLiteralManager::new(env),
            d_symsInAssertions,
        }
    }

    /// Get the associated Environment.
    pub fn getEnv(&self) -> Rc<Env> {
        self.base.env()
    }

    /// Get the associated TheoryEngine.
    pub fn getTheoryEngine(&self) -> Rc<TheoryEngine> {
        self.d_theoryEngine.get()
    }

    /// Get the associated Propengine.
    pub fn getPropEngine(&self) -> Rc<PropEngine> {
        self.d_propEngine.get()
    }

    /// Get the associated circuit propagator.
    pub fn getCircuitPropagator(&self) -> Rc<CircuitPropagator> {
        self.d_circuitPropagator.get()
    }

    /// Get the (user-context-dependent) set of symbols that occur in at least
    /// one assertion in the current user context.
    pub fn getSymsInAssertions(&self) -> &CDHashSet<Node> {
        &self.d_symsInAssertions
    }

    /// Spend resource in the resource manager of the associated Env.
    pub fn spendResource(&self, r: Resource) {
        self.base.env().getResourceManager().spendResource(r);
    }

    /// Get a reference to the top-level substitution map. Note that all
    /// substitutions added to this map should use the addSubstitution methods
    /// below for the purposes of proper debugging information.
    pub fn getTopLevelSubstitutions(&self) -> Rc<TrustSubstitutionMap> {
        self.base.env().getTopLevelSubstitutions()
    }

    /// Record symbols in assertions
    ///
    /// This method is called when a set of assertions is finalized. It adds
    /// the symbols to d_symsInAssertions that occur in assertions.
    pub fn recordSymbolsInAssertions(&self, assertions: &[Node]) {
        let mut visited: HashSet<TNode> = HashSet::default();
        let mut syms: HashSet<Node> = HashSet::default();
        for cn in assertions {
            getSymbols_visited(&TNode::from(cn), &mut syms, &mut visited);
        }
        for s in &syms {
            self.d_symsInAssertions.insert(s);
        }
    }

    /// Notify learned literal. This method is called when a literal is
    /// entailed by the current set of assertions.
    ///
    /// It should be rewritten, and such that top level substitutions have
    /// been applied to it.
    pub fn notifyLearnedLiteral(&self, lit: &TNode) {
        self.d_llm.notifyLearnedLiteral(lit);
    }

    /// Get the learned literals
    pub fn getLearnedLiterals(&self) -> Vec<Node> {
        self.d_llm.getLearnedLiterals()
    }

    /// Add substitution to the top-level substitutions, which also as a
    /// consequence is used by the theory model.
    /// @param lhs The node replaced by node 'rhs'
    /// @param rhs The node to substitute node 'lhs'
    /// @param pg The proof generator that can provide a proof of lhs == rhs.
    pub fn addSubstitution(&self, lhs: &Node, rhs: &Node, pg: Option<&Rc<dyn ProofGenerator>>) {
        self.getPropEngine().notifyTopLevelSubstitution(lhs, rhs);
        self.base.env().getTopLevelSubstitutions().addSubstitution(
            &TNode::from(lhs),
            &TNode::from(rhs),
            pg,
        );
    }

    /// Same as above, with proof id
    pub fn addSubstitution_rule(&self, lhs: &Node, rhs: &Node, id: ProofRule, args: &[Node]) {
        self.getPropEngine().notifyTopLevelSubstitution(lhs, rhs);
        self.base
            .env()
            .getTopLevelSubstitutions()
            .addSubstitution_rule(&TNode::from(lhs), &TNode::from(rhs), id, &[], args);
    }

    /// Add top level substitutions for a substitution map
    pub fn addSubstitutions(&self, tm: &TrustSubstitutionMap) {
        let subs = tm.get().getSubstitutions();
        let pe = self.getPropEngine();
        for (first, second) in &subs {
            pe.notifyTopLevelSubstitution(first, second);
        }
        self.base
            .env()
            .getTopLevelSubstitutions()
            .addSubstitutions(tm);
    }
}
