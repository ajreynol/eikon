//! Port of src/smt/preprocessor.{h,cpp}.
//!
//! The preprocessor of the SMT engine.
//!
//! eikon: the preprocess proof generator, which cvc5's preprocessor points
//! to without owning, is a `Weak`. The circuit propagator and the
//! preprocessing pass context, which the passes point to, are `Rc`s.

use std::cell::RefCell;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::context::cdo::CDO;
use crate::expr::node::Node;
use crate::preprocessing::assertion_pipeline::AssertionPipeline;
use crate::preprocessing::preprocessing_pass_context::PreprocessingPassContext;
use crate::proof::proof_generator::ProofGenerator;
use crate::prop::prop_engine::PropEngine;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::preprocess_proof_generator::PreprocessProofGenerator;
use crate::smt::process_assertions::ProcessAssertions;
use crate::smt::solver_engine_stats::SolverEngineStatistics;
use crate::theory::booleans::circuit_propagator::CircuitPropagator;
use crate::theory::theory_engine::TheoryEngine;

/// The preprocessor module of an SMT engine.
///
/// This class is responsible for:
/// (1) preprocessing the set of assertions from input before they are sent to
/// the SMT solver,
/// (2) implementing methods for expanding and simplifying formulas. The
/// latter takes into account the substitutions inferred by this class.
pub struct Preprocessor {
    base: EnvObj,
    /// Pointer to the preprocess proof generator.
    d_pppg: RefCell<Option<Weak<PreprocessProofGenerator>>>,
    /// A circuit propagator for non-clausal propositional deduction.
    d_propagator: Rc<CircuitPropagator>,
    /// User-context-dependent flag of whether any assertions have been
    /// processed.
    d_assertionsProcessed: CDO<bool>,
    /// The preprocessing pass context
    d_ppContext: RefCell<Option<Rc<PreprocessingPassContext>>>,
    /// Process assertions module, responsible for implementing the
    /// preprocessing passes.
    d_processor: ProcessAssertions,
}

impl Preprocessor {
    pub fn new(env: &Rc<Env>, stats: &Rc<SolverEngineStatistics>) -> Self {
        let base = EnvObj::new(env);
        let d_assertionsProcessed = CDO::new(&base.userContext(), Some(&false));
        Self {
            base,
            d_pppg: RefCell::new(None),
            d_propagator: Rc::new(CircuitPropagator::new(env, Some(true), Some(true))),
            d_assertionsProcessed,
            d_ppContext: RefCell::new(None),
            d_processor: ProcessAssertions::new(env, stats),
        }
    }

    /// Finish initialization
    pub fn finishInit(
        &self,
        te: &Rc<TheoryEngine>,
        pe: &Rc<PropEngine>,
        pppg: Option<&Rc<PreprocessProofGenerator>>,
    ) {
        // set up the preprocess proof generator, if necessary
        if self.d_pppg.borrow().is_none() {
            if let Some(pppg) = pppg {
                *self.d_pppg.borrow_mut() = Some(Rc::downgrade(pppg));
                let pg: Rc<dyn ProofGenerator> = pppg.clone();
                self.d_propagator
                    .enableProofs(&self.base.userContext(), Some(&pg));
            }
        }

        let ppContext = Rc::new(PreprocessingPassContext::new(
            &self.base.env(),
            te,
            pe,
            &self.d_propagator,
        ));
        *self.d_ppContext.borrow_mut() = Some(ppContext.clone());

        // initialize the preprocessing passes
        self.d_processor.finishInit(&ppContext);
    }

    /// Process the assertions that have been asserted in argument as. Returns
    /// true if no conflict was discovered while preprocessing them.
    ///
    /// @param ap The assertions to preprocess
    pub fn process(&self, ap: &mut AssertionPipeline) -> bool {
        if ap.size() == 0 {
            // nothing to do
            return true;
        }
        let incrementalSolving = self.base.options().borrow().base().incrementalSolving;
        if *self.d_assertionsProcessed.get() && incrementalSolving {
            // TODO(b/1255): Substitutions in incremental mode should be
            // managed with a proper data structure.
            ap.enableStoreSubstsInAsserts();
        } else {
            ap.disableStoreSubstsInAsserts();
        }

        // process the assertions, return true if no conflict is discovered
        let noConflict = self.d_processor.apply(ap);

        // now, post-process the assertions

        // if incremental, compute which variables are assigned
        if incrementalSolving {
            self.ppContext().recordSymbolsInAssertions(ap.r#ref());
        }

        // mark that we've processed assertions
        self.d_assertionsProcessed.set(&true);

        noConflict
    }

    /// Clear learned literals from the Boolean propagator.
    pub fn clearLearnedLiterals(&self) {
        self.d_propagator.getLearnedLiterals().borrow_mut().clear();
    }

    /// Get learned literals
    pub fn getLearnedLiterals(&self) -> Vec<Node> {
        match &*self.d_ppContext.borrow() {
            None => Vec::new(),
            Some(ppContext) => ppContext.getLearnedLiterals(),
        }
    }

    /// Cleanup, which deletes the processing passes owned by this module.
    /// This is required to be done explicitly so that passes are deleted
    /// before the objects they refer to in the SolverEngine destructor.
    pub fn cleanup(&self) {
        self.d_processor.cleanup();
    }

    /// Apply top-level substitutions and eliminate abstract values in a term
    /// or formula n.  No other simplification or normalization is done.
    ///
    /// @param n The node to subsitute
    /// @return The term after substitution.
    pub fn applySubstitutions(&self, node: &Node) -> Node {
        self.base.env().getTopLevelSubstitutions().apply(node, None)
    }

    /// Same as above, for a list of assertions, updating in place
    pub fn applySubstitutions_vec(&self, ns: &mut [Node]) {
        for n in ns.iter_mut() {
            *n = self.applySubstitutions(n);
        }
    }

    /// Get the preprocess proof generator
    pub fn getPreprocessProofGenerator(&self) -> Option<Rc<PreprocessProofGenerator>> {
        self.d_pppg.borrow().as_ref().map(|p| p.get())
    }

    /// The preprocessing pass context, which finishInit must have made.
    fn ppContext(&self) -> Rc<PreprocessingPassContext> {
        self.d_ppContext
            .borrow()
            .clone()
            .expect("Preprocessor::finishInit was called")
    }
}
