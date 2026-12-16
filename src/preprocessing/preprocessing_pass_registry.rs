//! Port of src/preprocessing/preprocessing_pass_registry.{h,cpp}.
//!
//! The preprocessing pass registry
//!
//! This file defines the classes PreprocessingPassRegistry, which keeps track
//! of the available preprocessing passes.
//!
//! eikon: a pass is registered here once it is ported; until then,
//! `ProcessAssertions::applyPass` on its name is `Unimplemented!`. Not yet
//! ported: normalize. synth-rr, whose `getGrammarsFrom` `find-synth` uses,
//! is registered as in cvc5, which never applies it.
//!
//! Left out, as safe mode never applies them (docs/porting.md, "Safe mode
//! decides the scope"; src/smt/process_assertions.rs lists the option that
//! keeps each off): bool-to-bv, bv-gauss, bv-intro-pow2, bv-to-bool,
//! bv-to-int, distinct-elim, ext-rew-pre, foreign-theory-rewrite,
//! fun-def-fmf, global-negate, int-to-bv, ite-removal, ite-simp,
//! learned-rewrite, miplib-trick, nl-ext-purify, pseudo-boolean-processor,
//! sort-inference, strings-eager-pp and sygus-infer; and with the theories
//! and logics safe mode disables, ff-bitsum, ff-disjunctive-bit, ho-elim and
//! sep-skolem-emp. cvc5's `callCtor<T>` is a closure for each pass.

use std::rc::Rc;

use crate::preprocessing::passes::ackermann::Ackermann;
use crate::preprocessing::passes::apply_substs::ApplySubsts;
use crate::preprocessing::passes::bv_eager_atoms::BvEagerAtoms;
use crate::preprocessing::passes::non_clausal_simp::NonClausalSimp;
use crate::preprocessing::passes::quantifiers_preprocess::QuantifiersPreprocess;
use crate::preprocessing::passes::real_to_int::RealToInt;
use crate::preprocessing::passes::rewrite::Rewrite;
use crate::preprocessing::passes::static_learning::StaticLearning;
use crate::preprocessing::passes::static_rewrite::StaticRewrite;
use crate::preprocessing::passes::synth_rew_rules::SynthRewRulesPass;
use crate::preprocessing::passes::theory_preprocess::TheoryPreprocess;
use crate::preprocessing::passes::unconstrained_simplifier::UnconstrainedSimplifier;
use crate::preprocessing::preprocessing_pass::PreprocessingPass;
use crate::preprocessing::preprocessing_pass_context::PreprocessingPassContext;
use crate::util::hash::HashMap;
use crate::{AlwaysAssert, Assert};

/// A function that creates an instance of a pass given a preprocessing pass
/// context.
type PassCtor = fn(&Rc<PreprocessingPassContext>) -> Box<dyn PreprocessingPass>;

/// The PreprocessingPassRegistry keeps track of the available preprocessing
/// passes and how to create instances of those passes. This class is intended
/// to be used as a singleton and can be shared between threads (assuming that
/// the memory allocator is thread-safe) as well as different solver instances.
pub struct PreprocessingPassRegistry {
    /// Map of available preprocessing passes, mapping from preprocessing pass
    /// name to a function that constructs a corresponding instance.
    d_ppInfo: HashMap<String, PassCtor>,
}

thread_local! {
    static ppReg: Rc<PreprocessingPassRegistry> = Rc::new(PreprocessingPassRegistry::new());
}

impl PreprocessingPassRegistry {
    /// Gets the single instance of this class.
    pub fn getInstance() -> Rc<PreprocessingPassRegistry> {
        ppReg.with(Rc::clone)
    }

    /// Registers a pass. Do not call this directly, use the `RegisterPass`
    /// class instead.
    ///
    /// @param name The name of the preprocessing pass to register
    /// @param ctor A function that creates an instance of the pass given a
    ///             preprocessing pass context
    fn registerPassInfo(&mut self, name: &str, ctor: PassCtor) {
        AlwaysAssert!(!self.d_ppInfo.contains_key(name));
        self.d_ppInfo.insert(name.to_owned(), ctor);
    }

    /// Creates an instance of a pass.
    ///
    /// @param ppCtx The preprocessing pass context to pass to the
    ///              preprocessing pass constructor
    /// @param name The name of the pass to create an instance of
    pub fn createPass(
        &self,
        ppCtx: &Rc<PreprocessingPassContext>,
        name: &str,
    ) -> Box<dyn PreprocessingPass> {
        Assert!(self.d_ppInfo.contains_key(name));
        (self.d_ppInfo[name])(ppCtx)
    }

    /// Returns a sorted list of available preprocessing passes.
    pub fn getAvailablePasses(&self) -> Vec<String> {
        let mut passes: Vec<String> = self.d_ppInfo.keys().cloned().collect();
        passes.sort();
        passes
    }

    /// Checks whether a pass with a given name is available.
    ///
    /// @param name The name of the pass to check for
    pub fn hasPass(&self, name: &str) -> bool {
        self.d_ppInfo.contains_key(name)
    }

    /// Private constructor for the preprocessing pass registry. The
    /// registry is a singleton and no other instance should be created.
    fn new() -> Self {
        let mut reg = Self {
            d_ppInfo: HashMap::default(),
        };
        reg.registerPassInfo("apply-substs", |c| Box::new(ApplySubsts::new(c)));
        reg.registerPassInfo("static-learning", |c| Box::new(StaticLearning::new(c)));
        reg.registerPassInfo("synth-rr", |c| Box::new(SynthRewRulesPass::new(c)));
        reg.registerPassInfo("real-to-int", |c| Box::new(RealToInt::new(c)));
        reg.registerPassInfo("rewrite", |c| Box::new(Rewrite::new(c)));
        reg.registerPassInfo("bv-eager-atoms", |c| Box::new(BvEagerAtoms::new(c)));
        reg.registerPassInfo("unconstrained-simplifier", |c| {
            Box::new(UnconstrainedSimplifier::new(c))
        });
        reg.registerPassInfo("quantifiers-preprocess", |c| {
            Box::new(QuantifiersPreprocess::new(c))
        });
        reg.registerPassInfo("non-clausal-simp", |c| Box::new(NonClausalSimp::new(c)));
        reg.registerPassInfo("ackermann", |c| Box::new(Ackermann::new(c)));
        reg.registerPassInfo("theory-preprocess", |c| Box::new(TheoryPreprocess::new(c)));
        reg.registerPassInfo("static-rewrite", |c| Box::new(StaticRewrite::new(c)));
        reg
    }
}
