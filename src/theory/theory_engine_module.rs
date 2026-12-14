//! Port of src/theory/theory_engine_module.{h,cpp}.
//!
//! eikon: a class with virtual methods, so a trait whose members are in
//! `TheoryEngineModule_data` (docs/porting.md, "Inheritance and virtual
//! methods"). `d_name`, which cvc5 declares and never sets or reads, is left
//! out (docs/cvc5-changes.md, "Code that nothing reaches").

use std::rc::Rc;
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::prop::sat_solver_types::SatValue;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::inference_id::InferenceId;
use crate::theory::lemma_property::LemmaProperty;
use crate::theory::output_channel::{OutputChannel, OutputChannel_data};
use crate::theory::theory::Effort;
use crate::theory::theory_engine::TheoryEngine;
use crate::theory::theory_id::TheoryId;
use crate::theory::theory_model::TheoryModel;
use crate::{Node, TNode};

/// A theory engine module shares some functionality with a theory solver
/// but is not associated with a theory.
/// A theory engine module is allowed to send lemmas or conflicts via its
/// output channel (d_out) during check and postCheck.
pub trait TheoryEngineModule {
    fn TheoryEngineModule_data(&self) -> &TheoryEngineModule_data;

    /// presolve, called at the beginning of each check-sat.
    fn presolve(&self) {}
    /// postsolve, called at the end of each check-sat.
    fn postsolve(&self, _result: SatValue) {}
    /// check, called at the beginning of a check in TheoryEngine.
    fn check(&self, _effort: Effort) {}
    /// postCheck, called at the end of a check in TheoryEngine.
    fn postCheck(&self, _effort: Effort) {}
    /// Notify that a lemma was sent
    ///
    /// @param n The lemma, which has been theory preprocessed
    /// @param id The inference identifier of the lemma
    /// @param p The property of the lemma
    /// @param skAsserts The skolem assertions for the given lemma
    /// @param sks The skolems for each assertion in skAsserts.
    fn notifyLemma(
        &self,
        _n: &TNode,
        _id: InferenceId,
        _p: LemmaProperty,
        _skAsserts: &[Node],
        _sks: &[Node],
    ) {
    }
    /// Needs facts, return true if the method below requires calling
    fn needsFacts(&self) -> bool {
        false
    }
    /// Notify that the SAT solver asserted literal to the theory engine,
    /// whichever theory it is for.
    fn notifyFact(&self, _literal: &TNode) {}
    /// Needs candidate model, return true if the method below requires
    /// calling
    fn needsCandidateModel(&self) -> bool {
        false
    }
    /// Notify that m is a (candidate) model
    fn notifyCandidateModel(&self, _m: &Rc<dyn TheoryModel>) {}
    /// Get the theory identifier
    fn getId(&self) -> TheoryId {
        self.TheoryEngineModule_data().d_out.getId()
    }
}

pub struct TheoryEngineModule_data {
    pub base: EnvObj,
    /// The output channel, for sending lemmas
    pub d_out: OutputChannel_data,
}

/// Static allocator of theory module identifiers
static d_idCounter: AtomicUsize = AtomicUsize::new(0);

impl TheoryEngineModule_data {
    /// @param env The environment
    /// @param engine The parent theory engine
    pub fn new(env: &Rc<Env>, engine: &Rc<TheoryEngine>, name: &str) -> Self {
        let base = EnvObj::new(env);
        // increment the id counter so that the id of this module is unique
        let id = d_idCounter.fetch_add(1, Ordering::Relaxed);
        let d_out =
            OutputChannel_data::new_name(&base.statisticsRegistry(), engine, name, Some(id));
        Self { base, d_out }
    }
}
