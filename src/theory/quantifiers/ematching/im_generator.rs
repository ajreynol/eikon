//! Port of src/theory/quantifiers/ematching/im_generator.{h,cpp}.
//!
//! Inst match generator base class.
//!
//! IMGenerator declares virtual methods, so it is a trait whose members are
//! in `IMGenerator_data` (docs/porting.md, "Inheritance and virtual
//! methods"). A generator is in a `RefCell`, which its owner (the trigger or
//! the generator above it) holds, so the methods that change it take
//! `&mut self`. The parent trigger, the state and the term registry are
//! `Weak`s. `getActiveScore` is left out: only `--trigger-active-sel` other
//! than `all`, which is expert, asks for it.

use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::node::Node;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::inference_id::InferenceId;
use crate::theory::quantifiers::ematching::trigger::Trigger;
use crate::theory::quantifiers::inst_match::InstMatch;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::term_registry::TermRegistry;

/// The members of IMGenerator.
pub struct IMGenerator_data {
    pub base: EnvObj,
    /// The parent trigger that owns this
    pub d_tparent: Weak<Trigger>,
    /// Reference to the state of the quantifiers engine
    pub d_qstate: Weak<QuantifiersState>,
    /// Reference to the term registry
    pub d_treg: Weak<TermRegistry>,
}

impl IMGenerator_data {
    pub fn new(env: &Rc<Env>, tparent: &Rc<Trigger>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_tparent: Rc::downgrade(tparent),
            d_qstate: tparent.d_qstate.clone(),
            d_treg: tparent.d_treg.clone(),
        }
    }
}

/// IMGenerator class
///
/// Virtual base class for generating InstMatch objects, which correspond to
/// quantifier instantiations. The main use of this class is as a backend utility
/// to Trigger (see theory/quantifiers/ematching/trigger.h).
///
/// Some functions below take as argument a pointer to the current quantifiers
/// engine, which is used for making various queries about what terms and
/// equalities exist in the current context.
///
/// Some functions below take a pointer to a parent Trigger object, which is used
/// to post-process and finalize the instantiations through
/// sendInstantiation(...), where the parent trigger will make calls to
/// Instantiate::addInstantiation(...). The latter function is the entry
/// point in which instantiate lemmas are enqueued to be sent on the output
/// channel.
pub trait IMGenerator {
    fn IMGenerator_data(&self) -> &IMGenerator_data;

    /// Reset instantiation round.
    ///
    /// Called once at beginning of an instantiation round.
    fn resetInstantiationRound(&mut self) {}
    /// Reset.
    ///
    /// eqc is the equivalence class to search in (any if eqc=null).
    /// Returns true if this generator can produce instantiations, and false
    /// otherwise. An example of when it returns false is if it can be determined
    /// that no appropriate matchable terms occur based on eqc.
    fn reset(&mut self, _eqc: &Node) -> bool {
        true
    }
    /// Get the next match.
    ///
    /// Must call reset( eqc ) before this function. This constructs an
    /// instantiation, which it populates in data structure m,
    /// based on the current context using the implemented matching algorithm.
    ///
    /// @param m the InstMatch object we are generating
    /// @return a value >0 if an instantiation was successfully generated
    fn getNextMatch(&mut self, _m: &mut InstMatch) -> i32 {
        0
    }
    /// add instantiations
    ///
    /// This adds all available instantiations for the quantified formula of m
    /// based on the current context using the implemented matching algorithm. It
    /// typically is implemented as a fixed point of getNextMatch above.
    ///
    /// It returns the number of instantiations added using calls to
    /// Instantiate::addInstantiation(...).
    fn addInstantiations(&mut self, _m: &mut InstMatch) -> u64 {
        0
    }
    /// Get the inference id, for statistics.
    fn getInferenceId(&self) -> InferenceId;

    /// send instantiation
    ///
    /// This method sends instantiation, specified by terms, to the parent trigger
    /// object, which will in turn make a call to
    /// Instantiate::addInstantiation(...). This method returns true if a
    /// call to Instantiate::addInstantiation(...) was successfully made,
    /// indicating that an instantiation was enqueued in the quantifier engine's
    /// lemma cache.
    fn sendInstantiation(&self, terms: &mut [Node]) -> bool {
        self.IMGenerator_data()
            .d_tparent
            .get()
            .sendInstantiation(terms)
    }
}
