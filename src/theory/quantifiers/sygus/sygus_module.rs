//! Port of src/theory/quantifiers/sygus/sygus_module.{h,cpp}.
//!
//! sygus module
//!
//! eikon: `SygusModule` declares virtual methods, so it is a trait whose
//! members are in `SygusModule_data`, which each module holds as `base`
//! (docs/porting.md, "Inheritance and virtual methods"). Its methods take
//! `&self`, as the modules keep their state in `Cell`s and `RefCell`s. The
//! state and the inference manager, which the quantifiers theory owns, are
//! `Weak`s, as in `QuantifiersModule_data`; the parent conjecture, which owns
//! its modules, is a `Weak` (docs/porting.md, "Mutual references").

use std::rc::{Rc, Weak};

use crate::expr::node::Node;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::sygus::synth_conjecture::SynthConjecture;
use crate::theory::quantifiers::sygus::term_database_sygus::TermDbSygus;

/// The members of a sygus module.
pub struct SygusModule_data {
    pub base: EnvObj,
    /// Reference to the state of the quantifiers engine
    pub d_qstate: Weak<QuantifiersState>,
    /// Reference to the quantifiers inference manager
    pub d_qim: Weak<QuantifiersInferenceManager>,
    /// sygus term database of d_qe
    pub d_tds: Rc<TermDbSygus>,
    /// reference to the parent conjecture
    pub d_parent: Weak<SynthConjecture>,
}

impl SygusModule_data {
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        qim: &Weak<QuantifiersInferenceManager>,
        tds: &Rc<TermDbSygus>,
        p: &Weak<SynthConjecture>,
    ) -> Self {
        SygusModule_data {
            base: EnvObj::new(env),
            d_qstate: qs.clone(),
            d_qim: qim.clone(),
            d_tds: Rc::clone(tds),
            d_parent: p.clone(),
        }
    }
}

/// SygusModule
///
/// This is the base class of sygus modules, owned by SynthConjecture. The
/// purpose of this class is to, when applicable, suggest candidate solutions
/// for SynthConjecture to test.
///
/// In more detail, an instance of the conjecture class (SynthConjecture) creates
/// the negated deep embedding form of the synthesis conjecture. In the
/// following, assume this is:
///   forall d. exists x. P( d, x )
/// where d are of sygus datatype type. The "base instantiation" of this
/// conjecture (see SynthConjecture::d_base_inst) is the formula:
///   exists y. P( k, y )
/// where k are the "candidate" variables for the conjecture.
///
/// Modules implement an initialize function, which determines whether the
/// module will take responsibility for the given conjecture.
pub trait SygusModule {
    fn SygusModule_data(&self) -> &SygusModule_data;

    /// initialize
    ///
    /// This function initializes the module for solving the given conjecture.
    /// This typically involves registering enumerators (for constructing
    /// terms) via calls to TermDbSygus::registerEnumerator.
    ///
    /// This function returns true if this module will take
    /// responsibility for constructing candidates for the given conjecture.
    ///
    /// conj is the synthesis conjecture (prior to deep-embedding).
    ///
    /// n is the "base instantiation" of the deep-embedding version of the
    /// synthesis conjecture under candidates (see SynthConjecture::d_base_inst).
    ///
    /// This function may also sends lemmas during this call via the quantifiers
    /// inference manager. Note that lemmas should be sent immediately via
    /// d_qim.lemma in this call. This is in contrast to other methods which
    /// add pending lemmas to d_qim.
    fn initialize(&self, conj: &Node, n: &Node, candidates: &[Node]) -> bool;

    /// get term list
    ///
    /// This gets the list of terms that will appear as arguments to a
    /// subsequent call to constructCandidates.
    fn getTermList(&self, candidates: &[Node], terms: &mut Vec<Node>);

    /// allow partial model
    ///
    /// This returns true if this module allows the case where some terms in
    /// the list returned by getTermList are not assigned a model value. We
    /// call such a model a partial model.
    fn allowPartialModel(&self) -> bool {
        false
    }

    /// construct candidate
    ///
    /// This function takes as input:
    ///   terms : (a subset of) the terms returned by a call to getTermList,
    ///   term_values : the current model values of terms,
    ///   candidates : the list of candidates.
    ///
    /// In particular, notice that terms is a (sub)list of the list returned by
    /// a call to getTermList, which may contain enumerators. It is a sublist
    /// if this module allows partial models (see allowPartialModel), in
    /// which case some of the terms do not have model values.
    ///
    /// If this function returns true, it adds to candidate_values a list of
    /// terms of the same length and type as candidates that are candidate
    /// solutions to the synthesis conjecture in question. This candidate
    /// { v } will then be tested by testing the (un)satisfiablity of P( v,
    /// cex ) for fresh cex by the caller.
    ///
    /// This function may also add pending lemmas during this call via the
    /// quantifiers inference manager d_qim. For an example of such lemmas,
    /// see SygusPbe::constructCandidates.
    ///
    /// This function may return false if it does not have a candidate it wants
    /// to test on this iteration. In this case, the module should have sent
    /// lemmas.
    fn constructCandidates(
        &self,
        terms: &[Node],
        term_values: &[Node],
        candidates: &[Node],
        candidate_values: &mut Vec<Node>,
    ) -> bool;

    /// register refinement lemma
    ///
    /// Assume this module, on a previous call to constructCandidates, added
    /// the value { v } to candidate_values for candidates = { k }. This
    /// function is called if the base instantiation of the synthesis
    /// conjecture has a model under this substitution. In particular, in the
    /// above example, this function is called when the refinement lemma P( v,
    /// cex ) has a model M. In calls to this function, the argument vars is
    /// cex and lem is P( k, cex^M ).
    ///
    /// This function may also add pending lemmas during this call via the
    /// quantifiers inference manager d_qim. For an example of such lemmas,
    /// see Cegis::registerRefinementLemma.
    fn registerRefinementLemma(&self, _vars: &[Node], _lem: &Node) {}

    /// Are we trying to repair constants in candidate solutions?
    /// If we return true for usingRepairConst is true, then this module has
    /// attmepted to repair any solutions returned by constructCandidates.
    fn usingRepairConst(&self) -> bool {
        false
    }
}
