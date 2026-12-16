//! Port of src/theory/quantifiers/sygus/rcons_type_info.{h,cpp}.
//!
//! Utility class for Sygus Reconstruct module.
//!
//! eikon: the reconstruction of solutions keeps one of these for each sygus
//! type in a map, whose entries are `Rc`s so that enumerating or checking a
//! term holds no borrow of the map; so the methods take `&self`, with the
//! state in `Cell`s and `RefCell`s. The enumerators, which `Rc`s hold, are
//! `None` where cvc5 resets them to null. The candidate rewrite database is
//! in an `Rc`, and the sampler it points to too (docs/porting.md, "Mutual
//! references"); the obligations, which the reconstruction owns, are kept
//! by `Weak`s. The `Trace` statements are not ported.

use std::cell::{Cell, RefCell};
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::theory::quantifiers::candidate_rewrite_database::CandidateRewriteDatabase;
use crate::theory::quantifiers::expr_miner::ExprMiner;
use crate::theory::quantifiers::sygus::enum_val_generator::EnumValGenerator;
use crate::theory::quantifiers::sygus::rcons_obligation::RConsObligation;
use crate::theory::quantifiers::sygus::sygus_enumerator::SygusEnumerator;
use crate::theory::quantifiers::sygus::sygus_stats::SygusStatistics;
use crate::theory::quantifiers::sygus::term_database_sygus::TermDbSygus;
use crate::theory::quantifiers::sygus_sampler::SygusSampler;
use crate::util::hash::HashMap;
use crate::util::random::Random;

/// A utility class for Sygus Reconstruct datatype types (grammar
/// non-terminals). This class is mainly responsible for enumerating sygus
/// datatype type terms and building sets of equivalent builtin terms for the
/// rcons algorithm.
#[derive(Default)]
pub struct RConsTypeInfo {
    /// Sygus terms/patterns enumerators for this class' Sygus datatype type
    d_enumerators: RefCell<Vec<Option<Rc<SygusEnumerator>>>>,
    /// Initial and current probabilities for choosing which enumerator to
    /// use.
    d_p: Cell<f64>,
    d_cp: Cell<f64>,
    /// Candidate rewrite database for this class' sygus datatype type
    d_crd: RefCell<Option<Rc<CandidateRewriteDatabase>>>,
    /// Sygus sampler needed for initializing the candidate rewrite database
    d_sygusSampler: RefCell<Option<Rc<SygusSampler>>>,
    /// A map from a builtin term to its obligation.
    ///
    /// Each sygus datatype type has its own version of this map because it is
    /// possible to have multiple obligations to reconstruct the same builtin
    /// term from different sygus datatype types.
    d_ob: RefCell<HashMap<Node, Weak<RConsObligation>>>,
}

impl RConsTypeInfo {
    /// Initialize a sygus enumerator and a candidate rewrite database for
    /// this class' sygus datatype type.
    ///
    /// @param env Reference to the environment
    /// @param tds Database for sygus terms
    /// @param stn The sygus datatype type encoding the syntax restrictions
    /// @param builtinVars A list containing the builtin analog of sygus
    ///                    variable list for the sygus datatype type
    pub fn initialize(
        &self,
        env: &Rc<Env>,
        tds: &Rc<TermDbSygus>,
        s: &Rc<SygusStatistics>,
        stn: &TypeNode,
        builtinVars: &[Node],
    ) {
        // create a terms enumerator
        self.d_enumerators
            .borrow_mut()
            .push(Some(SygusEnumerator::new(
                env,
                Some(tds),
                None,
                Some(s),
                Some(false),
                None,
                None,
            )));
        let e0 = self.d_enumerators.borrow()[0].clone().expect("made above");
        e0.initialize(&NodeManager::mkDummySkolem("sygus_rcons", stn, None));
        // create a patterns enumerator
        self.d_enumerators
            .borrow_mut()
            .push(Some(SygusEnumerator::new(
                env,
                Some(tds),
                None,
                Some(s),
                Some(true),
                None,
                None,
            )));
        let e1 = self.d_enumerators.borrow()[1].clone().expect("made above");
        e1.initialize(&NodeManager::mkDummySkolem("sygus_rcons", stn, None));
        let crd = Rc::new(CandidateRewriteDatabase::new(env, Some(false)));
        *self.d_crd.borrow_mut() = Some(crd.clone());

        // since initial samples are not always useful for equivalence checks,
        // set their number to 0
        let sampler = Rc::new(SygusSampler::new(env));
        *self.d_sygusSampler.borrow_mut() = Some(sampler.clone());
        sampler.initialize(stn, builtinVars, 0, None);
        crd.initialize(builtinVars, Some(&sampler));
        // initialize current probability to be the initial probability.
        let p = env
            .getOptions()
            .borrow()
            .quantifiers()
            .cegqiSingleInvReconstructP;
        self.d_p.set(p);
        self.d_cp.set(p);
    }

    /// Returns the next enumerated term for the given sygus datatype type.
    ///
    /// @return The enumerated sygus term
    pub fn nextEnum(&self) -> Node {
        let i: usize = if Random::getRandom().pickWithProb(self.d_cp.get()) {
            1
        } else {
            0
        };
        self.d_cp.set(self.d_cp.get() * self.d_p.get());
        let Some(ei) = self.d_enumerators.borrow()[i].clone() else {
            // the enumerator is already finished
            return Node::null();
        };
        let sz = ei.getCurrent();
        if !ei.increment() {
            // the enumerator is finished, clear it now
            self.d_enumerators.borrow_mut()[i] = None;
        }

        sz
    }

    /// Add a pure term to the candidate rewrite database.
    ///
    /// @param n The term to add to the database
    /// @return A previous term `eq_n` added to this class, such that `n` is
    /// equivalent to `eq_n`. If no previous term equivalent to `n` exists then
    /// the result is `n` itself
    pub fn addTerm(&self, n: &Node) -> Node {
        let mut rewrites: Vec<Node> = Vec::new();
        let crd = self.d_crd.borrow().clone().expect("made by initialize");
        crd.addOrGetTerm(n, &mut rewrites)
    }

    /// Set the obligation responsible for solving the given builtin term.
    ///
    /// @param t The builtin term
    /// @param ob The corresponding obligation
    pub fn setBuiltinToOb(&self, t: &Node, ob: &Rc<RConsObligation>) {
        self.d_ob
            .borrow_mut()
            .entry(t.clone())
            .or_insert_with(|| Rc::downgrade(ob));
    }

    /// Return the obligation responsible for solving the given builtin term.
    ///
    /// @param t The builtin term
    /// @return The corresponding obligation
    pub fn builtinToOb(&self, t: &Node) -> Option<Rc<RConsObligation>> {
        self.d_ob.borrow().get(t).map(|ob| ob.get())
    }
}
