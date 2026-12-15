//! Port of src/theory/quantifiers/term_registry.{h,cpp}.
//!
//! Term registry class.
//!
//! The utilities are in `Rc`s, which the getters lend; the model, which the
//! model builder owns, is a `Weak`.
//!
//! Left out, for what safe mode excludes: the higher-order term database
//! (HoTermDb; higher-order logic is refused), the oracle checker (oracles are
//! refused) and the bit-vector inverter (safe mode sets `--cegqi-bv` to
//! false, and never sets it back), and the case of getTermsForPool for the
//! universe set (which needs `--sets-exp`, expert).

use std::cell::RefCell;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::node::{Node, TNode};
use crate::expr::type_node::TypeNode;
use crate::options::quantifiers_options::SygusEvalUnfoldMode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::quantifiers::cegqi::vts_term_cache::VtsTermCache;
use crate::theory::quantifiers::entailment_check::EntailmentCheck;
use crate::theory::quantifiers::first_order_model::FirstOrderModel;
use crate::theory::quantifiers::ieval::inst_evaluator::InstEvaluator;
use crate::theory::quantifiers::ieval::inst_evaluator_manager::InstEvaluatorManager;
use crate::theory::quantifiers::ieval::term_evaluator::TermEvaluatorMode;
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_registry::QuantifiersRegistry;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::sygus::term_database_sygus::TermDbSygus;
use crate::theory::quantifiers::term_database::TermDb;
use crate::theory::quantifiers::term_enumeration::TermEnumeration;
use crate::theory::quantifiers::term_pools::TermPools;

/// Term Registry, which manages notifying modules within quantifiers about
/// (ground) terms that exist in the current context.
pub struct TermRegistry {
    base: EnvObj,
    /// term enumeration utility
    d_termEnum: Rc<TermEnumeration>,
    /// term enumeration utility
    d_termPools: Rc<TermPools>,
    /// term database
    d_termDb: Rc<TermDb>,
    /// entailment check
    d_echeck: Rc<EntailmentCheck>,
    /// sygus term database
    d_sygusTdb: Option<Rc<TermDbSygus>>,
    /// virtual term substitution term cache for arithmetic instantiation
    d_vtsCache: Rc<VtsTermCache>,
    /// instantiation evaluator manager
    d_ievalMan: Rc<InstEvaluatorManager>,
    /// extended model object
    d_qmodel: RefCell<Option<Weak<dyn FirstOrderModel>>>,
}

impl TermRegistry {
    pub fn new(env: &Rc<Env>, qs: &Weak<QuantifiersState>, qr: &Weak<QuantifiersRegistry>) -> Self {
        let base = EnvObj::new(env);
        let d_termDb = Rc::new(TermDb::new(env, qs, qr));
        let tdb = Rc::downgrade(&d_termDb);
        let (sygus, sygusInst) = {
            let opts = base.options();
            let opts = opts.borrow();
            (opts.quantifiers().sygus, opts.quantifiers().sygusInst)
        };
        let mut d_sygusTdb = None;
        if sygus || sygusInst {
            // must be constructed here since it is required for datatypes
            // finistInit
            d_sygusTdb = Some(TermDbSygus::new(env, qs));
        }
        Self {
            d_termEnum: Rc::new(TermEnumeration::new(None)),
            d_termPools: Rc::new(TermPools::new(env, qs)),
            d_echeck: Rc::new(EntailmentCheck::new(env, qs, &tdb)),
            d_sygusTdb,
            d_vtsCache: Rc::new(VtsTermCache::new(env)),
            d_ievalMan: Rc::new(InstEvaluatorManager::new(env, qs, &tdb)),
            d_termDb,
            d_qmodel: RefCell::new(None),
            base,
        }
    }

    /// Finish init, which sets the inference manager on modules of this
    /// class that require it.
    pub fn finishInit(
        &self,
        fm: &Weak<dyn FirstOrderModel>,
        qim: &Weak<QuantifiersInferenceManager>,
    ) {
        *self.d_qmodel.borrow_mut() = Some(fm.clone());
        self.d_termDb.finishInit(qim);
        if let Some(sygusTdb) = &self.d_sygusTdb {
            sygusTdb.finishInit(qim);
        }
    }

    /// Add term n, which notifies the term database that the ground term n
    /// exists in the current context.
    pub fn addQuantifierBody(&self, n: &TNode) {
        self.addTermInternal(n, true);
    }

    /// Notification of a new term
    pub fn eqNotifyNewClass(&self, t: &TNode) {
        self.addTermInternal(t, false);
    }

    /// Get term for type
    ///
    /// This returns an arbitrary term for type tn.
    /// This term is chosen heuristically to be the best
    /// term for instantiation. Currently, this
    /// heuristic enumerates the first term of the
    /// type if the type is closed enumerable, otherwise
    /// an existing ground term from the term database if
    /// one exists, or otherwise a fresh variable.
    pub fn getTermForType(&self, tn: &TypeNode) -> Node {
        if tn.isClosedEnumerable() {
            return self.d_termEnum.getEnumerateTerm(tn, 0);
        }
        self.d_termDb.getOrMakeTypeGroundTerm(tn, None)
    }

    /// Get terms for pool p, adds them to the vector terms.
    pub fn getTermsForPool(&self, p: &Node, terms: &mut Vec<Node>) {
        // the case of a pool that is the universe set (SET_UNIVERSE) is left
        // out: safe mode refuses the universe set (`--sets-exp`)
        self.d_termPools.getTermsForPool(p, terms);
    }

    /// Declare pool p with initial value initValue.
    pub fn declarePool(&self, p: &Node, initValue: &[Node]) {
        self.d_termPools.registerPool(p, initValue);
    }

    /// Process instantiation
    pub fn processInstantiation(&self, q: &Node, terms: &[Node]) {
        self.d_termPools.processInstantiation(q, terms);
    }

    /// Process skolemization
    pub fn processSkolemization(&self, q: &Node, skolems: &[Node]) {
        self.d_termPools.processSkolemization(q, skolems);
    }

    /// get term database
    pub fn getTermDatabase(&self) -> Rc<TermDb> {
        self.d_termDb.clone()
    }

    /// get term database sygus
    pub fn getTermDatabaseSygus(&self) -> Option<Rc<TermDbSygus>> {
        self.d_sygusTdb.clone()
    }

    /// get entailment check utility
    pub fn getEntailmentCheck(&self) -> Rc<EntailmentCheck> {
        self.d_echeck.clone()
    }

    /// get term enumeration utility
    pub fn getTermEnumeration(&self) -> Rc<TermEnumeration> {
        self.d_termEnum.clone()
    }

    /// get the term pools utility
    pub fn getTermPools(&self) -> Rc<TermPools> {
        self.d_termPools.clone()
    }

    /// get the virtual term substitution term cache utility
    pub fn getVtsTermCache(&self) -> Rc<VtsTermCache> {
        self.d_vtsCache.clone()
    }

    /// get the instantiation evaluator manager
    pub fn getInstEvaluatorManager(&self) -> Rc<InstEvaluatorManager> {
        self.d_ievalMan.clone()
    }

    /// get instantiation evaluator
    pub fn getEvaluator(&self, q: &Node, tev: TermEvaluatorMode) -> Option<Rc<InstEvaluator>> {
        self.d_ievalMan.getEvaluator(q, tev)
    }

    /// get the model used for representing terms
    pub fn getModel(&self) -> Rc<dyn FirstOrderModel> {
        self.d_qmodel
            .borrow()
            .as_ref()
            .expect("finishInit sets the model")
            .get()
    }

    /// Add term n, which notifies the term database that the ground term n
    /// exists in the current context.
    ///
    /// @param n the term to add
    /// @param withinQuant whether n occurs within a quantified formula body
    fn addTermInternal(&self, n: &TNode, withinQuant: bool) {
        // don't add terms in quantifier bodies
        if withinQuant
            && !self
                .base
                .options()
                .borrow()
                .quantifiers()
                .registerQuantBodyTerms
        {
            return;
        }
        self.d_termDb.addTerm(&Node::from(n));
        if let Some(sygusTdb) = &self.d_sygusTdb {
            if self
                .base
                .options()
                .borrow()
                .quantifiers()
                .sygusEvalUnfoldMode
                != SygusEvalUnfoldMode::NONE
            {
                sygusTdb.getEvalUnfold().registerEvalTerm(&Node::from(n));
            }
        }
    }
}
