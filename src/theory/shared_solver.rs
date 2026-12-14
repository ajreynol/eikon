//! Port of src/theory/shared_solver.{h,cpp}.
//!
//! SharedSolver declares pure virtual methods, so it is a trait whose members
//! are in `SharedSolver_data` (docs/porting.md, "Inheritance and virtual
//! methods"); SharedSolverDistributed implements it. The theory engine and
//! the inference manager of the builtin theory, which it does not own, are
//! `Weak`s; it owns the shared terms database, in an `Rc` since the visitor
//! and the equality engine point to it.

use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::node::{Node, TNode};
use crate::expr::node_visitor::NodeVisitor;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::ee_setup_info::EeSetupInfo;
use crate::theory::inference_id::InferenceId;
use crate::theory::logic_info::LogicInfo;
use crate::theory::shared_terms_database::SharedTermsDatabase;
use crate::theory::term_registration_visitor::{PreRegisterVisitor, SharedTermsVisitor};
use crate::theory::theory_engine::TheoryEngine;
use crate::theory::theory_id::{
    THEORY_BUILTIN, THEORY_FIRST, THEORY_LAST, TheoryId, TheoryIdSetUtil,
};
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::theory::uf::equality_engine::EqualityEngine;
use crate::theory::valuation::EqualityStatus;

/// A base class for shared solver. The shared solver is the component of theory
/// engine that behaves like a theory solver, and whose purpose is to ensure the
/// main theory combination method can be performed in CombinationEngine.
/// Its role is to:
/// (1) Notify the individual theories of shared terms via addSharedTerms,
/// (2) Be the official interface for equality statuses,
/// (3) Propagate equalities to TheoryEngine when necessary and explain them.
pub trait SharedSolver {
    fn SharedSolver_data(&self) -> &SharedSolver_data;

    //------------------------------------- initialization
    /// Returns true if we need an equality engine, this has the same contract
    /// as Theory::needsEqualityEngine.
    fn needsEqualityEngine(&self, _esi: &mut EeSetupInfo) -> bool {
        false
    }

    /// Set the equality engine. This should be called by equality engine manager
    /// during EqEngineManager::initializeTheories.
    fn setEqualityEngine(&self, ee: &Rc<EqualityEngine>);
    //------------------------------------- end initialization

    /// Called when the given atom is pre-registered in TheoryEngine.
    ///
    /// This calls Theory::preRegisterTerm on all subterms of atom for the
    /// appropriate theories.
    ///
    /// Also, if sharing is enabled, this adds atom as an equality to propagate in
    /// the shared terms database if it is an equality, and adds its shared terms
    /// to the appropariate theories.
    ///
    /// @param atom The atom to preregister
    fn preRegister(&self, atom: &TNode) {
        let d = self.SharedSolver_data();
        // This method uses two different implementations for preregistering terms,
        // which depends on whether sharing is enabled.
        // If sharing is disabled, we use PreRegisterVisitor, which keeps a global
        // SAT-context dependent cache of terms visited.
        // If sharing is disabled, we use SharedTermsVisitor which does *not* keep a
        // global cache. This is because shared terms must be associated with the
        // given atom, and thus it must traverse the set of subterms in each atom.
        // See term_registration_visitor.h for more details.
        if d.d_logicInfo.isSharingEnabled() {
            // Collect the shared terms in atom, as well as calling preregister on the
            // appropriate theories in atom.
            // This calls Theory::preRegisterTerm and Theory::addSharedTerm, possibly
            // multiple times.
            NodeVisitor::<SharedTermsVisitor>::run(&d.d_sharedTermsVisitor, atom);
            // Register it with the shared terms database if sharing is enabled.
            // Notice that this must come *after* the above call, since we must ensure
            // that all subterms of atom have already been added to the central
            // equality engine before atom is added. This avoids spurious notifications
            // from the equality engine.
            self.preRegisterSharedInternal(atom);
        } else {
            // just use the normal preregister visitor, which calls
            // Theory::preRegisterTerm possibly multiple times.
            NodeVisitor::<PreRegisterVisitor>::run(&d.d_preRegistrationVisitor, atom);
        }
    }

    /// Pre-notify assertion fact with the given atom. This is called when any
    /// fact is asserted in TheoryEngine, just before it is dispatched to the
    /// appropriate theory.
    ///
    /// This calls Theory::notifySharedTerm for the shared terms of the atom.
    fn preNotifySharedFact(&self, atom: &TNode) {
        let d = self.SharedSolver_data();
        if d.d_sharedTerms.hasSharedTerms(atom) {
            // Always notify the theories of the shared terms, which is independent of
            // the architecture currently.
            for term in d.d_sharedTerms.begin(atom) {
                let theories = d.d_sharedTerms.getTheoriesToNotify(atom, &term);
                for id in THEORY_FIRST.0..THEORY_LAST.0 {
                    let id = TheoryId(id);
                    if TheoryIdSetUtil::setContains(id, theories) {
                        let t = d.te().theoryOf_id(id).expect("a theory of the engine");
                        // call the add shared term method
                        t.addSharedTerm(&term);
                    }
                }
                d.d_sharedTerms.markNotified(&term, theories);
            }
        }
    }

    /// Get the equality status of a and b.
    ///
    /// This method is used by theories via Valuation mostly for determining their
    /// care graph.
    fn getEqualityStatus(&self, _a: &TNode, _b: &TNode) -> EqualityStatus {
        EqualityStatus::EQUALITY_UNKNOWN
    }

    /// Explain literal, which returns a conjunction of literals that entail
    /// the given one.
    fn explain(&self, literal: &TNode, id: TheoryId) -> TrustNode;

    /// Assert n to the shared terms database.
    ///
    /// This method is called by TheoryEngine when a fact has been marked to
    /// send to THEORY_BUILTIN, meaning that shared terms database should
    /// maintain this fact. In the distributed equality engine architecture,
    /// this is the case when either an equality is asserted from the SAT solver
    /// or a theory propagates an equality between shared terms.
    fn assertShared(&self, n: &TNode, polarity: bool, reason: &TNode);

    /// Is term t a shared term?
    fn isShared(&self, t: &TNode) -> bool {
        self.SharedSolver_data().d_sharedTerms.isShared(t)
    }

    /// Propagate the predicate with polarity value on the output channel of this
    /// solver.
    fn propagateLit(&self, predicate: &TNode, value: bool) -> bool {
        let im = self.SharedSolver_data().im();
        if value {
            return im.propagateLit(predicate);
        }
        im.propagateLit(&predicate.notNode())
    }

    /// Method called by equalityEngine when a becomes (dis-)equal to b and a and b
    /// are shared with the theory. Returns false if there is a direct conflict
    /// (via rewrite for example).
    fn propagateSharedEquality(&self, theory: TheoryId, a: &TNode, b: &TNode, value: bool) -> bool {
        let te = self.SharedSolver_data().te();
        // Propagate equality between shared terms to the one who asked for it
        // As an optimization, we ensure the equality is oriented based on the
        // same order used by the rewriter for equality.
        let equality: Node = if a > b { b.eqNode(a) } else { a.eqNode(b) };
        if value {
            te.assertToTheory(&equality, &equality, theory, THEORY_BUILTIN);
        } else {
            // Use negatedEquality to ensure deterministic node ID assignments
            let negatedEquality = equality.notNode();
            te.assertToTheory(&negatedEquality, &negatedEquality, theory, THEORY_BUILTIN);
        }
        true
    }

    /// Send lemma to the theory engine, atomsTo is the theory to send atoms to
    fn sendLemma(&self, trn: &TrustNode, atomsTo: TheoryId, id: InferenceId) {
        let d = self.SharedSolver_data();
        // Do we need to check atoms
        if atomsTo != THEORY_LAST {
            d.te().ensureLemmaAtoms(&trn.getNode(), atomsTo);
        }
        d.im().trustedLemma(trn, id, None);
    }

    /// Send conflict to the theory engine
    fn sendConflict(&self, trn: &TrustNode, id: InferenceId) {
        self.SharedSolver_data().im().trustedConflict(trn, id);
    }

    /// Solver-specific pre-register shared
    fn preRegisterSharedInternal(&self, t: &TNode);
}

pub struct SharedSolver_data {
    pub(crate) base: EnvObj,
    /// Reference to the theory engine
    pub(crate) d_te: Weak<dyn TheoryEngine>,
    /// Logic info of theory engine (cached)
    pub(crate) d_logicInfo: Rc<LogicInfo>,
    /// The database of shared terms.
    pub(crate) d_sharedTerms: Rc<SharedTermsDatabase>,
    /// Default visitor for pre-registration
    pub(crate) d_preRegistrationVisitor: PreRegisterVisitor,
    /// Visitor for collecting shared terms
    pub(crate) d_sharedTermsVisitor: SharedTermsVisitor,
    /// Theory inference manager of theory builtin
    pub(crate) d_im: Weak<dyn TheoryInferenceManager>,
}

impl SharedSolver_data {
    // Always creates shared terms database. In all cases, shared terms
    // database is used as a way of tracking which calls to Theory::addSharedTerm
    // we need to make in preNotifySharedFact.
    // In distributed equality engine management, shared terms database also
    // maintains an equality engine. In central equality engine management,
    // it does not.
    pub fn new(env: &Rc<Env>, te: &Rc<dyn TheoryEngine>) -> Self {
        let base = EnvObj::new(env);
        let d_logicInfo = base.logicInfo();
        let d_sharedTerms = SharedTermsDatabase::new(env, te);
        let d_preRegistrationVisitor = PreRegisterVisitor::new(env, te);
        let d_sharedTermsVisitor = SharedTermsVisitor::new(env, te, &d_sharedTerms);
        let im = te
            .theoryOf_id(THEORY_BUILTIN)
            .expect("the builtin theory")
            .getInferenceManager()
            .expect("the inference manager of the builtin theory");
        Self {
            base,
            d_te: Rc::downgrade(te),
            d_logicInfo,
            d_sharedTerms,
            d_preRegistrationVisitor,
            d_sharedTermsVisitor,
            d_im: Rc::downgrade(&im),
        }
    }

    pub(crate) fn te(&self) -> Rc<dyn TheoryEngine> {
        self.d_te.get()
    }

    pub(crate) fn im(&self) -> Rc<dyn TheoryInferenceManager> {
        self.d_im.get()
    }
}
