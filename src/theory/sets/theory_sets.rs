//! Port of src/theory/sets/theory_sets.{h,cpp}.
//!
//! Sets theory.
//!
//! TheorySets owns its skolem cache, state, rewriter, inference manager, care
//! pair argument callback, internal solver, proof checker and notification
//! class, as in cvc5; they are in `Rc`s, so that Theory, the equality engine
//! and the internal solver can point to them (docs/porting.md, "Inheritance
//! and virtual methods").
//!
//! Left out, as safe mode never reaches them (docs/porting.md, "Safe mode
//! decides the scope"):
//! - in `finishInit`, the unevaluated kinds SET_COMPREHENSION and
//!   SET_UNIVERSE, and the function kinds of relations (but APPLY_CONSTRUCTOR,
//!   which tuples reach), of `set.map` and `set.filter`, and SET_CARD, which
//!   eikon does not have;
//! - `ppRewrite`, which refuses or reduces only kinds that safe mode
//!   excludes, and is otherwise Theory's (it returns the null trust node);
//! - the case of `ppAssert` for `setsExp`, which is false in safe mode.
//!
//! The rewriter is made without cardinality and relations, as
//! `setsCardExp` and `relsExp` are false (theory_sets_rewriter.rs). Trace
//! output is omitted, as in the safe build.

use std::collections::BTreeSet;
use std::rc::{Rc, Weak};

use crate::Kind;
use crate::base::pointer::Pointer;
use crate::expr::node::{Node, TNode};
use crate::proof::proof_rule_checker::ProofRuleChecker;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::theory::care_pair_argument_callback::CarePairArgumentCallback;
use crate::theory::ee_setup_info::EeSetupInfo;
use crate::theory::output_channel::OutputChannel;
use crate::theory::sets::inference_manager::InferenceManager;
use crate::theory::sets::proof_checker::SetsProofRuleChecker;
use crate::theory::sets::skolem_cache::SkolemCache;
use crate::theory::sets::solver_state::SolverState;
use crate::theory::sets::theory_sets_private::TheorySetsPrivate;
use crate::theory::sets::theory_sets_rewriter::TheorySetsRewriter;
use crate::theory::theory::{Effort, Theory, Theory_data};
use crate::theory::theory_engine::TheoryClass;
use crate::theory::theory_eq_notify::TheoryEqNotifyClass;
use crate::theory::theory_id::{THEORY_SETS, TheoryId};
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::theory::theory_model::TheoryModel;
use crate::theory::theory_rewriter::TheoryRewriter;
use crate::theory::theory_state::TheoryState;
use crate::theory::trust_substitutions::TrustSubstitutionMap;
use crate::theory::uf::equality_engine_notify::EqualityEngineNotify;
use crate::theory::valuation::Valuation;

/// Functions to handle callbacks from equality engine
pub struct NotifyClass {
    base: TheoryEqNotifyClass,
    d_theory: Weak<TheorySetsPrivate>,
}

impl NotifyClass {
    pub fn new(theory: &Weak<TheorySetsPrivate>, im: &Weak<dyn TheoryInferenceManager>) -> Self {
        Self {
            base: TheoryEqNotifyClass::new(im),
            d_theory: theory.clone(),
        }
    }
}

pub struct TheorySets {
    base: Theory_data,
    /// The skolem cache
    // eikon: owned here, and read through the `Weak`s of the solver.
    #[allow(dead_code)]
    d_skCache: Rc<SkolemCache>,
    /// The state of the sets solver at full effort
    d_state: Rc<SolverState>,
    /// The theory rewriter for this theory.
    d_rewriter: Rc<TheorySetsRewriter>,
    /// The inference manager
    d_im: Rc<InferenceManager>,
    /// The care pair argument callback, used for theory combination
    // eikon: owned here, and read through the `Weak` of the solver.
    #[allow(dead_code)]
    d_cpacb: Rc<CarePairArgumentCallback>,
    /// The internal theory
    d_internal: Rc<TheorySetsPrivate>,
    /// The proof checker
    d_checker: Rc<SetsProofRuleChecker>,
    /// Instance of the above class
    d_notify: Rc<NotifyClass>,
}

impl TheorySets {
    /// Constructs a new instance of TheorySets w.r.t. the provided contexts.
    pub fn new(env: &Rc<Env>, out: &Rc<dyn OutputChannel>, valuation: Valuation) -> Rc<Self> {
        Rc::new_cyclic(|this: &Weak<TheorySets>| {
            let base = Theory_data::new(THEORY_SETS, env, out, &valuation, None);
            let nm = env.getNodeManager();
            let d_skCache = Rc::new(SkolemCache::new(Some(&env.getRewriter())));
            let d_state = Rc::new(SolverState::new(env, &valuation));
            let d_rewriter = Rc::new(TheorySetsRewriter::new(&nm));
            let theory: Weak<dyn Theory> = this.clone();
            let d_im = Rc::new(InferenceManager::new(
                env,
                &theory,
                &Rc::downgrade(&d_rewriter),
                &Rc::downgrade(&d_state),
            ));
            let d_cpacb = Rc::new(CarePairArgumentCallback::new(&theory));
            let d_internal = TheorySetsPrivate::new(
                env,
                this,
                &Rc::downgrade(&d_state),
                &Rc::downgrade(&d_im),
                &Rc::downgrade(&d_skCache),
                &Rc::downgrade(&d_cpacb),
            );
            let d_checker = Rc::new(SetsProofRuleChecker::new(&nm));
            let im: Weak<dyn TheoryInferenceManager> =
                Rc::downgrade(&d_im) as Weak<dyn TheoryInferenceManager>;
            let d_notify = Rc::new(NotifyClass::new(&Rc::downgrade(&d_internal), &im));
            // use the official theory state and inference manager objects
            let state: Weak<dyn TheoryState> = Rc::downgrade(&d_state) as Weak<dyn TheoryState>;
            base.setTheoryState(state);
            base.setInferenceManager(im);
            Self {
                base,
                d_skCache,
                d_state,
                d_rewriter,
                d_im,
                d_cpacb,
                d_internal,
                d_checker,
                d_notify,
            }
        })
    }

    pub fn isEntailed(&self, n: &Node, pol: bool) -> bool {
        self.d_internal.isEntailed(n, pol)
    }
}

/// eikon: the constructor that `TheoryEngine::addTheory` calls.
impl TheoryClass for TheorySets {
    fn new(env: &Rc<Env>, out: &Rc<dyn OutputChannel>, valuation: Valuation) -> Rc<Self> {
        TheorySets::new(env, out, valuation)
    }
}

impl Theory for TheorySets {
    fn Theory_data(&self) -> &Theory_data {
        &self.base
    }

    //--------------------------------- initialization
    /// get the official theory rewriter of this theory
    fn getTheoryRewriter(&self) -> Option<Rc<dyn TheoryRewriter>> {
        Some(self.d_rewriter.clone())
    }

    /// get the proof checker of this theory
    fn getProofChecker(&self) -> Option<Rc<dyn ProofRuleChecker>> {
        Some(self.d_checker.clone())
    }

    /// Returns true if we need an equality engine. If so, we initialize the
    /// information regarding how it should be setup. For details, see the
    /// documentation in Theory::needsEqualityEngine.
    fn needsEqualityEngine(&self, esi: &mut EeSetupInfo) -> bool {
        esi.d_notify = Some(self.d_notify.clone());
        esi.d_name = "theory::sets::ee".to_owned();
        esi.d_notifyNewClass = true;
        esi.d_notifyMerge = true;
        esi.d_notifyDisequal = true;
        true
    }

    /// finish initialization
    fn finishInit(&self) {
        let ee = self.base.ee();
        let valuation = self.getValuation();
        // choice is used to eliminate witness
        valuation.setUnevaluatedKind(Kind::WITNESS);
        // The value of set.choose is determined by congruence with the terms
        // in the equality engine.
        valuation.setSemiEvaluatedKind(Kind::SET_CHOOSE);

        // functions we are doing congruence over
        ee.addFunctionKind(Kind::SET_SINGLETON, false, false);
        ee.addFunctionKind(Kind::SET_UNION, false, false);
        ee.addFunctionKind(Kind::SET_INTER, false, false);
        ee.addFunctionKind(Kind::SET_MINUS, false, false);
        ee.addFunctionKind(Kind::SET_MEMBER, false, false);
        ee.addFunctionKind(Kind::SET_SUBSET, false, false);
        ee.addFunctionKind(Kind::SET_CHOOSE, false, false);
        // relation operators
        ee.addFunctionKind(Kind::APPLY_CONSTRUCTOR, false, false);

        // finish initialization internally
        self.d_internal.finishInit();

        // memberships are not relevant for model building
        valuation.setIrrelevantKind(Kind::SET_MEMBER);
    }
    //--------------------------------- end initialization

    //--------------------------------- standard check
    /// Post-check, called after the fact queue of the theory is processed.
    fn postCheck(&self, level: Effort) {
        self.d_internal.postCheck(level);
    }

    /// Notify fact
    fn notifyFact(&self, atom: &TNode, polarity: bool, fact: &TNode, _isInternal: bool) {
        self.d_internal.notifyFact(atom, polarity, fact);
    }
    //--------------------------------- end standard check

    /// Collect model values in m based on the relevant terms given by termSet
    fn collectModelValues(&self, m: &dyn TheoryModel, termSet: &BTreeSet<Node>) -> bool {
        self.d_internal.collectModelValues(m, termSet)
    }

    fn computeCareGraph(&self) {
        self.d_internal.computeCareGraph();
    }

    fn explain(&self, node: &TNode) -> TrustNode {
        self.d_im.explainLit(node)
    }

    fn getCandidateModelValue(&self, _node: &TNode) -> Node {
        Node::null()
    }

    fn identify(&self) -> String {
        "THEORY_SETS".to_owned()
    }

    fn preRegisterTerm(&self, node: &TNode) {
        self.d_internal.preRegisterTerm(node);
    }

    fn ppAssert(&self, tin: &TrustNode, outSubstitutions: &TrustSubstitutionMap) -> bool {
        let inn = tin.getNode();
        let mut status = false;

        // this is based off of Theory::ppAssert
        if inn.getKind() == Kind::EQUAL {
            let valuation = self.getValuation();
            // eikon: cvc5 does not solve for a set when setsExp is enabled,
            // which it is not in safe mode (see the header)
            if inn[0].isVar() && valuation.isLegalElimination(&inn[0], &inn[1]) {
                outSubstitutions.addSubstitutionSolved(&inn[0], &inn[1], tin);
                status = true;
            } else if inn[1].isVar() && valuation.isLegalElimination(&inn[1], &inn[0]) {
                outSubstitutions.addSubstitutionSolved(&inn[1], &inn[0], tin);
                status = true;
            }
        }
        status
    }

    fn presolve(&self) {
        self.d_internal.presolve();
    }

    /// Overrides to handle a special case of set membership.
    fn processCarePairArgs(&self, a: &TNode, b: &TNode) {
        // Usually when (= (f x) (f y)), we don't care whether (= x y) is true
        // or not for the shared variables x, y in the care graph.
        // However, this does not apply to the membership operator since the
        // equality or disequality between members affects the number of
        // elements in a set. Therefore we need to split on (= x y) for kind
        // SET_MEMBER.
        // Example:
        // Suppose (set.member x S) = (set.member y S) = true and there are
        // no other members in S. We would get S = {x} if (= x y) is true.
        // Otherwise we would get S = {x, y}.
        if a.getKind() != Kind::SET_MEMBER && self.d_state.areEqual(a, b) {
            return;
        }
        // otherwise, we add pairs for each of their arguments
        self.addCarePairArgs(a, b);

        self.d_internal.processCarePairArgs(a, b);
    }
}

/**************************** eq::NotifyClass *****************************/

impl EqualityEngineNotify for NotifyClass {
    fn eqNotifyTriggerPredicate(&self, predicate: &TNode, value: bool) -> bool {
        self.base.eqNotifyTriggerPredicate(predicate, value)
    }

    fn eqNotifyTriggerTermEquality(
        &self,
        tag: TheoryId,
        t1: &TNode,
        t2: &TNode,
        value: bool,
    ) -> bool {
        self.base.eqNotifyTriggerTermEquality(tag, t1, t2, value)
    }

    fn eqNotifyConstantTermMerge(&self, t1: &TNode, t2: &TNode) {
        self.base.eqNotifyConstantTermMerge(t1, t2);
    }

    fn eqNotifyNewClass(&self, t: &TNode) {
        self.d_theory.get().eqNotifyNewClass(t);
    }

    fn eqNotifyMerge(&self, t1: &TNode, t2: &TNode) {
        self.d_theory.get().eqNotifyMerge(t1, t2);
    }

    fn eqNotifyDisequal(&self, t1: &TNode, t2: &TNode, reason: &TNode) {
        self.d_theory.get().eqNotifyDisequal(t1, t2, reason);
    }
}
