//! Port of src/theory/uf/theory_uf.{h,cpp}.
//!
//! TheoryUF owns its theory state, inference manager, distinct extension and
//! notification class, as in cvc5; the state and the inference manager are in
//! `Rc`s so that Theory, the extension and the notification class can point
//! to them (docs/porting.md, "Inheritance and virtual methods"). The nested
//! `TheoryUF::NotifyClass` is `NotifyClass`, beside it.
//!
//! eikon leaves out what only higher-order logic reaches, which eikon's
//! LogicInfo rejects (docs/porting.md, "Logic names"): `d_ho`,
//! `d_lambdaLift` (of LambdaLift only the static `isLambda` is ported), the
//! branches on `isHigherOrder()`, and with them the overrides that only the
//! higher-order extension fills: `collectModelValues` and
//! `computeRelevantTerms`. It leaves out the branches for logics with
//! cardinality constraints, which LogicInfo also rejects. It leaves out the
//! symmetry breaker (`d_symb`), which safe mode always turns off
//! (`ufSymmetryBreaker`), and `d_true` and the private `explain`, which
//! nothing reads (docs/cvc5-changes.md, "Code that nothing reaches"). The
//! errors that suggest the `HO_` or `UFC` logics keep their reasons and omit
//! the hints (docs/cvc5-changes.md, "Safe-mode errors suggest options that
//! safe mode refuses").
//!
//! The cardinality extension (`d_thss`), which TheoryUF makes in
//! `finishInit`, after its construction, is in a `OnceCell`; TheoryUF keeps
//! a `Weak` to itself (`d_this`) to give the extension. TheoryUF makes it,
//! and asks for the equality engine's notifications about sorts, with
//! `--finite-model-find`, the one regular option safe mode then allows; so
//! `--uf-ss` is never `none` there, and cvc5's test of it is left out
//! (docs/cvc5-changes.md, "The cardinality extension's options have no
//! effect in safe mode").
//!
//! The conversions solver (`d_csolver`), which cvc5 makes when it
//! preregisters the first `int2bv` or `ubv_to_int` term, is in a `OnceCell`.
//!
//! The maps of nodes are `BTreeMap`s; their order of destruction has not been
//! audited (docs/porting.md, "Order of destruction").

use std::cell::{OnceCell, RefCell};
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::exception::Exception;
use crate::base::pointer::Pointer;
use crate::context::cdlist::CDList;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_trie::TNodeTrie;
use crate::expr::node_trie_algorithm::nodeTriePathPairProcess;
use crate::expr::type_node::TypeNode;
use crate::proof::proof_rule_checker::ProofRuleChecker;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::smt::logic_exception::LogicException;
use crate::theory::arith::arith_utilities::{eliminateBv2Nat, eliminateInt2Bv};
use crate::theory::care_pair_argument_callback::CarePairArgumentCallback;
use crate::theory::ee_setup_info::EeSetupInfo;
use crate::theory::output_channel::OutputChannel;
use crate::theory::skolem_lemma::SkolemLemma;
use crate::theory::theory::{EFFORT_LAST_CALL, Effort, Theory, Theory_data};
use crate::theory::theory_engine::TheoryClass;
use crate::theory::theory_eq_notify::TheoryEqNotifyClass;
use crate::theory::theory_id::{THEORY_UF, TheoryId};
use crate::theory::theory_inference_manager::{
    TheoryInferenceManager, TheoryInferenceManager_data,
};
use crate::theory::theory_rewriter::TheoryRewriter;
use crate::theory::theory_state::{TheoryState, TheoryState_data};
use crate::theory::uf::cardinality_extension::CardinalityExtension;
use crate::theory::uf::conversions_solver::ConversionsSolver;
use crate::theory::uf::diamonds_proof_generator::DiamondsProofGenerator;
use crate::theory::uf::distinct_extension::DistinctExtension;
use crate::theory::uf::equality_engine_notify::EqualityEngineNotify;
use crate::theory::uf::lambda_lift::LambdaLift;
use crate::theory::uf::proof_checker::UfProofRuleChecker;
use crate::theory::uf::theory_uf_rewriter::TheoryUfRewriter;
use crate::theory::valuation::{EqualityStatus, EqualityStatus::*, Valuation};
use crate::{Assert, throw};

pub struct NotifyClass {
    base: TheoryEqNotifyClass,
    d_uf: Weak<TheoryUF>,
}

impl NotifyClass {
    pub fn new(im: &Weak<dyn TheoryInferenceManager>, uf: &Weak<TheoryUF>) -> Self {
        Self {
            base: TheoryEqNotifyClass::new(im),
            d_uf: uf.clone(),
        }
    }
}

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
        self.d_uf.get().eqNotifyNewClass(t);
    }

    fn eqNotifyMerge(&self, t1: &TNode, t2: &TNode) {
        self.d_uf.get().eqNotifyMerge(t1, t2);
    }

    fn eqNotifyDisequal(&self, t1: &TNode, t2: &TNode, reason: &TNode) {
        self.d_uf.get().eqNotifyDisequal(t1, t2, reason);
    }
}

pub struct TheoryUF {
    base: Theory_data,
    /// eikon: this, for the cardinality extension's pointer to it.
    d_this: Weak<TheoryUF>,
    /// The associated cardinality extension (or nullptr if it does not exist)
    d_thss: OnceCell<Rc<CardinalityExtension>>,
    /// The associated conversions solver (or nullptr if it does not exist)
    d_csolver: OnceCell<ConversionsSolver>,
    /// Diamonds proof generator
    d_dpfgen: Rc<DiamondsProofGenerator>,
    /// All the function terms that the theory has seen
    d_functionsTerms: CDList<TNode>,
    d_rewriter: Rc<TheoryUfRewriter>,
    /// Proof rule checker
    d_checker: Rc<UfProofRuleChecker>,
    /// A (default) theory state object
    d_state: Rc<TheoryState_data>,
    /// A (default) inference manager
    d_im: Rc<TheoryInferenceManager_data>,
    /// the distinct extension
    d_distinct: DistinctExtension,
    /// The notify class
    d_notify: Rc<NotifyClass>,
    /// Cache for isHigherOrderType
    d_isHoType: RefCell<BTreeMap<TypeNode, bool>>,
    /// The care pair argument callback, used for theory combination
    d_cpacb: CarePairArgumentCallback,
}

impl TheoryUF {
    /// Constructs a new instance of TheoryUF w.r.t. the provided context.
    pub fn new(
        env: &Rc<Env>,
        out: &Rc<dyn OutputChannel>,
        valuation: Valuation,
        instanceName: Option<&str>,
    ) -> Rc<Self> {
        let instanceName = instanceName.unwrap_or("");
        Rc::new_cyclic(|this: &Weak<TheoryUF>| {
            let base = Theory_data::new(THEORY_UF, env, out, &valuation, Some(instanceName));
            let nm = env.getNodeManager();
            let d_dpfgen = DiamondsProofGenerator::new(env);
            let d_functionsTerms = CDList::new(&base.base.context(), None, None);
            let d_rewriter = Rc::new(TheoryUfRewriter::new(&nm));
            let d_checker = Rc::new(UfProofRuleChecker::new(&nm));
            let d_state = Rc::new(TheoryState_data::new(env, &valuation));
            let theory: Weak<dyn Theory> = this.clone();
            let state: Weak<dyn TheoryState> = Rc::downgrade(&d_state) as Weak<dyn TheoryState>;
            let d_im = Rc::new(TheoryInferenceManager_data::new(
                env,
                &theory,
                &state,
                &format!("theory::uf::{instanceName}"),
                Some(false),
            ));
            let im: Weak<dyn TheoryInferenceManager> =
                Rc::downgrade(&d_im) as Weak<dyn TheoryInferenceManager>;
            let d_distinct = DistinctExtension::new(env, &state, &im);
            let d_notify = Rc::new(NotifyClass::new(&im, this));
            let d_cpacb = CarePairArgumentCallback::new(&theory);
            // indicate we are using the default theory state and inference managers
            base.setTheoryState(state);
            base.setInferenceManager(im);
            Self {
                base,
                d_this: this.clone(),
                d_thss: OnceCell::new(),
                d_csolver: OnceCell::new(),
                d_dpfgen,
                d_functionsTerms,
                d_rewriter,
                d_checker,
                d_state,
                d_im,
                d_distinct,
                d_notify,
                d_isHoType: RefCell::new(BTreeMap::new()),
                d_cpacb,
            }
        })
    }

    /// called when a new equivalance class is created
    fn eqNotifyNewClass(&self, t: &TNode) {
        if let Some(thss) = self.d_thss.get() {
            thss.newEqClass(&Node::from(t));
        }
    }

    /// called when two equivalance classes have merged
    fn eqNotifyMerge(&self, t1: &TNode, t2: &TNode) {
        if let Some(thss) = self.d_thss.get() {
            thss.merge(&Node::from(t1), &Node::from(t2));
        }
        // check if we have a conflict due to distinct
        self.d_distinct.eqNotifyMerge(t1, t2);
    }

    /// called when two equivalence classes are made disequal
    fn eqNotifyDisequal(&self, t1: &TNode, t2: &TNode, reason: &TNode) {
        if let Some(thss) = self.d_thss.get() {
            thss.assertDisequal(&Node::from(t1), &Node::from(t2), &Node::from(reason));
        }
    }

    /// Called when preregistering terms of kind APPLY_UF or HO_APPLY
    fn preRegisterFunctionTerm(&self, node: &TNode) {
        // Maybe it's a predicate
        if node.getType(None).isBoolean() {
            self.d_state.addEqualityEngineTriggerPredicate(node);
        } else {
            // Function applications/predicates
            self.base.ee().addTerm(node);
        }
        // Remember the function and predicate terms
        self.d_functionsTerms.push_back(node);
    }

    /// Is t a higher order type? A higher-order type is a function type having
    /// an argument type that is also a function type. This is used for checking
    /// logic exceptions.
    fn isHigherOrderType(&self, tn: &TypeNode) -> bool {
        Assert!(tn.isFunction());
        if let Some(&ret) = self.d_isHoType.borrow().get(tn) {
            return ret;
        }
        let ret = tn.getArgTypes().iter().any(TypeNode::isFunction);
        self.d_isHoType.borrow_mut().insert(tn.clone(), ret);
        ret
    }
}

/// eikon: the constructor that `TheoryEngine::addTheory` calls.
impl TheoryClass for TheoryUF {
    fn new(env: &Rc<Env>, out: &Rc<dyn OutputChannel>, valuation: Valuation) -> Rc<Self> {
        TheoryUF::new(env, out, valuation, None)
    }
}

impl Theory for TheoryUF {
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
        esi.d_name = format!("{}theory::uf::ee", self.base.d_instanceName);
        // eikon: cvc5 also requires that --uf-ss is not none, which it never
        // is with --finite-model-find in safe mode (see the header).
        if self
            .base
            .base
            .options()
            .borrow()
            .quantifiers()
            .finiteModelFind
        {
            // need notifications about sorts
            esi.d_notifyNewClass = true;
            esi.d_notifyMerge = true;
            esi.d_notifyDisequal = true;
        }
        true
    }

    /// finish initialization
    fn finishInit(&self) {
        let ee = self.base.ee();
        // combined cardinality constraints are not evaluated in getModelValue
        self.base
            .d_valuation
            .setUnevaluatedKind(Kind::COMBINED_CARDINALITY_CONSTRAINT);
        // distinct should not be sent to the model
        self.base.d_valuation.setIrrelevantKind(Kind::DISTINCT);
        // Initialize the cardinality constraints solver if the logic includes UF,
        // finite model finding is enabled, and it is not disabled by
        // the ufssMode option.
        // eikon: --uf-ss is never none with --finite-model-find in safe mode
        // (see the header).
        let fmf = self
            .base
            .base
            .options()
            .borrow()
            .quantifiers()
            .finiteModelFind;
        if fmf {
            let state: Weak<dyn TheoryState> =
                Rc::downgrade(&self.d_state) as Weak<dyn TheoryState>;
            let im: Weak<dyn TheoryInferenceManager> =
                Rc::downgrade(&self.d_im) as Weak<dyn TheoryInferenceManager>;
            let thss = CardinalityExtension::new(&self.base.base.env(), &state, &im, &self.d_this);
            if self.d_thss.set(thss).is_err() {
                unreachable!("TheoryUF::finishInit is called once");
            }
        }
        // The kinds we are treating as function application in congruence
        ee.addFunctionKind(Kind::APPLY_UF, false, false);
        // conversion kinds
        ee.addFunctionKind(Kind::INT_TO_BITVECTOR, true, false);
        ee.addFunctionKind(Kind::BITVECTOR_UBV_TO_INT, true, false);
    }
    //--------------------------------- end initialization

    //--------------------------------- standard check
    /// Do we need a check call at last call effort?
    fn needsCheckLastEffort(&self) -> bool {
        // last call effort needed if using finite model finding,
        // arithmetic/bit-vector conversions, or higher-order extension
        self.d_thss.get().is_some()
            || self.d_csolver.get().is_some()
            || self.d_distinct.needsCheckLastEffort()
    }

    /// Post-check, called after the fact queue of the theory is processed.
    fn postCheck(&self, level: Effort) {
        if self.d_state.isInConflict() {
            return;
        }
        // check with the cardinality constraints extension
        if let Some(thss) = self.d_thss.get() {
            thss.check(level);
        }
        if !self.d_state.isInConflict() {
            if level == EFFORT_LAST_CALL {
                // check with conversions solver at last call effort
                if let Some(csolver) = self.d_csolver.get() {
                    csolver.check();
                }
            }
            self.d_distinct.check(level);
        }
    }

    /// Notify fact
    fn notifyFact(&self, atom: &TNode, pol: bool, fact: &TNode, _isInternal: bool) {
        if self.d_state.isInConflict() {
            return;
        }
        if let Some(thss) = self.d_thss.get() {
            let isDecision = self.base.d_valuation.isSatLiteral(fact)
                && self.base.d_valuation.isDecision(&Node::from(fact));
            thss.assertNode(&Node::from(fact), isDecision);
        }
        match atom.getKind() {
            Kind::DISTINCT => {
                // call the distinct extension
                self.d_distinct.assertDistinct(atom, pol, fact);
            }
            Kind::CARDINALITY_CONSTRAINT | Kind::COMBINED_CARDINALITY_CONSTRAINT => {
                if self.d_thss.get().is_none() {
                    throw!(Exception::new(format!(
                        "Cardinality constraint {} was asserted, but the logic does not allow it.\n",
                        atom.toString()
                    )));
                }
            }
            _ => {}
        }
    }
    //--------------------------------- end standard check

    fn ppRewrite(&self, node: &TNode, _lems: &mut Vec<SkolemLemma>) -> TrustNode {
        let k = node.getKind();
        if node.getType(None).isAbstract() {
            throw!(LogicException::new(format!(
                "Cannot process term of abstract type {}",
                node.toString()
            )));
        }
        if k == Kind::HO_APPLY || node.getType(None).isFunction() {
            let what = if k == Kind::HO_APPLY {
                "Higher-order function applications"
            } else {
                "Function terms"
            };
            throw!(LogicException::new(format!(
                "{what} are only supported with higher-order logic."
            )));
        } else if k == Kind::APPLY_UF {
            if self.isHigherOrderType(&node.getOperator().getType(None)) {
                // check for higher-order
                // logic exception if higher-order is not enabled
                throw!(LogicException::new(format!(
                    "UF received an application whose operator has higher-order type {}, which \
                     is only supported with higher-order logic.",
                    node.toString()
                )));
            }
        } else if (k == Kind::BITVECTOR_UBV_TO_INT || k == Kind::INT_TO_BITVECTOR)
            && self.base.base.options().borrow().uf().eagerArithBvConv
        {
            // eliminate if option specifies to eliminate eagerly
            let ret = if k == Kind::BITVECTOR_UBV_TO_INT {
                eliminateBv2Nat(node)
            } else {
                eliminateInt2Bv(node)
            };
            return TrustNode::mkTrustRewrite(&Node::from(node), &ret, None);
        }
        TrustNode::null()
    }

    fn preRegisterTerm(&self, node: &TNode) {
        if let Some(thss) = self.d_thss.get() {
            thss.preRegisterTerm(node);
        }

        let k = node.getKind();
        match k {
            Kind::EQUAL => {
                // Add the trigger for equality
                self.d_state.addEqualityEngineTriggerPredicate(node);
            }
            Kind::APPLY_UF => self.preRegisterFunctionTerm(node),
            Kind::HO_APPLY => {
                throw!(LogicException::new(String::from(
                    "Partial function applications are only supported with higher-order logic."
                )));
            }
            Kind::INT_TO_BITVECTOR | Kind::BITVECTOR_UBV_TO_INT => {
                Assert!(!self.base.base.options().borrow().uf().eagerArithBvConv);
                self.base.ee().addTerm(node);
                self.d_functionsTerms.push_back(node);
                // initialize the conversions solver if not already done so
                let csolver = self.d_csolver.get_or_init(|| {
                    let state: Weak<dyn TheoryState> =
                        Rc::downgrade(&self.d_state) as Weak<dyn TheoryState>;
                    let im: Weak<dyn TheoryInferenceManager> =
                        Rc::downgrade(&self.d_im) as Weak<dyn TheoryInferenceManager>;
                    ConversionsSolver::new(&self.base.base.env(), &state, &im)
                });
                // call preregister
                csolver.preRegisterTerm(node);
            }
            Kind::CARDINALITY_CONSTRAINT | Kind::COMBINED_CARDINALITY_CONSTRAINT => {
                // do nothing
            }
            Kind::UNINTERPRETED_SORT_VALUE => {
                // Uninterpreted sort values should only appear in models, and should
                // never appear in constraints. They are unallowed to ever appear in
                // constraints since the cardinality of an uninterpreted sort may have an
                // upper bound, e.g. if (forall ((x U) (y U)) (= x y)) holds, then @uc_U_2
                // is a ill-formed term, as its existence cannot be assumed.  The parser
                // prevents the user from ever constructing uninterpreted sort values.
                // However, they may be exported via models to API users. It is thus
                // possible that these uninterpreted sort values are asserted back in
                // constraints, hence this check is necessary.
                throw!(LogicException::new(String::from(
                    "An uninterpreted constant was preregistered to the UF theory."
                )));
            }
            _ => {
                // Variables etc
                self.base.ee().addTerm(node);
                if node.getType(None).isFunction() {
                    throw!(LogicException::new(String::from(
                        "Function terms are only supported with higher-order logic."
                    )));
                }
            }
        }
    }

    fn explain(&self, n: &TNode) -> TrustNode {
        self.d_im.explainLit(n)
    }

    /// eikon: the symmetry breaker is left out (see the header).
    fn presolve(&self) {
        if let Some(thss) = self.d_thss.get() {
            thss.presolve();
        }
    }

    fn ppStaticLearn(&self, n: &TNode, learned: &mut Vec<TrustNode>) {
        // Use the diamonds utility
        self.d_dpfgen.ppStaticLearn(n, learned);
    }

    fn getEqualityStatus(&self, a: &TNode, b: &TNode) -> EqualityStatus {
        let ee = self.base.ee();
        // Check for equality (simplest)
        if ee.areEqual(a, b) {
            // The terms are implied to be equal
            return EQUALITY_TRUE;
        }

        // Check for disequality
        if ee.areDisequal(a, b, false) {
            // The terms are implied to be dis-equal
            return EQUALITY_FALSE;
        }

        // All other terms we interpret as dis-equal in the model
        EQUALITY_FALSE_IN_MODEL
    }

    /// Overrides to ensure that pairs of lambdas are not considered disequal.
    fn areCareDisequal(&self, x: &TNode, y: &TNode) -> bool {
        let ee = self.base.ee();
        // check for disequality first, as an optimization
        if ee.hasTerm(x) && ee.hasTerm(y) && ee.areDisequal(x, y, false) {
            return true;
        }
        if ee.isTriggerTerm(x, THEORY_UF) && ee.isTriggerTerm(y, THEORY_UF) {
            let x_shared = ee.getTriggerTermRepresentative(x, THEORY_UF);
            let y_shared = ee.getTriggerTermRepresentative(y, THEORY_UF);
            let eqStatus = self
                .base
                .d_valuation
                .getEqualityStatus(&x_shared, &y_shared);
            if eqStatus == EQUALITY_FALSE || eqStatus == EQUALITY_FALSE_AND_PROPAGATED {
                return true;
            } else if eqStatus == EQUALITY_FALSE_IN_MODEL {
                // if x or y is a lambda, and they are neither entailed to
                // be equal or disequal, then we return false. This ensures the pair
                // (x,y) may be considered for the care graph.
                if LambdaLift::isLambda(x) || LambdaLift::isLambda(y) {
                    return false;
                }
                return true;
            }
        }
        false
    }

    /// Overrides to use the theory state instead of the equality engine, since
    /// for higher-order, some terms that do not occur in the equality engine are
    /// considered.
    fn processCarePairArgs(&self, a: &TNode, b: &TNode) {
        // if a and b are already equal, we ignore this pair
        if self.d_state.areEqual(a, b) {
            return;
        }
        // otherwise, we add pairs for each of their arguments
        self.addCarePairArgs(a, b);
    }

    fn computeCareGraph(&self) {
        if self.d_state.getSharedTerms().empty() {
            return;
        }
        let ee = self.base.ee();
        // Use term indexing. We build separate indices for APPLY_UF and
        // BITVECTOR_UBV_TO_INT. We maintain indices per operator for the
        // former, and indices per bit-vector type for the latter.
        let mut index: BTreeMap<Node, TNodeTrie> = BTreeMap::new();
        let mut typeIndex: BTreeMap<TypeNode, TNodeTrie> = BTreeMap::new();
        let mut arity: BTreeMap<Node, usize> = BTreeMap::new();
        let functionsTerms: Vec<TNode> = self.d_functionsTerms.begin().map(|t| t.clone()).collect();
        for app in &functionsTerms {
            let mut reps: Vec<TNode> = Vec::new();
            let mut has_trigger_arg = false;
            for j in app.begin() {
                reps.push(ee.getRepresentative(j));
                if ee.isTriggerTerm(j, THEORY_UF) {
                    has_trigger_arg = true;
                }
            }
            if has_trigger_arg {
                let k = app.getKind();
                if k == Kind::APPLY_UF {
                    let op = app.getOperator();
                    index.entry(op.clone()).or_default().addTerm(app, &reps);
                    arity.insert(op, reps.len());
                } else if k == Kind::BITVECTOR_UBV_TO_INT {
                    // add it to the typeIndex for the bitvector type. This
                    // ensures that we compute care pairs based on bv2nat only
                    // for bitvectors of the same width.
                    typeIndex
                        .entry(app[0].getType(None))
                        .or_default()
                        .addTerm(app, &reps);
                } else {
                    // case for other operators, e.g. int2bv
                    let op = app.getOperator();
                    index.entry(op.clone()).or_default().addTerm(app, &reps);
                    arity.insert(op, reps.len());
                }
            }
        }
        // for each index
        for (op, trie) in &index {
            Assert!(arity.contains_key(op));
            nodeTriePathPairProcess(trie, arity[op], &self.d_cpacb);
        }
        for trie in typeIndex.values() {
            // bitvectors for bv2nat, which has arity one
            nodeTriePathPairProcess(trie, 1, &self.d_cpacb);
        }
    }

    fn identify(&self) -> String {
        String::from("THEORY_UF")
    }
}
