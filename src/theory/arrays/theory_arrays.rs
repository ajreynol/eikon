//! Port of src/theory/arrays/theory_arrays.{h,cpp}.
//!
//! Theory of arrays.
//!
//! TheoryArrays owns its theory state, inference manager and notification
//! class, as in cvc5; the state and the inference manager are in `Rc`s so
//! that Theory and the notification class can point to them
//! (docs/porting.md, "Inheritance and virtual methods"). The nested classes
//! `TheoryArrays::NotifyClass`, `ContextPopper` and
//! `TheoryArraysDecisionStrategy` are beside it; `PPNotifyClass` and
//! `MayEqualNotifyClass`, which cvc5 declares but never gives to an
//! equality engine, are not ported: the two engines are made without
//! notifications, as cvc5's constructor makes them. The context of the
//! reads from constants (`d_constReadsContext`), which cvc5 allocates, is an
//! `Rc<Context>`, and the lists in it are `Rc<CTNodeList>`s
//! (theory/arrays/array_info.rs). A row lemma is a tuple of four `TNode`s,
//! as in cvc5. The tracing helper `spaces` is not ported (tracing is not).
//!
//! eikon leaves out what only the expert option `--arrays-weak-equiv`, which
//! safe mode leaves false, and `--arrays-exp`, which eikon does not have
//! (docs/porting.md, "Safe mode decides the scope"), reach: the weak
//! equivalence methods (`weakEquiv*`, `visitAllLeaves`, `checkWeakEquiv`),
//! the block of `postCheck` that uses them and `mkAnd`, which only it
//! calls, and the members that only they use (`d_readBucketTable`,
//! `d_readTableContext`, `d_arrayMerges`, `d_readBucketAllocations`). The
//! expert options `--arrays-eager-lemmas` and `--arrays-reduce-sharing` are
//! false and `--arrays-prop` is 2 in safe mode, so their other branches go;
//! `--arrays-optimize-linear`, which SetDefaults turns off when models are
//! produced, and `--arrays-eager-index`, a regular option, are read. The
//! static configuration (`d_ccStore`, `d_preprocess`, `d_solveWrite`,
//! `d_solveWrite2`) is constant, and only the branches its values take are
//! kept. The error for `STORE_ALL` in `ppRewrite` keeps its reason and omits
//! the hint (docs/cvc5-changes.md, "Safe-mode errors suggest options that
//! safe mode refuses").
//!
//! eikon leaves out what nothing reads (docs/cvc5-changes.md, "Code that
//! nothing reaches"): `d_literalsToPropagate` and
//! `d_literalsToPropagateIndex`, `d_isPreRegistered` and `d_sharedOther`,
//! which only assertion-enabled builds write, `d_conflictNode`,
//! `d_modelConstraints`, `d_lemmasSaved`, `d_lemmas`, `isShared`, and the
//! statistics that are registered but never updated (`d_numExplain`,
//! `d_numGetModelValSplits`, `d_numGetModelValConflicts`,
//! `d_numSetModelValSplits`, `d_numSetModelValConflicts`), which are
//! registered here and not kept. `removeRepLoops` and `expandStores` are
//! declared in cvc5 and never defined.
//!
//! The maps of nodes have not been audited for their order of destruction
//! (docs/porting.md, "Order of destruction").

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::context::cdhashmap::CDHashMap;
use crate::context::cdhashset::CDHashSet;
use crate::context::cdlist::CDList;
use crate::context::cdo::CDO;
use crate::context::cdqueue::CDQueue;
use crate::context::context::{Context, ContextNotifyObj, ContextNotifyObj_data};
use crate::expr::array_store_all::ArrayStoreAll;
use crate::expr::node_builder::NodeBuilder;
use crate::proof::proof_rule_checker::ProofRuleChecker;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::smt::logic_exception::LogicException;
use crate::theory::arrays::array_info::{ArrayInfo, CTNodeList, RowLemmaType};
use crate::theory::arrays::inference_manager::InferenceManager;
use crate::theory::arrays::proof_checker::ArraysProofRuleChecker;
use crate::theory::arrays::skolem_cache::SkolemCache;
use crate::theory::arrays::theory_arrays_rewriter::TheoryArraysRewriter;
use crate::theory::decision_manager::{StrategyId, StrategyScope};
use crate::theory::decision_strategy::DecisionStrategy;
use crate::theory::ee_setup_info::EeSetupInfo;
use crate::theory::inference_id::InferenceId;
use crate::theory::output_channel::OutputChannel;
use crate::theory::skolem_lemma::SkolemLemma;
use crate::theory::theory::{Effort, Theory, Theory_data};
use crate::theory::theory_engine::TheoryClass;
use crate::theory::theory_id::{THEORY_ARRAYS, TheoryId};
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::theory::theory_model::TheoryModel;
use crate::theory::theory_rewriter::TheoryRewriter;
use crate::theory::theory_state::{TheoryState, TheoryState_data};
use crate::theory::trust_substitutions::TrustSubstitutionMap;
use crate::theory::type_set::TypeSet;
use crate::theory::uf::equality_engine::EqualityEngine;
use crate::theory::uf::equality_engine_iterator::{EqClassIterator, EqClassesIterator};
use crate::theory::uf::equality_engine_notify::EqualityEngineNotify;
use crate::theory::valuation::{EqualityStatus::*, Valuation};
use crate::util::hash::HashMap;
use crate::util::statistics_stats::IntStat;
use crate::{Assert, CVC5_EQUAL, DebugUnhandled, Kind, Node, ProofRule, TNode, Unreachable, throw};

// These are the options that produce the best empirical results on QF_AX
// benchmarks. eagerLemmas = true eagerIndexSplitting = false

// Use static configuration of options for now
//
// eikon: `d_ccStore` (false), `d_preprocess` (true), `d_solveWrite` (true)
// and `d_solveWrite2` (false) are constant; the branches their values take
// are kept, and the code reads them where cvc5 does.
const d_ccStore: bool = false;
// const bool d_eagerLemmas = false;
const d_preprocess: bool = true;
const d_solveWrite: bool = true;
const d_solveWrite2: bool = false;
// These are now options
// const bool d_propagateLemmas = true;
// bool d_useNonLinearOpt = true;
// bool d_eagerIndexSplitting = false;

/// NotifyClass: template helper class for d_equalityEngine - handles call-back
/// from congruence closure module
pub struct NotifyClass {
    d_arrays: Weak<TheoryArrays>,
}

impl NotifyClass {
    pub fn new(arrays: &Weak<TheoryArrays>) -> Self {
        Self {
            d_arrays: arrays.clone(),
        }
    }
}

impl EqualityEngineNotify for NotifyClass {
    fn eqNotifyTriggerPredicate(&self, predicate: &TNode, value: bool) -> bool {
        // Just forward to arrays
        if value {
            return self.d_arrays.get().propagateLit(predicate);
        }
        self.d_arrays.get().propagateLit(&predicate.notNode())
    }

    fn eqNotifyTriggerTermEquality(
        &self,
        _tag: TheoryId,
        t1: &TNode,
        t2: &TNode,
        value: bool,
    ) -> bool {
        if value {
            // Propagate equality between shared terms
            return self.d_arrays.get().propagateLit(&t1.eqNode(t2));
        }
        self.d_arrays.get().propagateLit(&t1.eqNode(t2).notNode())
    }

    fn eqNotifyConstantTermMerge(&self, t1: &TNode, t2: &TNode) {
        self.d_arrays.get().conflict(t1, t2);
    }

    fn eqNotifyNewClass(&self, t: &TNode) {
        self.d_arrays.get().preRegisterTermInternal(t);
    }

    fn eqNotifyMerge(&self, t1: &TNode, t2: &TNode) {
        if t1.getType(None).isArray() {
            self.d_arrays.get().mergeArrays(t1, t2);
        }
    }

    fn eqNotifyDisequal(&self, _t1: &TNode, _t2: &TNode, _reason: &TNode) {}
}

/// Helper class to keep d_constReadsContext in sync with satContext
pub struct ContextPopper {
    #[allow(dead_code)]
    base: ContextNotifyObj_data,
    d_satContext: Rc<Context>,
    d_contextToPop: Rc<Context>,
}

impl ContextPopper {
    pub fn new(context: &Rc<Context>, contextToPop: &Rc<Context>) -> Rc<Self> {
        Rc::new_cyclic(|this: &Weak<ContextPopper>| ContextPopper {
            base: ContextNotifyObj_data::new(context, this.clone(), None),
            d_satContext: context.clone(),
            d_contextToPop: contextToPop.clone(),
        })
    }
}

impl ContextNotifyObj for ContextPopper {
    fn contextNotifyPop(&self) {
        if self.d_contextToPop.getLevel() > self.d_satContext.getLevel() {
            self.d_contextToPop.pop();
        }
    }
}

/// The decision strategy for the theory of arrays, which calls the
/// getNextDecisionEngineRequest function below.
pub struct TheoryArraysDecisionStrategy {
    /// pointer to the theory of arrays
    d_ta: Weak<TheoryArrays>,
}

impl TheoryArraysDecisionStrategy {
    pub fn new(ta: &Weak<TheoryArrays>) -> Self {
        Self { d_ta: ta.clone() }
    }
}

impl DecisionStrategy for TheoryArraysDecisionStrategy {
    /// initialize
    fn initialize(&self) {}

    /// get next decision request
    fn getNextDecisionRequest(&self) -> Node {
        self.d_ta.get().getNextDecisionRequest()
    }

    /// identify
    fn identify(&self) -> String {
        String::from("th_arrays_dec")
    }
}

type CDNodeSet = CDHashSet<Node>;
type CNodeNListMap = HashMap<Node, Rc<CTNodeList>>;
type DefValMap = CDHashMap<Node, Node>;

/// Decision procedure for arrays.
///
/// Overview of decision procedure:
///
/// Preliminary notation:
///   Stores(a)  = {t | a ~ t and t = store( _ _ _ )}
///   InStores(a) = {t | t = store (b _ _) and a ~ b }
///   Indices(a) = {i | there exists a term b[i] such that a ~ b or store(b i v)}
///   ~ represents the equivalence relation based on the asserted equalities in
/// the current context.
///
/// The rules implemented are the following:
/// ```text
///             store(b i v)
///     Row1 -------------------
///          store(b i v)[i] = v
///
///           store(b i v)  a'[j]
///     Row ---------------------- [ a' ~ store(b i v) or a' ~ b ]
///           i = j OR a[j] = b[j]
///
///          a  b same kind arrays
///     Ext ------------------------ [ a!= b in current context, k new var]
///           a = b OR a[k] != b[k]p
/// ```
///
///
///  The Row1 one rule is implemented implicitly as follows:
///     - for each store(b i v) term add the following equality to the congruence
///       closure store(b i v)[i] = v
///     - if one of the literals in a conflict is of the form store(b i v)[i] = v
///       remove it from the conflict
///
///  Because new store terms are not created, we need to check if we need to
///  instantiate a new Row axiom in the following cases:
///     1. the congruence relation changes (i.e. two terms get merged)
///         - when a new equality between array terms a = b is asserted we check
/// if we can instantiate a Row lemma for all pairs of indices i where a is being
/// read and stores
///         - this is only done during full effort check
///     2. a new read term is created either as a consequences of an Ext lemma or
/// a Row lemma
///         - this is implemented in the checkRowForIndex method which is called
///           when preregistering a term of the form a[i].
///         - as a consequence lemmas are instantiated even before full effort
/// check
///
///  The Ext axiom is instantiated when a disequality is asserted during full
/// effort check. Ext lemmas are stored in a cache to prevent instantiating
/// essentially the same lemma multiple times.
pub struct TheoryArrays {
    base: Theory_data,

    /////////////////////////////////////////////////////////////////////////////
    // MISC
    /////////////////////////////////////////////////////////////////////////////
    /// True node for predicates = true
    d_true: Node,

    /// True node for predicates = false
    d_false: Node,

    // Statistics
    /// number of Row lemmas
    d_numRow: IntStat,
    /// number of Ext lemmas
    d_numExt: IntStat,
    /// number of propagations
    d_numProp: IntStat,
    /// calls to non-linear
    d_numNonLinear: IntStat,
    /// splits on array variables
    d_numSharedArrayVarSplits: IntStat,

    /////////////////////////////////////////////////////////////////////////////
    // PREPROCESSING
    /////////////////////////////////////////////////////////////////////////////
    /// Equaltity engine
    d_ppEqualityEngine: Rc<EqualityEngine>,

    // List of facts learned by preprocessor - needed for permanent ref for
    // benefit of d_ppEqualityEngine
    d_ppFacts: CDList<Node>,

    /// The theory rewriter for this theory.
    d_rewriter: Rc<TheoryArraysRewriter>,
    /// A (default) theory state object
    d_state: Rc<TheoryState_data>,
    /// The arrays inference manager
    d_im: Rc<InferenceManager>,

    /////////////////////////////////////////////////////////////////////////////
    // SHARING
    /////////////////////////////////////////////////////////////////////////////
    /// Equaltity engine for determining if two arrays might be equal
    d_mayEqualEqualityEngine: Rc<EqualityEngine>,

    /// The notify class for d_equalityEngine
    d_notify: Rc<NotifyClass>,

    /// The proof checker
    d_checker: Rc<ArraysProofRuleChecker>,

    /// Context dependent map from a congruence class canonical representative of
    /// type array to an Info pointer that keeps track of information useful to
    /// axiom instantiation
    d_infoMap: ArrayInfo,

    d_mergeQueue: CDQueue<Node>,

    d_mergeInProgress: Cell<bool>,

    d_RowQueue: CDQueue<RowLemmaType>,
    d_RowAlreadyAdded: CDHashSet<RowLemmaType>,

    d_sharedArrays: CDNodeSet,
    d_sharedTerms: CDO<bool>,

    // Map from constant values to read terms that read from that values equal to
    // that constant value in the current model When a new read term is created,
    // we check the index to see if we know the model value.  If so, we add it to
    // d_constReads (and d_constReadsList) If not, we push it onto d_reads and
    // figure out where it goes at computeCareGraph time. d_constReadsList is used
    // as a backup in case we can't compute the model at computeCareGraph time.
    d_constReads: RefCell<CNodeNListMap>,
    d_reads: CDList<TNode>,
    d_constReadsList: CDList<TNode>,
    d_constReadsContext: Rc<Context>,

    #[allow(dead_code)]
    d_contextPopper: Rc<ContextPopper>,

    // The decision requests we have for the core
    d_decisionRequests: CDQueue<Node>,

    // List of nodes that need permanent references in this context
    d_permRef: CDList<Node>,

    // Default values for each mayEqual equivalence class
    d_defValues: DefValMap,

    /// an instance of the above decision strategy
    d_dstrat: Rc<TheoryArraysDecisionStrategy>,
    /// Have we registered the above strategy? (context-independent)
    d_dstratInit: Cell<bool>,
}

impl TheoryArrays {
    pub fn new(
        env: &Rc<Env>,
        out: &Rc<dyn OutputChannel>,
        valuation: Valuation,
        name: Option<&str>,
    ) -> Rc<Self> {
        let name = name.unwrap_or("theory::arrays::");
        Rc::new_cyclic(|this: &Weak<TheoryArrays>| {
            let base = Theory_data::new(THEORY_ARRAYS, env, out, &valuation, Some(name));
            let sr = base.base.statisticsRegistry();
            let nm = env.getNodeManager();
            let d_numRow = sr.registerInt(&format!("{name}number of Row lemmas"), None);
            let d_numExt = sr.registerInt(&format!("{name}number of Ext lemmas"), None);
            let d_numProp = sr.registerInt(&format!("{name}number of propagations"), None);
            // eikon: registered, and never updated (see the header)
            sr.registerInt(&format!("{name}number of explanations"), None);
            let d_numNonLinear =
                sr.registerInt(&format!("{name}number of calls to setNonLinear"), None);
            let d_numSharedArrayVarSplits =
                sr.registerInt(&format!("{name}number of shared array var splits"), None);
            sr.registerInt(&format!("{name}number of getModelVal splits"), None);
            sr.registerInt(&format!("{name}number of getModelVal conflicts"), None);
            sr.registerInt(&format!("{name}number of setModelVal splits"), None);
            sr.registerInt(&format!("{name}number of setModelVal conflicts"), None);
            let d_ppEqualityEngine = EqualityEngine::new(
                env,
                &base.base.userContext(),
                &format!("{name}pp"),
                None,
                true,
                true,
            );
            let d_ppFacts = CDList::new(&base.base.userContext(), None, None);
            let d_rewriter = Rc::new(TheoryArraysRewriter::new(&nm, Some(&env.getRewriter())));
            let d_state = Rc::new(TheoryState_data::new(env, &valuation));
            let theory: Weak<dyn Theory> = this.clone();
            let state: Weak<dyn TheoryState> = Rc::downgrade(&d_state) as Weak<dyn TheoryState>;
            let d_im = Rc::new(InferenceManager::new(env, &theory, &state));
            let im: Weak<dyn TheoryInferenceManager> =
                Rc::downgrade(&d_im) as Weak<dyn TheoryInferenceManager>;
            let context = base.base.context();
            let d_mayEqualEqualityEngine =
                EqualityEngine::new(env, &context, &format!("{name}mayEqual"), None, true, true);
            let d_notify = Rc::new(NotifyClass::new(this));
            let d_checker = Rc::new(ArraysProofRuleChecker::new(&nm));
            let d_infoMap = ArrayInfo::new(&sr, &context, Some(name));
            let d_constReadsContext = Context::new();
            let d_contextPopper = ContextPopper::new(&context, &d_constReadsContext);
            let d_dstrat = Rc::new(TheoryArraysDecisionStrategy::new(this));

            let d_true = nm.mkConst(&true);
            let d_false = nm.mkConst(&false);

            // The preprocessing congruence kinds
            d_ppEqualityEngine.addFunctionKind(Kind::SELECT, false, false);
            d_ppEqualityEngine.addFunctionKind(Kind::STORE, false, false);

            // indicate we are using the default theory state object, and the arrays
            // inference manager
            base.setTheoryState(state);
            base.setInferenceManager(im);
            Self {
                d_true,
                d_false,
                d_numRow,
                d_numExt,
                d_numProp,
                d_numNonLinear,
                d_numSharedArrayVarSplits,
                d_ppEqualityEngine,
                d_ppFacts,
                d_rewriter,
                d_state,
                d_im,
                d_mayEqualEqualityEngine,
                d_notify,
                d_checker,
                d_infoMap,
                d_mergeQueue: CDQueue::new(&context, None, None),
                d_mergeInProgress: Cell::new(false),
                d_RowQueue: CDQueue::new(&context, None, None),
                d_RowAlreadyAdded: CDHashSet::new(&base.base.userContext()),
                d_sharedArrays: CDHashSet::new(&context),
                d_sharedTerms: CDO::new(&context, Some(&false)),
                d_constReads: RefCell::new(HashMap::default()),
                d_reads: CDList::new(&context, None, None),
                d_constReadsList: CDList::new(&context, None, None),
                d_constReadsContext,
                d_contextPopper,
                d_decisionRequests: CDQueue::new(&context, None, None),
                d_permRef: CDList::new(&context, None, None),
                d_defValues: CDHashMap::new(&context),
                d_dstrat,
                d_dstratInit: Cell::new(false),
                base,
            }
        })
    }

    fn ee(&self) -> Rc<EqualityEngine> {
        self.base.ee()
    }

    /////////////////////////////////////////////////////////////////////////////
    // PREPROCESSING
    /////////////////////////////////////////////////////////////////////////////

    fn ppDisequal(&self, a: &TNode, b: &TNode) -> bool {
        let termsExist = self.d_ppEqualityEngine.hasTerm(a) && self.d_ppEqualityEngine.hasTerm(b);
        Assert!(
            !termsExist
                || !a.isConst()
                || !b.isConst()
                || a == b
                || self.d_ppEqualityEngine.areDisequal(a, b, false)
        );
        (termsExist && self.d_ppEqualityEngine.areDisequal(a, b, false))
            || self.base.base.rewrite(&a.eqNode(b)) == self.d_false
    }

    fn solveWrite(&self, term: &TNode, solve1: bool, solve2: bool, ppCheck: bool) -> Node {
        if !solve1 {
            return Node::from(term);
        }
        if term[0].getKind() != Kind::STORE && term[1].getKind() != Kind::STORE {
            return Node::from(term);
        }
        let mut left = term[0].clone();
        let mut right = term[1].clone();
        let mut leftWrites: i32 = 0;
        let mut rightWrites: i32 = 0;

        // Count nested writes
        let mut e1 = left.clone();
        while e1.getKind() == Kind::STORE {
            leftWrites += 1;
            e1 = e1[0].clone();
        }

        let mut e2 = right.clone();
        while e2.getKind() == Kind::STORE {
            rightWrites += 1;
            e2 = e2[0].clone();
        }

        if rightWrites > leftWrites {
            std::mem::swap(&mut left, &mut right);
            std::mem::swap(&mut leftWrites, &mut rightWrites);
        }

        let nm = self.base.base.nodeManager();
        if rightWrites == 0 {
            if e1 != e2 {
                return Node::from(term);
            }
            // write(store, index_0, v_0, index_1, v_1, ..., index_n, v_n) = store IFF
            //
            // read(store, index_n) = v_n &
            // index_{n-1} != index_n -> read(store, index_{n-1}) = v_{n-1} &
            // (index_{n-2} != index_{n-1} & index_{n-2} != index_n) -> read(store,
            // index_{n-2}) = v_{n-2} &
            // ...
            // (index_1 != index_2 & ... & index_1 != index_n) -> read(store, index_1) =
            // v_1 (index_0 != index_1 & index_0 != index_2 & ... & index_0 != index_n)
            // -> read(store, index_0) = v_0
            let mut result = NodeBuilder::new(&nm, Some(Kind::AND));
            let mut write_i = left.clone();
            let mut i = leftWrites - 1;
            while i >= 0 {
                let index_i = write_i[1].clone();

                // build: [index_i /= index_n && index_i /= index_(n-1) &&
                //         ... && index_i /= index_(i+1)] -> read(store, index_i) = v_i
                let mut write_j = left.clone();
                {
                    let mut hyp = NodeBuilder::new(&nm, Some(Kind::AND));
                    let mut j = leftWrites - 1;
                    while j > i {
                        let index_j = write_j[1].clone();
                        if !ppCheck || !self.ppDisequal(&index_i, &index_j) {
                            let hyp2 = index_i.eqNode(&index_j);
                            hyp.append(hyp2.notNode());
                        }
                        write_j = write_j[0].clone();
                        j -= 1;
                    }

                    let mut r1 = nm.mkNode(Kind::SELECT, &[Node::from(&e1), Node::from(&index_i)]);
                    let mut conc = r1.eqNode(&write_i[2]);
                    if hyp.getNumChildren() != 0 {
                        if hyp.getNumChildren() == 1 {
                            conc = hyp.getChild(0).impNode(&conc);
                        } else {
                            r1 = hyp.constructNode();
                            conc = r1.impNode(&conc);
                        }
                    }

                    // And into result
                    result.append(conc);

                    // Prepare for next iteration
                    write_i = write_i[0].clone();
                }
                i -= 1;
            }
            Assert!(result.getNumChildren() > 0);
            if result.getNumChildren() == 1 {
                return result.getChild(0);
            }
            result.constructNode()
        } else {
            if !solve2 {
                return Node::from(term);
            }
            // eikon: d_solveWrite2 is false, so ppRewrite never asks for
            // this case
            Unreachable!();
        }
    }

    /////////////////////////////////////////////////////////////////////////////
    // T-PROPAGATION / REGISTRATION
    /////////////////////////////////////////////////////////////////////////////

    /// Should be called to propagate the literal.
    fn propagateLit(&self, literal: &TNode) -> bool {
        // If already in conflict, no more propagation
        if self.d_state.isInConflict() {
            return false;
        }

        let ok = self.getOutputChannel().propagate(literal);
        if !ok {
            self.d_state.notifyInConflict();
        }
        ok
    }

    /// Stores in d_infoMap the following information for each term a of type
    /// array:
    ///
    ///    - all i, such that there exists a term a[i] or a = store(b i v)
    ///      (i.e. all indices it is being read atl; store(b i v) is implicitly
    ///      read at position i due to the implicit axiom store(b i v)[i] = v )
    ///
    ///    - all the stores a is congruent to (this information is context
    ///      dependent)
    ///
    ///    - all store terms of the form store (a i v) (i.e. in which a appears
    ///      directly; this is invariant because no new store terms are created)
    ///
    /// Note: completeness depends on having pre-register called on all the
    ///       input terms before starting to instantiate lemmas.
    ///
    /// Helper for preRegisterTerm, also used internally
    fn preRegisterTermInternal(&self, node: &TNode) {
        if self.d_state.isInConflict() {
            return;
        }
        let nk = node.getKind();
        if nk == Kind::EQUAL {
            // Add the trigger for equality
            // NOTE: note that if the equality is true or false already, it might not be
            // added
            self.d_state.addEqualityEngineTriggerPredicate(node);
            return;
        }
        // add to equality engine and the may equality engine
        let nodeType = node.getType(None);
        if nodeType.isArray() {
            // index type should not be an array, otherwise we throw a logic exception
            if nodeType.getArrayIndexType().isArray() {
                throw!(LogicException::new(format!(
                    "Arrays cannot be indexed by array types, offending array type is {}",
                    nodeType.toString()
                )));
            }
            self.d_mayEqualEqualityEngine.addTerm(node);
        }
        let ee = self.ee();
        if ee.hasTerm(node) {
            // Notice that array terms may be added to its equality engine before
            // being preregistered in the central equality engine architecture.
            // Prior to this, an assertion in this case was:
            // Assert(nk != Kind::SELECT
            //         || d_isPreRegistered.find(node) != d_isPreRegistered.end());
            return;
        }
        ee.addTerm(node);

        match node.getKind() {
            Kind::SELECT => {
                // Reads
                let store = ee.getRepresentative(&node[0]);

                // The may equal needs the store
                self.d_mayEqualEqualityEngine.addTerm(&store);

                Assert!(ee.getRepresentative(&store) == store);
                self.d_infoMap.addIndex(&store, &node[1]);

                // Synchronize d_constReadsContext with SAT context
                let context = self.base.base.context();
                Assert!(self.d_constReadsContext.getLevel() <= context.getLevel());
                while self.d_constReadsContext.getLevel() < context.getLevel() {
                    self.d_constReadsContext.push();
                }

                // Record read in sharing data structure
                let index = ee.getRepresentative(&node[1]);
                if index.isConst() {
                    let found = self.d_constReads.borrow().get(&index).cloned();
                    let temp = match found {
                        None => {
                            let temp =
                                Rc::new(CTNodeList::new(&self.d_constReadsContext, None, None));
                            self.d_constReads
                                .borrow_mut()
                                .insert(Node::from(&index), temp.clone());
                            temp
                        }
                        Some(temp) => temp,
                    };
                    temp.push_back(node);
                    self.d_constReadsList.push_back(node);
                } else {
                    self.d_reads.push_back(node);
                }

                self.checkRowForIndex(&node[1], &store);
            }
            Kind::STORE => {
                let a = ee.getRepresentative(&node[0]);

                if node.isConst() {
                    // Can't use d_mayEqualEqualityEngine to merge node with a because they
                    // are both constants, so just set the default value manually for node.
                    Assert!(a == node[0]);
                    self.d_mayEqualEqualityEngine.addTerm(node);
                    Assert!(self.d_mayEqualEqualityEngine.getRepresentative(node) == *node);
                    Assert!(self.d_mayEqualEqualityEngine.getRepresentative(&a) == a);
                    let it = self.d_defValues.find(&Node::from(&a));
                    Assert!(it.is_some());
                    let defValue = it.expect("a default value").get().clone();
                    self.d_defValues.insert(&Node::from(node), &defValue);
                } else {
                    let eq = node.eqNode(&a);
                    self.d_mayEqualEqualityEngine
                        .assertEquality(&eq, true, &self.d_true);
                    Assert!(self.d_mayEqualEqualityEngine.consistent());
                }

                let i = node[1].clone();
                let v = node[2].clone();
                let nm = self.base.base.nodeManager();
                let ni = nm.mkNode(Kind::SELECT, &[Node::from(node), Node::from(&i)]);
                if !ee.hasTerm(&ni) {
                    self.preRegisterTermInternal(&ni);
                }
                // Apply RIntro1 Rule
                self.d_im.assertInference(
                    &ni.eqNode(&v),
                    true,
                    InferenceId::ARRAYS_READ_OVER_WRITE_1,
                    &self.d_true,
                    ProofRule::ARRAYS_READ_OVER_WRITE_1,
                );

                self.d_infoMap.addStore(node, node);
                self.d_infoMap.addInStore(&a, node);

                self.checkStore(node);
            }
            Kind::STORE_ALL => {
                let defaultValue = node.getConst::<ArrayStoreAll>().getValue().clone();
                if !defaultValue.isConst() {
                    throw!(LogicException::new(
                        "Array theory solver does not yet support non-constant default values \
                         for arrays"
                    ));
                }
                self.d_infoMap.setConstArr(node, node);
                Assert!(self.d_mayEqualEqualityEngine.getRepresentative(node) == *node);
                self.d_defValues.insert(&Node::from(node), &defaultValue);
                self.setNonLinear(node);
            }
            _ => {
                // Variables etc, already processed above
            }
        }
        // Invariant: preregistered terms are exactly the terms in the equality engine
        // Disabled, see comment above for Kind::EQUAL
        // Assert(d_equalityEngine->hasTerm(node) ||
        // !d_equalityEngine->consistent());
    }

    /////////////////////////////////////////////////////////////////////////////
    // SHARING
    /////////////////////////////////////////////////////////////////////////////

    // Helper for computeCareGraph
    //
    // eikon: two branches return alike, as in cvc5.
    #[allow(clippy::if_same_then_else)]
    fn checkPair(&self, r1: &TNode, r2: &TNode) {
        let ee = self.ee();
        let x = r1[1].clone();
        let y = r2[1].clone();
        Assert!(ee.isTriggerTerm(&x, THEORY_ARRAYS));

        if ee.hasTerm(&x)
            && ee.hasTerm(&y)
            && (ee.areEqual(&x, &y) || ee.areDisequal(&x, &y, false))
        {
            return;
        }

        // If the terms are already known to be equal, we are also in good shape
        if ee.areEqual(r1, r2) {
            return;
        }

        if r1[0] != r2[0] {
            // If arrays are known to be disequal, or cannot become equal, we can
            // continue
            Assert!(
                self.d_mayEqualEqualityEngine.hasTerm(&r1[0])
                    && self.d_mayEqualEqualityEngine.hasTerm(&r2[0])
            );
            if !CVC5_EQUAL!(r1[0].getType(None), r2[0].getType(None))
                || ee.areDisequal(&r1[0], &r2[0], false)
            {
                return;
            } else if !self.d_mayEqualEqualityEngine.areEqual(&r1[0], &r2[0]) {
                return;
            }
        }

        if !ee.isTriggerTerm(&y, THEORY_ARRAYS) {
            return;
        }

        // Get representative trigger terms
        let x_shared = ee.getTriggerTermRepresentative(&x, THEORY_ARRAYS);
        let y_shared = ee.getTriggerTermRepresentative(&y, THEORY_ARRAYS);
        let eqStatusDomain = self
            .base
            .d_valuation
            .getEqualityStatus(&x_shared, &y_shared);
        match eqStatusDomain {
            EQUALITY_TRUE_AND_PROPAGATED => {
                // Should have been propagated to us
                DebugUnhandled!();
            }
            EQUALITY_TRUE => {
                // Missed propagation - need to add the pair so that theory engine can
                // force propagation
            }
            EQUALITY_FALSE_AND_PROPAGATED => {
                // Should have been propagated to us
                DebugUnhandled!();
            }
            EQUALITY_FALSE | EQUALITY_FALSE_IN_MODEL => {
                // This is unlikely, but I think it could happen
                return;
            }
            _ => {
                // Covers EQUALITY_TRUE_IN_MODEL (common case) and EQUALITY_UNKNOWN
            }
        }

        // Add this pair
        self.addCarePair(&x_shared, &y_shared);
    }

    /////////////////////////////////////////////////////////////////////////////
    // MAIN SOLVER
    /////////////////////////////////////////////////////////////////////////////

    fn getSkolem(&self, r#ref: &TNode) -> Node {
        let skolem =
            SkolemCache::getExtIndexSkolem(&self.base.base.nodeManager(), &Node::from(r#ref));

        self.preRegisterTermInternal(&skolem);

        skolem
    }

    fn setNonLinear(&self, a: &TNode) {
        if self.d_infoMap.isNonLinear(a) {
            return;
        }

        self.d_infoMap.setNonLinear(a);
        self.d_numNonLinear.inc();

        let i_a = self.d_infoMap.getIndices(a);
        let st_a = self.d_infoMap.getStores(a);
        let inst_a = self.d_infoMap.getInStores(a);

        let mut it: usize = 0;

        // Propagate non-linearity down chain of stores
        while it < st_a.size() {
            let store = st_a.index(it).clone();
            Assert!(store.getKind() == Kind::STORE);
            self.setNonLinear(&store[0]);
            it += 1;
        }

        // Instantiate ROW lemmas that were ignored before
        let mut it2: usize = 0;
        while it2 < i_a.size() {
            let i = i_a.index(it2).clone();
            it = 0;
            while it < inst_a.size() {
                let store = inst_a.index(it).clone();
                Assert!(store.getKind() == Kind::STORE);
                let j = store[1].clone();
                let c = store[0].clone();
                let lem: RowLemmaType = (store, c, j, i.clone());
                self.queueRowLemma(lem);
                it += 1;
            }
            it2 += 1;
        }
    }

    fn mergeArrays(&self, a: &TNode, b: &TNode) {
        // Note: a is the new representative
        Assert!(a.getType(None).isArray() && b.getType(None).isArray());

        // Preregistration skips array bookkeeping once this theory is in conflict.
        if self.d_state.isInConflict() {
            return;
        }

        if self.d_mergeInProgress.get() {
            // Nested call to mergeArrays, just push on the queue and return
            self.d_mergeQueue.push(&a.eqNode(b));
            return;
        }

        self.d_mergeInProgress.set(true);
        let optLinear = self
            .base
            .base
            .options()
            .borrow()
            .arrays()
            .arraysOptimizeLinear;

        let ee = self.ee();
        let mut a = a.clone();
        let mut b = b.clone();
        // eikon: holds the queued equality whose children `a` and `b` are, as
        // cvc5's local `n` does
        let mut _n: Node;
        loop {
            // Normally, a is its own representative, but it's possible for a to have
            // been merged with another array after it got queued up by the equality
            // engine, so we take its representative to be safe.
            a = ee.getRepresentative(&a);
            Assert!(ee.getRepresentative(&b) == a);

            if optLinear {
                let aNL = self.d_infoMap.isNonLinear(&a);
                let bNL = self.d_infoMap.isNonLinear(&b);
                if aNL {
                    if bNL {
                        // already both marked as non-linear - no need to do anything
                    } else {
                        // Set b to be non-linear
                        self.setNonLinear(&b);
                    }
                } else if bNL {
                    // Set a to be non-linear
                    self.setNonLinear(&a);
                } else {
                    // Check for new non-linear arrays
                    let astores = self.d_infoMap.getStores(&a);
                    let bstores = self.d_infoMap.getStores(&b);
                    Assert!(astores.size() <= 1 && bstores.size() <= 1);
                    if astores.size() > 0 && bstores.size() > 0 {
                        self.setNonLinear(&a);
                        self.setNonLinear(&b);
                    }
                }
            }

            let constArrA = self.d_infoMap.getConstArr(&a);
            let constArrB = self.d_infoMap.getConstArr(&b);
            if constArrA.isNull() {
                if !constArrB.isNull() {
                    self.d_infoMap.setConstArr(&a, &constArrB);
                }
            } else if !constArrB.isNull() && constArrA != constArrB {
                self.conflict(&constArrA, &constArrB);
            }

            let mut mayRepA = self.d_mayEqualEqualityEngine.getRepresentative(&a);
            let mayRepB = self.d_mayEqualEqualityEngine.getRepresentative(&b);

            // If a and b have different default values associated with their mayequal
            // equivalence classes, things get complicated.  Similarly, if two mayequal
            // equivalence classes have different constant representatives, it's not
            // clear what to do. - disallow these cases for now.  -Clark
            let it = self.d_defValues.find(&Node::from(&mayRepA));
            let it2 = self.d_defValues.find(&Node::from(&mayRepB));
            let mut defValue = Node::null();

            if let Some(it) = it {
                defValue = it.get().clone();
                if it2.is_some_and(|it2| defValue != *it2.get())
                    || (mayRepA.isConst() && mayRepB.isConst() && mayRepA != mayRepB)
                {
                    throw!(LogicException::new(
                        "Array theory solver does not yet support write-chains connecting two \
                         different constant arrays"
                    ));
                }
            } else if let Some(it2) = it2 {
                defValue = it2.get().clone();
            }
            let eq = a.eqNode(&b);
            self.d_mayEqualEqualityEngine
                .assertEquality(&eq, true, &self.d_true);
            Assert!(self.d_mayEqualEqualityEngine.consistent());
            if !defValue.isNull() {
                mayRepA = self.d_mayEqualEqualityEngine.getRepresentative(&a);
                self.d_defValues.insert(&Node::from(&mayRepA), &defValue);
            }

            self.checkRowLemmas(&a, &b);
            self.checkRowLemmas(&b, &a);

            // merge info adds the list of the 2nd argument to the first
            self.d_infoMap.mergeInfo(&a, &b);

            // If no more to do, break
            if self.d_state.isInConflict() || self.d_mergeQueue.empty() {
                break;
            }

            // Otherwise, prepare for next iteration
            _n = self.d_mergeQueue.front().clone();
            a = _n[0].clone();
            b = _n[1].clone();
            self.d_mergeQueue.pop();
        }
        self.d_mergeInProgress.set(false);
    }

    fn checkStore(&self, a: &TNode) {
        Assert!(a.getType(None).isArray());
        Assert!(a.getKind() == Kind::STORE);
        let b = a[0].clone();
        let i = a[1].clone();

        let brep = self.ee().getRepresentative(&b);

        if !self
            .base
            .base
            .options()
            .borrow()
            .arrays()
            .arraysOptimizeLinear
            || self.d_infoMap.isNonLinear(&brep)
        {
            let js = self.d_infoMap.getIndices(&brep);
            let mut it: usize = 0;
            while it < js.size() {
                let j = js.index(it).clone();
                it += 1;
                if i == j {
                    continue;
                }
                let lem: RowLemmaType = (a.clone(), b.clone(), i.clone(), j);
                self.queueRowLemma(lem);
            }
        }
    }

    fn checkRowForIndex(&self, i: &TNode, a: &TNode) {
        Assert!(a.getType(None).isArray());
        Assert!(self.ee().getRepresentative(a) == *a);

        let constArr = self.d_infoMap.getConstArr(a);
        if !constArr.isNull() {
            let defValue = constArr.getConst::<ArrayStoreAll>().getValue().clone();
            let selConst = self
                .base
                .base
                .nodeManager()
                .mkNode(Kind::SELECT, &[Node::from(&constArr), Node::from(i)]);
            if !self.ee().hasTerm(&selConst) {
                self.preRegisterTermInternal(&selConst);
            }
            // not currently supported in proofs, use TRUST
            self.d_im.assertInference(
                &selConst.eqNode(&defValue),
                true,
                InferenceId::ARRAYS_CONST_ARRAY_DEFAULT,
                &self.d_true,
                ProofRule::TRUST,
            );
        }

        let stores = self.d_infoMap.getStores(a);
        let instores = self.d_infoMap.getInStores(a);
        let mut it: usize = 0;

        while it < stores.size() {
            let store = stores.index(it).clone();
            it += 1;
            Assert!(store.getKind() == Kind::STORE);
            let j = store[1].clone();
            if *i == j {
                continue;
            }
            let lem: RowLemmaType = (store.clone(), store[0].clone(), j, i.clone());
            self.queueRowLemma(lem);
        }

        if !self
            .base
            .base
            .options()
            .borrow()
            .arrays()
            .arraysOptimizeLinear
            || self.d_infoMap.isNonLinear(a)
        {
            it = 0;
            while it < instores.size() {
                let instore = instores.index(it).clone();
                it += 1;
                Assert!(instore.getKind() == Kind::STORE);
                let j = instore[1].clone();
                if *i == j {
                    continue;
                }
                let lem: RowLemmaType = (instore.clone(), instore[0].clone(), j, i.clone());
                self.queueRowLemma(lem);
            }
        }
    }

    // a just became equal to b
    // look for new ROW lemmas
    fn checkRowLemmas(&self, a: &TNode, b: &TNode) {
        let i_a = self.d_infoMap.getIndices(a);
        let mut it: usize = 0;
        let constArr = self.d_infoMap.getConstArr(b);
        if !constArr.isNull() {
            while it < i_a.size() {
                let i = i_a.index(it).clone();
                let selConst = self
                    .base
                    .base
                    .nodeManager()
                    .mkNode(Kind::SELECT, &[Node::from(&constArr), Node::from(&i)]);
                if !self.ee().hasTerm(&selConst) {
                    self.preRegisterTermInternal(&selConst);
                }
                it += 1;
            }
        }

        let st_b = self.d_infoMap.getStores(b);
        let inst_b = self.d_infoMap.getInStores(b);
        let mut its: usize;

        it = 0;
        while it < i_a.size() {
            let i = i_a.index(it).clone();
            its = 0;
            while its < st_b.size() {
                let store = st_b.index(its).clone();
                Assert!(store.getKind() == Kind::STORE);
                let j = store[1].clone();
                let c = store[0].clone();
                let lem: RowLemmaType = (store, c, j, i.clone());
                self.queueRowLemma(lem);
                its += 1;
            }
            it += 1;
        }

        if !self
            .base
            .base
            .options()
            .borrow()
            .arrays()
            .arraysOptimizeLinear
            || self.d_infoMap.isNonLinear(b)
        {
            it = 0;
            while it < i_a.size() {
                let i = i_a.index(it).clone();
                its = 0;
                while its < inst_b.size() {
                    let store = inst_b.index(its).clone();
                    Assert!(store.getKind() == Kind::STORE);
                    let j = store[1].clone();
                    let c = store[0].clone();
                    let lem: RowLemmaType = (store, c, j, i.clone());
                    self.queueRowLemma(lem);
                    its += 1;
                }
                it += 1;
            }
        }
    }

    fn propagateRowLemma(&self, lem: &RowLemmaType) {
        let (a, b, i, j) = lem;

        Assert!(a.getType(None).isArray() && b.getType(None).isArray());
        let ee = self.ee();
        if ee.areEqual(a, b) || ee.areEqual(i, j) {
            return;
        }

        let nm = self.base.base.nodeManager();
        let aj = nm.mkNode(Kind::SELECT, &[Node::from(a), Node::from(j)]);
        let bj = nm.mkNode(Kind::SELECT, &[Node::from(b), Node::from(j)]);

        // Try to avoid introducing new read terms: track whether these already exist
        let ajExists = ee.hasTerm(&aj);
        let bjExists = ee.hasTerm(&bj);
        let bothExist = ajExists && bjExists;

        // If propagating, check propagations
        //
        // eikon: `--arrays-prop` is 2 in safe mode, so prop > 0 and prop > 1.
        if ee.areDisequal(i, j, true) {
            let aj_eq_bj = aj.eqNode(&bj);
            let reason = if i.isConst() && j.isConst() {
                self.d_true.clone()
            } else {
                i.eqNode(j).notNode()
            };
            self.d_permRef.push_back(&reason);
            if !ajExists {
                self.preRegisterTermInternal(&aj);
            }
            if !bjExists {
                self.preRegisterTermInternal(&bj);
            }
            self.d_im.assertInference(
                &aj_eq_bj,
                true,
                InferenceId::ARRAYS_READ_OVER_WRITE,
                &reason,
                ProofRule::ARRAYS_READ_OVER_WRITE,
            );
            self.d_numProp.inc();
            return;
        }
        if bothExist && ee.areDisequal(&aj, &bj, true) {
            let reason = if aj.isConst() && bj.isConst() {
                self.d_true.clone()
            } else {
                aj.eqNode(&bj).notNode()
            };
            let j_eq_i = j.eqNode(i);
            self.d_im.assertInference(
                &j_eq_i,
                true,
                InferenceId::ARRAYS_READ_OVER_WRITE_CONTRA,
                &reason,
                ProofRule::ARRAYS_READ_OVER_WRITE_CONTRA,
            );
            self.d_numProp.inc();
        }
    }

    fn queueRowLemma(&self, lem: RowLemmaType) {
        if self.d_state.isInConflict() || self.d_RowAlreadyAdded.contains(&lem) {
            return;
        }
        let (a, b, i, j) = &lem;

        Assert!(a.getType(None).isArray() && b.getType(None).isArray());
        let ee = self.ee();
        if ee.areEqual(a, b) || ee.areEqual(i, j) {
            return;
        }

        let nm = self.base.base.nodeManager();
        let aj = nm.mkNode(Kind::SELECT, &[Node::from(a), Node::from(j)]);
        let bj = nm.mkNode(Kind::SELECT, &[Node::from(b), Node::from(j)]);

        // Try to avoid introducing new read terms: track whether these already exist
        let ajExists = ee.hasTerm(&aj);
        let bjExists = ee.hasTerm(&bj);
        let bothExist = ajExists && bjExists;

        // If propagating, check propagations
        //
        // eikon: `--arrays-prop` is 2 in safe mode.
        self.propagateRowLemma(&lem);

        // Prefer equality between indexes so as not to introduce new read terms
        if self
            .base
            .base
            .options()
            .borrow()
            .arrays()
            .arraysEagerIndexSplitting
            && !bothExist
            && !ee.areDisequal(i, j, false)
        {
            let i_eq_j = self.base.d_valuation.ensureLiteral(&i.eqNode(j)); // TODO: think about this
            self.getOutputChannel().preferPhase(&i_eq_j, true);
            self.d_decisionRequests.push(&i_eq_j);
        }

        // TODO: maybe add triggers here

        // eikon: `--arrays-eager-lemmas` is false in safe mode.
        if bothExist {
            // Make sure that any terms introduced by rewriting are appropriately stored
            // in the equality database
            let aj2 = self.base.base.rewrite(&aj);
            if aj != aj2 {
                if !ajExists {
                    self.preRegisterTermInternal(&aj);
                }
                if !ee.hasTerm(&aj2) {
                    self.preRegisterTermInternal(&aj2);
                }
                self.d_im.assertInference(
                    &aj.eqNode(&aj2),
                    true,
                    InferenceId::ARRAYS_EQ_TAUTOLOGY,
                    &self.d_true,
                    ProofRule::MACRO_SR_PRED_INTRO,
                );
            }
            let bj2 = self.base.base.rewrite(&bj);
            if bj != bj2 {
                if !bjExists {
                    self.preRegisterTermInternal(&bj);
                }
                if !ee.hasTerm(&bj2) {
                    self.preRegisterTermInternal(&bj2);
                }
                self.d_im.assertInference(
                    &bj.eqNode(&bj2),
                    true,
                    InferenceId::ARRAYS_EQ_TAUTOLOGY,
                    &self.d_true,
                    ProofRule::MACRO_SR_PRED_INTRO,
                );
            }
            if aj2 == bj2 {
                return;
            }

            // construct lemma
            let eq1 = aj2.eqNode(&bj2);
            let eq1_r = self.base.base.rewrite(&eq1);
            if eq1_r == self.d_true {
                if !ee.hasTerm(&aj2) {
                    self.preRegisterTermInternal(&aj2);
                }
                if !ee.hasTerm(&bj2) {
                    self.preRegisterTermInternal(&bj2);
                }
                self.d_im.assertInference(
                    &eq1,
                    true,
                    InferenceId::ARRAYS_EQ_TAUTOLOGY,
                    &self.d_true,
                    ProofRule::MACRO_SR_PRED_INTRO,
                );
                return;
            }

            let eq2 = i.eqNode(j);
            let eq2_r = self.base.base.rewrite(&eq2);
            if eq2_r == self.d_true {
                self.d_im.assertInference(
                    &eq2,
                    true,
                    InferenceId::ARRAYS_EQ_TAUTOLOGY,
                    &self.d_true,
                    ProofRule::MACRO_SR_PRED_INTRO,
                );
                return;
            }

            let _lemma = nm.mkNode(Kind::OR, &[eq2_r, eq1_r]);

            self.d_RowAlreadyAdded.insert(&lem);
            // use non-rewritten nodes
            // Use notEq2 to ensure deterministic node ID assignments
            let notEq2 = eq2.notNode();
            self.d_im.arrayLemma(
                &aj.eqNode(&bj),
                InferenceId::ARRAYS_READ_OVER_WRITE,
                &notEq2,
                ProofRule::ARRAYS_READ_OVER_WRITE,
                None,
            );
            self.d_numRow.inc();
        } else {
            self.d_RowQueue.push(&lem);
        }
    }

    /// get the next decision request
    ///
    /// If the "arrays-eager-index" option is enabled, then whenever a
    /// read-over-write lemma is generated, a decision request is also generated
    /// for the comparison between the indexes that appears in the lemma.
    fn getNextDecisionRequest(&self) -> Node {
        if !self.d_decisionRequests.empty() {
            let n = self.d_decisionRequests.front().clone();
            self.d_decisionRequests.pop();
            return n;
        }
        Node::null()
    }

    fn dischargeLemmas(&self) -> bool {
        let mut lemmasAdded = false;
        let sz = self.d_RowQueue.size();
        for _count in 0..sz {
            let l: RowLemmaType = self.d_RowQueue.front().clone();
            self.d_RowQueue.pop();
            if self.d_RowAlreadyAdded.contains(&l) {
                continue;
            }

            let (a, b, i, j) = &l;
            Assert!(a.getType(None).isArray() && b.getType(None).isArray());

            let nm = self.base.base.nodeManager();
            let ee = self.ee();
            let aj = nm.mkNode(Kind::SELECT, &[Node::from(a), Node::from(j)]);
            let bj = nm.mkNode(Kind::SELECT, &[Node::from(b), Node::from(j)]);
            let ajExists = ee.hasTerm(&aj);
            let bjExists = ee.hasTerm(&bj);

            // Check for redundant lemma
            // TODO: more checks possible (i.e. check d_RowAlreadyAdded in context)
            if !ee.hasTerm(i)
                || !ee.hasTerm(j)
                || ee.areEqual(i, j)
                || !ee.hasTerm(a)
                || !ee.hasTerm(b)
                || ee.areEqual(a, b)
                || (ajExists && bjExists && ee.areEqual(&aj, &bj))
            {
                continue;
            }

            // eikon: `--arrays-prop` is 2 in safe mode.
            self.propagateRowLemma(&l);
            if self.d_state.isInConflict() {
                return true;
            }

            // Make sure that any terms introduced by rewriting are appropriately stored
            // in the equality database
            let aj2 = self.base.base.rewrite(&aj);
            if aj != aj2 {
                if !ajExists {
                    self.preRegisterTermInternal(&aj);
                }
                if !ee.hasTerm(&aj2) {
                    self.preRegisterTermInternal(&aj2);
                }
                self.d_im.assertInference(
                    &aj.eqNode(&aj2),
                    true,
                    InferenceId::ARRAYS_EQ_TAUTOLOGY,
                    &self.d_true,
                    ProofRule::MACRO_SR_PRED_INTRO,
                );
            }
            let bj2 = self.base.base.rewrite(&bj);
            if bj != bj2 {
                if !bjExists {
                    self.preRegisterTermInternal(&bj);
                }
                if !ee.hasTerm(&bj2) {
                    self.preRegisterTermInternal(&bj2);
                }
                self.d_im.assertInference(
                    &bj.eqNode(&bj2),
                    true,
                    InferenceId::ARRAYS_EQ_TAUTOLOGY,
                    &self.d_true,
                    ProofRule::MACRO_SR_PRED_INTRO,
                );
            }
            if aj2 == bj2 {
                continue;
            }

            // construct lemma
            let eq1 = aj2.eqNode(&bj2);
            let eq1_r = self.base.base.rewrite(&eq1);
            if eq1_r == self.d_true {
                if !ee.hasTerm(&aj2) {
                    self.preRegisterTermInternal(&aj2);
                }
                if !ee.hasTerm(&bj2) {
                    self.preRegisterTermInternal(&bj2);
                }
                self.d_im.assertInference(
                    &eq1,
                    true,
                    InferenceId::ARRAYS_EQ_TAUTOLOGY,
                    &self.d_true,
                    ProofRule::MACRO_SR_PRED_INTRO,
                );
                continue;
            }

            let eq2 = i.eqNode(j);
            let eq2_r = self.base.base.rewrite(&eq2);
            if eq2_r == self.d_true {
                self.d_im.assertInference(
                    &eq2,
                    true,
                    InferenceId::ARRAYS_EQ_TAUTOLOGY,
                    &self.d_true,
                    ProofRule::MACRO_SR_PRED_INTRO,
                );
                continue;
            }

            let _lem = nm.mkNode(Kind::OR, &[eq2_r, eq1_r]);

            self.d_RowAlreadyAdded.insert(&l);
            // use non-rewritten nodes, theory preprocessing will rewrite
            // Use notEq2 to ensure deterministic node ID assignments
            let notEq2 = eq2.notNode();
            self.d_im.arrayLemma(
                &aj.eqNode(&bj),
                InferenceId::ARRAYS_READ_OVER_WRITE,
                &notEq2,
                ProofRule::ARRAYS_READ_OVER_WRITE,
                None,
            );
            self.d_numRow.inc();
            lemmasAdded = true;
            // eikon: `--arrays-reduce-sharing` is false in safe mode.
        }
        lemmasAdded
    }

    /// Conflict when merging constants
    fn conflict(&self, a: &TNode, b: &TNode) {
        self.d_im.conflictEqConstantMerge(a, b);
    }
}

/// eikon: the constructor that `TheoryEngine::addTheory` calls.
impl TheoryClass for TheoryArrays {
    fn new(env: &Rc<Env>, out: &Rc<dyn OutputChannel>, valuation: Valuation) -> Rc<Self> {
        TheoryArrays::new(env, out, valuation, None)
    }
}

impl Theory for TheoryArrays {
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
        esi.d_name = format!("{}ee", self.base.d_instanceName);
        esi.d_notifyNewClass = true;
        esi.d_notifyMerge = true;
        true
    }

    /// finish initialization
    fn finishInit(&self) {
        let ee = self.ee();

        // The kinds we are treating as function application in congruence
        ee.addFunctionKind(Kind::SELECT, false, false);
        if d_ccStore {
            ee.addFunctionKind(Kind::STORE, false, false);
        }
    }
    //--------------------------------- end initialization

    fn identify(&self) -> String {
        String::from("TheoryArrays")
    }

    /////////////////////////////////////////////////////////////////////////////
    // PREPROCESSING
    /////////////////////////////////////////////////////////////////////////////

    fn ppAssert(&self, tin: &TrustNode, outSubstitutions: &TrustSubstitutionMap) -> bool {
        let r#in = tin.getNode();
        match r#in.getKind() {
            Kind::EQUAL => {
                self.d_ppFacts.push_back(&r#in);
                self.d_ppEqualityEngine.assertEquality(&r#in, true, &r#in);
                if r#in[0].isVar() && self.base.d_valuation.isLegalElimination(&r#in[0], &r#in[1]) {
                    outSubstitutions.addSubstitutionSolved(&r#in[0], &r#in[1], tin);
                    return true;
                }
                if r#in[1].isVar() && self.base.d_valuation.isLegalElimination(&r#in[1], &r#in[0]) {
                    outSubstitutions.addSubstitutionSolved(&r#in[1], &r#in[0], tin);
                    return true;
                }
            }
            Kind::NOT => {
                self.d_ppFacts.push_back(&r#in);
                if r#in[0].getKind() == Kind::EQUAL {
                    self.d_ppEqualityEngine
                        .assertEquality(&r#in[0], false, &r#in);
                }
            }
            _ => {}
        }
        false
    }

    fn ppRewrite(&self, term: &TNode, _lems: &mut Vec<SkolemLemma>) -> TrustNode {
        // first, check for logic exceptions
        let k = term.getKind();
        // eikon: `--arrays-exp` is not in eikon (it is expert), so this check
        // always applies.
        if k == Kind::STORE_ALL {
            throw!(LogicException::new(format!(
                "Term of kind `{}` not supported in default mode.",
                k.toString()
            )));
        }
        if !d_preprocess {
            return TrustNode::null();
        }
        self.d_ppEqualityEngine.addTerm(term);
        let nm = self.base.base.nodeManager();
        let mut ret = Node::null();
        // Note that we do not simplify select(store(a,i,v),j) to select(a,j) based
        // on top-level disequalities i != j. This method is also applied to lemmas,
        // and doing so would preprocess the read-over-write lemma
        //   i = j OR select(store(a,i,v),j) = select(a,j)
        // to true, whereas this solver relies on that lemma to constrain the term
        // select(store(a,i,v),j), which it may have introduced internally. This
        // leads to incorrect "sat" answers (see issue #13215). The cases where i
        // and j are disequal by rewriting are already handled by the rewriter.
        match k {
            Kind::STORE => {
                // store(store(a,i,v),j,w) = store(store(a,j,w),i,v)
                //    IF i != j and j comes before i in the ordering
                if term[0].getKind() == Kind::STORE
                    && (term[1] < term[0][1])
                    && self.ppDisequal(&term[1], &term[0][1])
                {
                    let inner = nm.mkNode(
                        Kind::STORE,
                        &[
                            Node::from(&term[0][0]),
                            Node::from(&term[1]),
                            Node::from(&term[2]),
                        ],
                    );
                    let outer = nm.mkNode(
                        Kind::STORE,
                        &[inner, Node::from(&term[0][1]), Node::from(&term[0][2])],
                    );
                    ret = outer;
                }
            }
            Kind::EQUAL => {
                ret = self.solveWrite(term, d_solveWrite, d_solveWrite2, true);
            }
            _ => {}
        }
        if !ret.isNull() && ret != *term {
            return TrustNode::mkTrustRewrite(&Node::from(term), &ret, None);
        }
        TrustNode::null()
    }

    /////////////////////////////////////////////////////////////////////////////
    // T-PROPAGATION / REGISTRATION
    /////////////////////////////////////////////////////////////////////////////

    fn preRegisterTerm(&self, node: &TNode) {
        self.preRegisterTermInternal(node);
        // If we have a select from an array of Bools, mark it as a term that can be
        // propagated. Note: do this here instead of in preRegisterTermInternal to
        // prevent internal select terms from being propagated out (as this results in
        // an assertion failure).
        if node.getKind() == Kind::SELECT && node.getType(None).isBoolean() {
            self.d_state.addEqualityEngineTriggerPredicate(node);
        }
    }

    fn explain(&self, literal: &TNode) -> TrustNode {
        self.d_im.explainLit(literal)
    }

    /////////////////////////////////////////////////////////////////////////////
    // SHARING
    /////////////////////////////////////////////////////////////////////////////

    fn notifySharedTerm(&self, t: &TNode) {
        if t.getType(None).isArray() {
            self.d_sharedArrays.insert(&Node::from(t));
        } else {
            self.d_sharedTerms.set(&true);
        }
    }

    fn computeCareGraph(&self) {
        if self.d_sharedArrays.size() > 0 {
            let shared: Vec<Node> = self.d_sharedArrays.key_begin().iter().cloned().collect();
            for (n1, it1) in shared.iter().enumerate() {
                for it2 in &shared[n1 + 1..] {
                    if !CVC5_EQUAL!(it1.getType(None), it2.getType(None)) {
                        continue;
                    }
                    let eqStatusArr = self.getEqualityStatus(it1, it2);
                    if eqStatusArr != EQUALITY_UNKNOWN {
                        continue;
                    }
                    Assert!(self.base.d_valuation.getEqualityStatus(it1, it2) == EQUALITY_UNKNOWN);
                    self.addCarePair(it1, it2);
                    self.d_numSharedArrayVarSplits.inc();
                    return;
                }
            }
        }
        if *self.d_sharedTerms.get() {
            let context = self.base.base.context();
            // Synchronize d_constReadsContext with SAT context
            Assert!(self.d_constReadsContext.getLevel() <= context.getLevel());
            while self.d_constReadsContext.getLevel() < context.getLevel() {
                self.d_constReadsContext.push();
            }

            // Go through the read terms and see if there are any to split on

            // Give constReadsContext a push so that all the work it does here is erased
            // - models can change if context changes at all The context is popped at
            // the end.  If this loop is interrupted for some reason, we have to make
            // sure the context still gets popped or the solver will be in an
            // inconsistent state
            self.d_constReadsContext.push();
            let ee = self.ee();
            let size = self.d_reads.size();
            for i in 0..size {
                let r1 = self.d_reads.index(i).clone();

                Assert!(ee.hasTerm(&r1));
                let x = r1[1].clone();

                if !ee.isTriggerTerm(&x, THEORY_ARRAYS) {
                    continue;
                }
                let mut x_shared = Node::from(&ee.getTriggerTermRepresentative(&x, THEORY_ARRAYS));

                // Get the model value of index and find all reads that read from that
                // same model value: these are the pairs we have to check Also, insert
                // this read in the list at the proper index

                if !x_shared.isConst() {
                    x_shared = self.base.d_valuation.getCandidateModelValue(&x_shared);
                }
                if !x_shared.isNull() {
                    let found = self.d_constReads.borrow().get(&x_shared).cloned();
                    let temp = match found {
                        None => {
                            // This is the only x_shared with this model value - no need to create
                            // any splits
                            let temp =
                                Rc::new(CTNodeList::new(&self.d_constReadsContext, None, None));
                            self.d_constReads
                                .borrow_mut()
                                .insert(x_shared.clone(), temp.clone());
                            temp
                        }
                        Some(temp) => {
                            let mut j = 0;
                            while j < temp.size() {
                                let r2 = temp.index(j).clone();
                                self.checkPair(&r1, &r2);
                                j += 1;
                            }
                            temp
                        }
                    };
                    temp.push_back(&r1);
                } else {
                    // We don't know the model value for x.  Just do brute force examination
                    // of all pairs of reads. Note that we have to loop over *all* reads
                    // here, not just subsequent reads, because there may be an earlier read
                    // that *does* have a model value.  So if we don't check here, the two
                    // reads won't get compared.
                    for j in 0..size {
                        let r2 = self.d_reads.index(j).clone();
                        Assert!(ee.hasTerm(&r2));
                        self.checkPair(&r1, &r2);
                    }
                    let mut j = 0;
                    while j < self.d_constReadsList.size() {
                        let r2 = self.d_constReadsList.index(j).clone();
                        Assert!(ee.hasTerm(&r2));
                        self.checkPair(&r1, &r2);
                        j += 1;
                    }
                }
            }
            self.d_constReadsContext.pop();
        }
    }

    /////////////////////////////////////////////////////////////////////////////
    // MODEL GENERATION
    /////////////////////////////////////////////////////////////////////////////

    /// Collect model values in m based on the relevant terms given by termSet
    fn collectModelValues(&self, m: &dyn TheoryModel, termSet: &BTreeSet<Node>) -> bool {
        // termSet contains terms appearing in assertions and shared terms, and also
        // includes additional reads due to the RIntro1 and RIntro2 rules.
        let nm = self.base.base.nodeManager();
        let ee = self.ee();
        // Compute arrays that we need to produce representatives for
        let mut arrays: Vec<Node> = Vec::new();

        for eqc in EqClassesIterator::new(&ee) {
            if !eqc.getType(None).isArray() {
                // not an array, skip
                continue;
            }
            for n in EqClassIterator::new(&eqc, &ee) {
                // If this EC is an array type and it contains something other than STORE
                // nodes, we have to compute a representative explicitly
                if termSet.contains(&n) && n.getKind() != Kind::STORE {
                    arrays.push(n);
                    break;
                }
            }
        }

        // Build a list of all the relevant reads, indexed by the store representative
        let mut selects: BTreeMap<Node, Vec<Node>> = BTreeMap::new();
        for n in termSet {
            // If this term is a select, record that the EC rep of its store parameter
            // is being read from using this term
            if n.getKind() == Kind::SELECT {
                selects
                    .entry(Node::from(&ee.getRepresentative(&n[0])))
                    .or_default()
                    .push(n.clone());
            }
        }

        let mut rep: Node;
        let mut defaultValuesSet = TypeSet::new();

        // Compute all default values already in use
        // if (fullModel) {
        for a in &arrays {
            let nrep = ee.getRepresentative(a);
            self.d_mayEqualEqualityEngine.addTerm(&nrep); // add the term in case it isn't there already
            let mayRep = self.d_mayEqualEqualityEngine.getRepresentative(&nrep);
            if let Some(it) = self.d_defValues.find(&Node::from(&mayRep)) {
                defaultValuesSet.add(&nrep.getType(None).getArrayConstituentType(), &it.get());
            }
        }
        //}

        // Loop through all array equivalence classes that need a representative
        // computed
        // The default values map for arrays not appearing in d_defValues. This map
        // is local to the current model.
        let mut defMap: BTreeMap<Node, Node> = BTreeMap::new();
        for n in &arrays {
            let nrep = ee.getRepresentative(n);

            // if (fullModel) {
            // Compute default value for this array - there is one default value for
            // every mayEqual equivalence class
            let mayRep = self.d_mayEqualEqualityEngine.getRepresentative(&nrep);
            // If this mayEqual EC doesn't have a default value associated, get the next
            // available default value for the associated array element type
            if let Some(it) = self.d_defValues.find(&Node::from(&mayRep)) {
                rep = it.get().clone();
            } else if let Some(itd) = defMap.get(&Node::from(&mayRep)) {
                rep = itd.clone();
            } else {
                let valueType = nrep.getType(None).getArrayConstituentType();
                rep = defaultValuesSet.nextTypeEnum(&valueType);
                if rep.isNull() {
                    let set = defaultValuesSet
                        .getSet(&valueType)
                        .expect("a set of default values");
                    Assert!(!set.is_empty());
                    rep = set.iter().next().expect("a default value").clone();
                }
                defMap.insert(Node::from(&mayRep), rep.clone());
            }

            // Build the STORE_ALL term with the default value
            rep = nm.mkConst(&ArrayStoreAll::new(&nrep.getType(None), &rep));

            // For each read, require that the rep stores the right value
            let reads = selects.entry(Node::from(&nrep)).or_default();
            for read in reads.iter() {
                rep = nm.mkNode(Kind::STORE, &[rep, Node::from(&read[1]), read.clone()]);
            }
            if !m.assertEquality(n, &rep, true) {
                return false;
            }
            if !n.isConst() {
                m.assertSkeleton(&rep);
            }
        }
        true
    }

    /////////////////////////////////////////////////////////////////////////////
    // NOTIFICATIONS
    /////////////////////////////////////////////////////////////////////////////

    fn presolve(&self) {
        if !self.d_dstratInit.get() {
            self.d_dstratInit.set(true);
            // add the decision strategy, which is user-context-independent
            let ds: Rc<dyn DecisionStrategy> = self.d_dstrat.clone();
            self.d_im
                .getDecisionManager()
                .expect("a decision manager")
                .registerStrategy(
                    StrategyId::STRAT_ARRAYS,
                    &ds,
                    Some(StrategyScope::STRAT_SCOPE_CTX_INDEPENDENT),
                );
        }
    }

    /////////////////////////////////////////////////////////////////////////////
    // MAIN SOLVER
    /////////////////////////////////////////////////////////////////////////////

    //--------------------------------- standard check
    /// Post-check, called after the fact queue of the theory is processed.
    fn postCheck(&self, level: Effort) {
        // eikon: `--arrays-eager-lemmas` and `--arrays-weak-equiv` are false
        // in safe mode, so only the last block of cvc5's is kept.
        if <dyn Theory>::fullEffort(level) && !self.d_state.isInConflict() {
            // generate the lemmas on the worklist
            while self.d_RowQueue.size() > 0 && !self.d_state.isInConflict() {
                if self.dischargeLemmas() {
                    break;
                }
            }
        }
    }

    /// Pre-notify fact, return true if processed.
    fn preNotifyFact(
        &self,
        atom: &TNode,
        _pol: bool,
        _fact: &TNode,
        isPrereg: bool,
        isInternal: bool,
    ) -> bool {
        if !isInternal && !isPrereg && atom.getKind() == Kind::EQUAL {
            let ee = self.ee();
            if !ee.hasTerm(&atom[0]) {
                Assert!(atom[0].isConst());
                ee.addTerm(&atom[0]);
            }
            if !ee.hasTerm(&atom[1]) {
                Assert!(atom[1].isConst());
                ee.addTerm(&atom[1]);
            }
        }
        false
    }

    /// Notify fact
    fn notifyFact(&self, atom: &TNode, pol: bool, fact: &TNode, isInternal: bool) {
        // if a disequality
        if atom.getKind() == Kind::EQUAL && !pol && !isInternal {
            // Notice that this should be an external assertion, since we do not
            // internally infer disequalities.
            // Apply ArrDiseq Rule if diseq is between arrays
            if fact[0][0].getType(None).isArray() && !self.d_state.isInConflict() {
                let nm = self.base.base.nodeManager();

                // k is the skolem for this disequality.
                // If not in replay mode, generate a fresh skolem variable
                let k = self.getSkolem(fact);

                let ak = nm.mkNode(Kind::SELECT, &[Node::from(&fact[0][0]), k.clone()]);
                let bk = nm.mkNode(Kind::SELECT, &[Node::from(&fact[0][1]), k]);
                let eq = ak.eqNode(&bk);
                let _lemma = fact[0].orNode(&eq.notNode());

                // eikon: `--arrays-prop` is 2 in safe mode.
                let ee = self.ee();
                if ee.hasTerm(&ak) && ee.hasTerm(&bk) {
                    // Propagate witness disequality - might produce a conflict
                    self.d_im.assertInference(
                        &eq,
                        false,
                        InferenceId::ARRAYS_EXT,
                        fact,
                        ProofRule::ARRAYS_EXT,
                    );
                    self.d_numProp.inc();
                }

                // If this is the solution pass, generate the lemma. Otherwise, don't
                // generate it - as this is the lemma that we're reproving...
                self.d_im.arrayLemma(
                    &eq.notNode(),
                    InferenceId::ARRAYS_EXT,
                    &Node::from(fact),
                    ProofRule::ARRAYS_EXT,
                    None,
                );
                self.d_numExt.inc();
            }
            // eikon: cvc5 keeps the fact in `d_modelConstraints` otherwise,
            // which nothing reads (see the header).
        }
    }
    //--------------------------------- end standard check

    /// Compute relevant terms. This includes select nodes for the
    /// RIntro1 and RIntro2 rules.
    fn computeRelevantTerms(&self, termSet: &mut BTreeSet<Node>) {
        let nm = self.base.base.nodeManager();
        let ee = self.ee();
        // make sure RIntro1 reads are included in the relevant set of reads
        for eqc in EqClassesIterator::new(&ee) {
            if !eqc.getType(None).isArray() {
                // not an array, skip
                continue;
            }
            for n in EqClassIterator::new(&eqc, &ee) {
                if termSet.contains(&n) && n.getKind() == Kind::STORE {
                    // Make sure RIntro1 reads are included
                    let r = nm.mkNode(Kind::SELECT, &[n.clone(), Node::from(&n[1])]);
                    termSet.insert(r);
                }
            }
        }

        // Now do a fixed-point iteration to get all reads that need to be included
        // because of RIntro2 rule
        loop {
            let mut changed = false;
            for eqc in EqClassesIterator::new(&ee) {
                for n in EqClassIterator::new(&eqc, &ee) {
                    if n.getKind() == Kind::SELECT && termSet.contains(&n) {
                        // Find all terms equivalent to n[0] and get corresponding read terms
                        let array_eqc = Node::from(&ee.getRepresentative(&n[0]));
                        for arr in EqClassIterator::new(&array_eqc, &ee) {
                            if arr.getKind() == Kind::STORE
                                && termSet.contains(&arr)
                                && !ee.areEqual(&arr[1], &n[1])
                            {
                                let mut r =
                                    nm.mkNode(Kind::SELECT, &[arr.clone(), Node::from(&n[1])]);
                                if !termSet.contains(&r) && ee.hasTerm(&r) {
                                    termSet.insert(r.clone());
                                    changed = true;
                                }
                                r = nm.mkNode(
                                    Kind::SELECT,
                                    &[Node::from(&arr[0]), Node::from(&n[1])],
                                );
                                if !termSet.contains(&r) && ee.hasTerm(&r) {
                                    termSet.insert(r.clone());
                                    changed = true;
                                }
                            }
                        }

                        // Find all stores in which n[0] appears and get corresponding read
                        // terms
                        let instores = self.d_infoMap.getInStores(&array_eqc);
                        let mut it: usize = 0;
                        while it < instores.size() {
                            let instore = instores.index(it).clone();
                            it += 1;
                            Assert!(instore.getKind() == Kind::STORE);
                            if termSet.contains(&Node::from(&instore))
                                && !ee.areEqual(&instore[1], &n[1])
                            {
                                let mut r = nm.mkNode(
                                    Kind::SELECT,
                                    &[Node::from(&instore), Node::from(&n[1])],
                                );
                                if !termSet.contains(&r) && ee.hasTerm(&r) {
                                    termSet.insert(r.clone());
                                    changed = true;
                                }
                                r = nm.mkNode(
                                    Kind::SELECT,
                                    &[Node::from(&instore[0]), Node::from(&n[1])],
                                );
                                if !termSet.contains(&r) && ee.hasTerm(&r) {
                                    termSet.insert(r.clone());
                                    changed = true;
                                }
                            }
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }
    }
}
