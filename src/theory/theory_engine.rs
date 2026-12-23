//! Port of src/theory/theory_engine.{h,cpp}.
//!
//! The theory engine.
//!
//! eikon: the engine lives in an `Rc` (`TheoryEngine::new`), and what gives
//! others a pointer to it takes `self: &Rc<Self>` (`addTheory`,
//! `finishInit`). What the friend classes read is `pub(crate)`. The theory
//! table, the output channels, the combination engine and the pointers set
//! after construction are in `RefCell`s; `d_propEngine` and
//! `d_sharedSolver`, which the engine does not own, are `Weak`s, as are the
//! modules, which their owners hold. Overloads take a suffix: `theoryOf_id`,
//! `propagate_effort`, `getExplanation_vec`, `ensureLemmaAtoms_atoms`,
//! `setModelUnsound_theory` and `setRefutationUnsound_theory`; `hasSatValue`
//! takes its `value` as an `Option`, `None` for the overload without it.
//! `CVC5_FOR_EACH_THEORY` is a macro that applies the macro it is given to
//! each theory, as cvc5's applies `CVC5_FOR_EACH_THEORY_STATEMENT`, which is
//! defined anew before each use. `try { ... } catch (const Interrupted&)`
//! is `catch(|| ...)`, whose closure returns where cvc5's block returns.
//!
//! Left out, as safe mode excludes them: the sort inference module
//! (`--sort-inference` is expert, and cvc5 only ever sets it false), the
//! conflict processor (`--conflict-process` is expert and `none` by default),
//! the partition generator (`--compute-partitions` is expert and 0 by
//! default), and the theory combination modes other than the care graph
//! (`--tc-mode` is expert). Not ported: `printAssertions` and
//! `getTheoryString`, which only tracing reads (docs/porting.md, "Not
//! built").
//!
//! The relevance manager is made only for `--produce-difficulty`, as
//! `--relevance-filter` is expert and off (src/theory/relevance_manager.rs).
//! `isRelevant`, which only the nonlinear extension asks, under `--nl-rlv`
//! (expert, `none`), is left out with the relevance manager's.
//!
//! User plugins are left out, so Env has none (docs/porting.md, "User plugins are not supported").

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, VecDeque};
use std::hash::{Hash, Hasher};
use std::rc::{Rc, Weak};

use crate::base::configuration::Configuration;
use crate::base::exception::{catch, rethrow};
use crate::base::ostream::endl;
use crate::base::pointer::Pointer;
use crate::context::cdhashmap::CDHashMap;
use crate::context::cdlist::CDList;
use crate::context::cdo::CDO;
use crate::context::context::{ContextNotifyObj, ContextNotifyObj_data};
use crate::expr::node_algorithm::{getFreeVariables, hasFreeVar, hasSubterm, hasSubtermKind};
use crate::expr::node_visitor::{NodeVisitor, Visitor};
use crate::options::TheoryOfMode;
use crate::options::base_options::OutputTag;
use crate::options::theory_options::EqEngineMode;
use crate::proof::lazy_proof::LazyCDProof;
use crate::proof::proof::CDProof;
use crate::proof::proof_checker::ProofChecker;
use crate::proof::proof_ensure_closed::pfgEnsureClosed;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::trust_id::TrustId;
use crate::proof::trust_node::{TrustNode, TrustNodeKind};
use crate::prop::prop_engine::PropEngine;
use crate::prop::sat_solver_types::SatValue;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::logic_exception::LogicException;
use crate::theory::atom_requests::AtomRequests;
use crate::theory::builtin::proof_checker::BuiltinProofRuleChecker;
use crate::theory::combination_care_graph::CombinationCareGraph;
use crate::theory::combination_engine::CombinationEngine;
use crate::theory::decision_manager::DecisionManager;
use crate::theory::ee_manager_central::EqEngineManagerCentral;
use crate::theory::incomplete_id::IncompleteId;
use crate::theory::inference_id::InferenceId;
use crate::theory::interrupted::Interrupted;
use crate::theory::lemma_property::LemmaProperty;
use crate::theory::output_channel::{OutputChannel, OutputChannel_data};
use crate::theory::quantifiers::term_util::TermUtil;
use crate::theory::quantifiers_engine::QuantifiersEngine;
use crate::theory::relevance_manager::RelevanceManager;
use crate::theory::rewriter::Rewriter;
use crate::theory::shared_solver::SharedSolver;
use crate::theory::skolem_lemma::SkolemLemma;
use crate::theory::theory::{EFFORT_LAST_CALL, EFFORT_STANDARD, Effort, Theory};
use crate::theory::theory_engine_module::TheoryEngineModule;
use crate::theory::theory_engine_proof_generator::TheoryEngineProofGenerator;
use crate::theory::theory_engine_statistics::TheoryEngineStatistics;
use crate::theory::theory_id::{
    THEORY_ARITH, THEORY_ARRAYS, THEORY_BOOL, THEORY_BUILTIN, THEORY_BV, THEORY_DATATYPES,
    THEORY_FIRST, THEORY_LAST, THEORY_NONE, THEORY_QUANTIFIERS, THEORY_SAT_SOLVER, THEORY_SETS,
    THEORY_STRINGS, THEORY_UF, TheoryId,
};
use crate::theory::theory_model::TheoryModel;
use crate::theory::theory_traits::TheoryTraits;
use crate::theory::trust_substitutions::TrustSubstitutionMap;
use crate::theory::valuation::{EqualityStatus, Valuation};
use crate::util::hash::{HashMap, HashSet};
use crate::util::resource_manager::Resource;
use crate::util::statistics_stats::CodeTimer;
use crate::{
    AlwaysAssert, Assert, AssertEqual, DebugUnhandled, InternalError, Kind, Node, ProofRule, TNode,
    Unhandled, Unreachable, stream, throw,
};

/// IMPORTANT: The order of the theories is important. For example, strings
///            depends on arith, quantifiers needs to come as the very last.
///            Do not change this order.
macro_rules! CVC5_FOR_EACH_THEORY {
    ($CVC5_FOR_EACH_THEORY_STATEMENT:ident) => {
        $CVC5_FOR_EACH_THEORY_STATEMENT!(THEORY_BUILTIN);
        $CVC5_FOR_EACH_THEORY_STATEMENT!(THEORY_BOOL);
        $CVC5_FOR_EACH_THEORY_STATEMENT!(THEORY_UF);
        $CVC5_FOR_EACH_THEORY_STATEMENT!(THEORY_ARITH);
        $CVC5_FOR_EACH_THEORY_STATEMENT!(THEORY_BV);
        $CVC5_FOR_EACH_THEORY_STATEMENT!(THEORY_ARRAYS);
        $CVC5_FOR_EACH_THEORY_STATEMENT!(THEORY_DATATYPES);
        $CVC5_FOR_EACH_THEORY_STATEMENT!(THEORY_SETS);
        $CVC5_FOR_EACH_THEORY_STATEMENT!(THEORY_STRINGS);
        $CVC5_FOR_EACH_THEORY_STATEMENT!(THEORY_QUANTIFIERS);
    };
}

/// A pair of a theory and a node. This is used to mark the flow of
/// propagations between theories.
#[derive(Clone, Debug)]
pub struct NodeTheoryPair {
    pub d_node: Node,
    pub d_theory: TheoryId,
    pub d_timestamp: usize,
}

impl NodeTheoryPair {
    pub fn new(n: &TNode, t: TheoryId, ts: Option<usize>) -> Self {
        Self {
            d_node: Node::from(n),
            d_theory: t,
            d_timestamp: ts.unwrap_or(0),
        }
    }
}

impl Default for NodeTheoryPair {
    fn default() -> Self {
        Self {
            d_node: Node::null(),
            d_theory: THEORY_LAST,
            d_timestamp: 0,
        }
    }
}

/// Comparison doesn't take into account the timestamp
impl PartialEq for NodeTheoryPair {
    fn eq(&self, pair: &Self) -> bool {
        self.d_node == pair.d_node && self.d_theory == pair.d_theory
    }
}

impl Eq for NodeTheoryPair {}

/// eikon: `NodeTheoryPairHashFunction`. Hash doesn't take into account the
/// timestamp.
impl Hash for NodeTheoryPair {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.d_node.hash(state);
        self.d_theory.hash(state);
    }
}

type PropagationMap = CDHashMap<NodeTheoryPair, NodeTheoryPair>;

/// eikon: what `addTheory` needs of its template argument, the theory
/// class: its constructor, as `new TheoryClass(env, out, valuation)` calls
/// it, with the default arguments of cvc5's constructor.
pub trait TheoryClass: Theory + 'static {
    fn new(env: &Rc<Env>, out: &Rc<dyn OutputChannel>, valuation: Valuation) -> Rc<Self>;
}

/// This is essentially an abstraction for a collection of theories.  A
/// TheoryEngine provides services to a PropEngine, making various
/// T-solvers look like a single unit to the propositional part of
/// cvc5.
pub struct TheoryEngine {
    pub(crate) base: EnvObj,

    /// Associated PropEngine engine
    d_propEngine: RefCell<Weak<PropEngine>>,

    /// A table of from theory IDs to theory pointers. Never use this table
    /// directly, use theoryOf() instead.
    d_theoryTable: RefCell<Vec<Option<Rc<dyn Theory>>>>,

    //--------------------------------- proofs
    /// The lazy proof object
    ///
    /// This stores instructions for how to construct proofs for all theory
    /// lemmas.
    d_lazyProof: Option<Rc<LazyCDProof>>,
    /// The proof generator
    d_tepg: Rc<TheoryEngineProofGenerator>,
    //--------------------------------- end proofs
    /// The combination manager we are using
    d_tc: RefCell<Option<Rc<dyn CombinationEngine>>>,
    /// The shared solver of the above combination engine.
    d_sharedSolver: RefCell<Option<Weak<dyn SharedSolver>>>,
    /// The quantifiers engine, which is owned by the quantifiers theory
    d_quantEngine: RefCell<Option<Weak<QuantifiersEngine>>>,
    /// The decision manager
    d_decManager: Rc<DecisionManager>,
    /// The relevance manager
    d_relManager: RefCell<Option<Rc<RelevanceManager>>>,

    /// Output channels for individual theories.
    d_theoryOut: RefCell<Vec<Option<Rc<dyn OutputChannel>>>>,

    /// Are we in conflict.
    d_inConflict: CDO<bool>,

    /// True if a theory has notified us of model unsoundness (at this SAT
    /// context level or below). For details, see theory_inference_manager.
    d_modelUnsound: CDO<bool>,
    d_modelUnsoundId: CDO<IncompleteId>,
    /// True if a theory has notified us of refutation unsoundness (at this
    /// user context level or below).
    d_refutationUnsound: CDO<bool>,
    d_refutationUnsoundId: CDO<IncompleteId>,

    /// Mapping of propagations from recievers to senders.
    d_propagationMap: PropagationMap,

    /// Timestamp of propagations
    d_propagationMapTimestamp: CDO<usize>,

    /// Literals that are propagated by the theory. Note that these are
    /// TNodes. The theory can only propagate nodes that have an assigned
    /// literal in the SAT solver and are hence referenced in the SAT solver.
    d_propagatedLiterals: CDList<TNode>,

    /// The index of the next literal to be propagated by a theory.
    d_propagatedLiteralsIndex: CDO<u32>,

    /// A variable to mark if we added any lemmas.
    d_lemmasAdded: Cell<bool>,

    /// A variable to mark if the OutputChannel was "used" by any theory
    /// since the start of the last check.  If it has been, we require
    /// a FULL_EFFORT check before exiting and reporting SAT.
    ///
    /// See the documentation for the needCheck() function, below.
    pub(crate) d_outputChannelUsed: Cell<bool>,

    /// Atom requests from lemmas
    d_atomRequests: AtomRequests,

    /// Statistics
    d_stats: TheoryEngineStatistics,

    d_true: Node,
    d_false: Node,

    /// Whether we were just interrupted (or not)
    pub(crate) d_interrupted: Cell<bool>,

    /// Queue of nodes for pre-registration.
    d_preregisterQueue: RefCell<VecDeque<TNode>>,

    /// Boolean flag denoting we are in pre-registration.
    d_inPreregister: Cell<bool>,

    /// Did the theories get any new facts since the last time we called
    /// check()
    d_factsAsserted: CDO<bool>,
    /// The modules that are notified of every literal asserted from the SAT
    /// solver, see TheoryEngineModule::needsFacts.
    d_factModules: RefCell<Vec<Weak<dyn TheoryEngineModule>>>,

    /// The list of modules
    d_modules: RefCell<Vec<Weak<dyn TheoryEngineModule>>>,
    /// The pop notification object, allocated if -o theory-events is on.
    // eikon: owned here, and notified through the context's `Weak`.
    #[allow(dead_code)]
    d_eventsPopNotify: Option<Rc<TheoryEventsPopNotify>>,
}

/// Prints a pop event for -o theory-events whenever the SAT context is
/// popped, with the level after the pop.
///
/// eikon: a nested class of TheoryEngine in cvc5, beside it here. The
/// context keeps a `Weak` to it (src/context/context.rs), and the engine
/// owns it.
struct TheoryEventsPopNotify {
    #[allow(dead_code)]
    notify_base: ContextNotifyObj_data,
    d_env: Weak<Env>,
}

impl TheoryEventsPopNotify {
    fn new(env: &Rc<Env>) -> Rc<Self> {
        Rc::new_cyclic(|this: &Weak<Self>| {
            let notify: Weak<dyn ContextNotifyObj> = this.clone();
            Self {
                notify_base: ContextNotifyObj_data::new(&env.getContext(), notify, None),
                d_env: Rc::downgrade(env),
            }
        })
    }
}

impl ContextNotifyObj for TheoryEventsPopNotify {
    fn contextNotifyPop(&self) {
        let env = self.d_env.get();
        let out = env.output(OutputTag::THEORY_EVENTS);
        let out = &mut *out.borrow_mut();
        stream!(out, "(pop ", env.getContext().getLevel(), ")", endl);
    }
}

/// eikon: `AtomsCollect`, the visitor of `ensureLemmaAtoms`, whose members
/// are in cells, as a visitor's methods take `&self`.
#[derive(Default)]
struct AtomsCollect {
    d_atoms: RefCell<Vec<TNode>>,
    d_visited: RefCell<HashSet<TNode>>,
}

impl Visitor for AtomsCollect {
    type return_type = ();

    fn alreadyVisited(&self, current: &TNode, _parent: &TNode) -> bool {
        // Check if already visited
        if self.d_visited.borrow().contains(current) {
            return true;
        }
        // Don't visit non-boolean
        if !current.getType(None).isBoolean() {
            return true;
        }
        // New node
        false
    }

    fn visit(&self, current: &TNode, _parent: &TNode) {
        if <dyn Theory>::theoryOf_node(current, None, None) != THEORY_BOOL {
            self.d_atoms.borrow_mut().push(current.clone());
        }
        self.d_visited.borrow_mut().insert(current.clone());
    }

    fn start(&self, _node: &TNode) {}
    fn done(&self, _node: &TNode) {}
}

impl AtomsCollect {
    fn getAtoms(&self) -> Vec<TNode> {
        self.d_atoms.borrow().clone()
    }
}

impl TheoryEngine {
    /// Called when all initialization of options/logic is done, after theory
    /// objects have been created.
    ///
    /// This initializes the quantifiers engine, the "official" equality
    /// engines of each theory as required, and the model and model builder
    /// utilities.
    pub fn finishInit(self: &Rc<Self>) {
        self.d_modules.borrow_mut().clear();
        self.d_factModules.borrow_mut().clear();
        // NOTE: This seems to be required since
        // theory::TheoryTraits<THEORY>::isParametric cannot be accessed
        // without using the CVC5_FOR_EACH_THEORY_STATEMENT macro. -AJR
        let mut paraTheories: Vec<Rc<dyn Theory>> = Vec::new();
        macro_rules! CVC5_FOR_EACH_THEORY_STATEMENT {
            ($THEORY:ident) => {
                if TheoryTraits::<{ $THEORY.0 }>::isParametric && self.isTheoryEnabled($THEORY) {
                    paraTheories.push(self.theoryOf_id($THEORY).expect("a theory"));
                }
            };
        }
        // Collect the parametric theories, which are given to the theory
        // combination manager below
        CVC5_FOR_EACH_THEORY!(CVC5_FOR_EACH_THEORY_STATEMENT);

        // Initialize the theory combination architecture
        //
        // eikon: --tc-mode is expert, so it is care-graph, and the branch
        // that stops on the other modes is left out.
        let env = self.base.env();
        let tc: Rc<dyn CombinationEngine> =
            Rc::new(CombinationCareGraph::new(&env, self, &paraTheories));
        *self.d_tc.borrow_mut() = Some(tc);
        // create the relevance filter if any option requires it
        //
        // eikon: --relevance-filter is expert and off, and nothing sets it,
        // so only --produce-difficulty does (src/theory/relevance_manager.rs).
        let produceDifficulty = self.base.options().borrow().smt().produceDifficulty;
        if produceDifficulty {
            let relManager = RelevanceManager::new(&env, self);
            *self.d_relManager.borrow_mut() = Some(relManager.clone());
            let tem: Rc<dyn TheoryEngineModule> = relManager;
            self.addModule(&tem);
        }

        // initialize the quantifiers engine
        if self.base.logicInfo().isQuantified() {
            // get the quantifiers engine, which is initialized by the
            // quantifiers theory
            let qe = self
                .theoryOf_id(THEORY_QUANTIFIERS)
                .and_then(|t| t.getQuantifiersEngine());
            Assert!(qe.is_some());
            *self.d_quantEngine.borrow_mut() = qe.as_ref().map(Rc::downgrade);
        }
        // finish initializing the quantifiers engine, which must come before
        // initializing theory combination, since quantifiers engine may have a
        // special model builder object
        if self.base.logicInfo().isQuantified() {
            self.getQuantifiersEngine()
                .expect("a quantifiers engine")
                .finishInit(self);
        }
        // initialize the theory combination manager, which decides and
        // allocates the equality engines to use for all theories.
        self.tc().finishInit();
        // get pointer to the shared solver
        *self.d_sharedSolver.borrow_mut() = Some(Rc::downgrade(&self.tc().getSharedSolver()));

        // finish initializing the theories by linking them with the
        // appropriate utilities and then calling their finishInit method.
        let mut theoryId = THEORY_FIRST;
        while theoryId != THEORY_LAST {
            let Some(t) = self.theoryOf_id(theoryId) else {
                theoryId.inc();
                continue;
            };
            // setup the pointers to the utilities
            let tc = self.tc();
            let usedEe = {
                let eeti = tc.getEeTheoryInfo(theoryId);
                Assert!(eeti.is_some());
                eeti.and_then(|eeti| eeti.d_usedEe.as_ref().map(|ee| ee.get()))
            };
            // the theory's official equality engine is the one specified by
            // the equality engine manager
            t.setEqualityEngine(usedEe.as_ref());
            // set the quantifiers engine
            t.setQuantifiersEngine(self.getQuantifiersEngine().as_ref());
            // set the decision manager for the theory
            t.setDecisionManager(&self.d_decManager);
            // finish initializing the theory
            t.finishInit();
            theoryId.inc();
        }
    }

    /// Add a module during finishInit. The module is owned by the caller,
    /// e.g. this class or the quantifiers engine, and is notified of the
    /// events it asks for, see TheoryEngineModule.
    pub fn addModule(&self, tem: &Rc<dyn TheoryEngineModule>) {
        self.d_modules.borrow_mut().push(Rc::downgrade(tem));
        if tem.needsFacts() {
            self.d_factModules.borrow_mut().push(Rc::downgrade(tem));
        }
    }

    /// Constructs a theory engine
    pub fn new(env: &Rc<Env>) -> Rc<Self> {
        let base = EnvObj::new(env);
        let context = base.context();
        let userContext = base.userContext();
        let d_lazyProof = env.isTheoryProofProducing().then(|| {
            let pnm = env
                .getProofNodeManager()
                .expect("a proof node manager when proofs are produced");
            Rc::new(LazyCDProof::new(
                &pnm,
                None,
                Some(&userContext),
                "TheoryEngine::LazyCDProof",
                true,
                true,
            ))
        });
        let nm = base.nodeManager();
        let d_stats = TheoryEngineStatistics::new(&base.statisticsRegistry());
        // eikon: the conflict processor is left out (see the header).
        let d_eventsPopNotify = base
            .isOutputOn(OutputTag::THEORY_EVENTS)
            .then(|| TheoryEventsPopNotify::new(env));
        Rc::new(Self {
            d_propEngine: RefCell::new(Weak::new()),
            d_theoryTable: RefCell::new(vec![None; THEORY_LAST.0 as usize]),
            d_lazyProof,
            d_tepg: Rc::new(TheoryEngineProofGenerator::new(env, &userContext)),
            d_tc: RefCell::new(None),
            d_sharedSolver: RefCell::new(None),
            d_quantEngine: RefCell::new(None),
            d_decManager: Rc::new(DecisionManager::new(&userContext)),
            d_relManager: RefCell::new(None),
            d_theoryOut: RefCell::new(vec![None; THEORY_LAST.0 as usize]),
            d_inConflict: CDO::new(&context, Some(&false)),
            d_modelUnsound: CDO::new(&context, Some(&false)),
            d_modelUnsoundId: CDO::new(&context, Some(&IncompleteId::UNKNOWN)),
            d_refutationUnsound: CDO::new(&userContext, Some(&false)),
            d_refutationUnsoundId: CDO::new(&userContext, Some(&IncompleteId::UNKNOWN)),
            d_propagationMap: CDHashMap::new(&context),
            d_propagationMapTimestamp: CDO::new(&context, Some(&0)),
            d_propagatedLiterals: CDList::new(&context, None, None),
            d_propagatedLiteralsIndex: CDO::new(&context, Some(&0)),
            d_lemmasAdded: Cell::new(false),
            d_outputChannelUsed: Cell::new(false),
            d_atomRequests: AtomRequests::new(&context),
            d_stats,
            d_true: nm.mkConst(&true),
            d_false: nm.mkConst(&false),
            d_interrupted: Cell::new(false),
            d_preregisterQueue: RefCell::new(VecDeque::new()),
            d_inPreregister: Cell::new(false),
            d_factsAsserted: CDO::new(&context, Some(&false)),
            d_factModules: RefCell::new(Vec::new()),
            d_modules: RefCell::new(Vec::new()),
            d_eventsPopNotify,
            base,
        })
    }

    /// Adds a theory. Only one theory per TheoryId can be present, so if
    /// there is another theory it will be deleted.
    pub fn addTheory<T: TheoryClass>(self: &Rc<Self>, theoryId: TheoryId) {
        let i = theoryId.0 as usize;
        Assert!(self.d_theoryTable.borrow()[i].is_none() && self.d_theoryOut.borrow()[i].is_none());
        let out: Rc<dyn OutputChannel> = Rc::new(OutputChannel_data::new(
            &self.base.statisticsRegistry(),
            self,
            theoryId,
        ));
        self.d_theoryOut.borrow_mut()[i] = Some(out.clone());
        let theory: Rc<dyn Theory> = T::new(&self.base.env(), &out, Valuation::new(Some(self)));
        self.d_theoryTable.borrow_mut()[i] = Some(theory.clone());
        self.getRewriter()
            .registerTheoryRewriter(theoryId, theory.getTheoryRewriter());
    }

    pub fn setPropEngine(&self, propEngine: &Rc<PropEngine>) {
        *self.d_propEngine.borrow_mut() = Rc::downgrade(propEngine);
    }

    /// Get a pointer to the underlying propositional engine.
    pub fn getPropEngine(&self) -> Rc<PropEngine> {
        self.d_propEngine.borrow().get()
    }

    /// Get a pointer to the underlying quantifiers engine.
    pub fn getQuantifiersEngine(&self) -> Option<Rc<QuantifiersEngine>> {
        self.d_quantEngine.borrow().as_ref().and_then(Weak::upgrade)
    }
    /// Get a pointer to the underlying decision manager.
    pub fn getDecisionManager(&self) -> Rc<DecisionManager> {
        self.d_decManager.clone()
    }

    /// Return whether or not we are model unsound (in the current SAT
    /// context). For details, see theory_inference_manager.
    pub fn isModelUnsound(&self) -> bool {
        *self.d_modelUnsound.get()
    }

    /// Return whether or not we are refutation unsound (in the current user
    /// context). For details, see theory_inference_manager.
    pub fn isRefutationUnsound(&self) -> bool {
        *self.d_refutationUnsound.get()
    }

    /// Returns true if we need another round of checking.  If this
    /// returns true, check(FULL_EFFORT) _must_ be called by the
    /// propositional layer before reporting SAT.
    ///
    /// This is especially necessary for incomplete theories that lazily
    /// output some lemmas on FULL_EFFORT check (e.g. quantifier reasoning
    /// outputing quantifier instantiations).  In such a case, a lemma can
    /// be asserted that is simplified away (perhaps it's already true).
    /// However, we must maintain the invariant that, if a theory uses the
    /// OutputChannel, it implicitly requests that another check(FULL_EFFORT)
    /// be performed before exit, even if no new facts are on its fact queue,
    /// as it might decide to further instantiate some lemmas, precluding
    /// a SAT response.
    pub fn needCheck(&self) -> bool {
        self.d_outputChannelUsed.get() || self.d_lemmasAdded.get()
    }

    pub fn getPropagatedLiterals(&self, literals: &mut Vec<TNode>) {
        let mut index = *self.d_propagatedLiteralsIndex.get();
        while (index as usize) < self.d_propagatedLiterals.size() {
            literals.push(self.d_propagatedLiterals.index(index as usize).clone());
            index += 1;
            self.d_propagatedLiteralsIndex.set(&index);
        }
    }

    /// Get the theory associated to a given Node.
    ///
    /// @returns the theory, or NULL if the TNode is
    /// of built-in type.
    pub fn theoryOf(&self, node: &TNode) -> Option<Rc<dyn Theory>> {
        self.theoryOf_id(self.base.env().theoryOf_node(node))
    }

    /// Get the theory associated to a the given theory id.
    ///
    /// @returns the theory
    pub fn theoryOf_id(&self, theoryId: TheoryId) -> Option<Rc<dyn Theory>> {
        Assert!(theoryId < THEORY_LAST);
        self.d_theoryTable.borrow()[theoryId.0 as usize].clone()
    }

    /// eikon: `d_tc`, which finishInit sets.
    fn tc(&self) -> Rc<dyn CombinationEngine> {
        self.d_tc
            .borrow()
            .clone()
            .expect("the combination engine, which finishInit makes")
    }

    /// eikon: `d_sharedSolver`, which finishInit sets.
    fn sharedSolver(&self) -> Rc<dyn SharedSolver> {
        let sharedSolver = self.d_sharedSolver.borrow();
        Assert!(sharedSolver.is_some());
        sharedSolver
            .as_ref()
            .expect("the shared solver, which finishInit sets")
            .get()
    }

    /// eikon: the modules, which their owners keep alive.
    fn modules(&self) -> Vec<Rc<dyn TheoryEngineModule>> {
        self.d_modules
            .borrow()
            .iter()
            .map(|tem| tem.get())
            .collect()
    }

    /// eikon: the lazy proof, as the generator of a trust node.
    fn lazyProof(&self) -> Rc<dyn ProofGenerator> {
        self.d_lazyProof
            .clone()
            .expect("the lazy proof, which exists when proofs are enabled")
    }

    pub fn interrupt(&self) {
        self.d_interrupted.set(true);
    }

    /// Preregister a Theory atom with the responsible theory (or
    /// theories).
    pub fn preRegister(&self, preprocessed: &TNode) {
        if self.base.isOutputOn(OutputTag::THEORY_EVENTS) {
            let out = self.base.output(OutputTag::THEORY_EVENTS);
            let out = &mut *out.borrow_mut();
            stream!(
                out,
                "(prereg ",
                self.base.context().getLevel(),
                " ",
                preprocessed,
                ")",
                endl
            );
        }
        self.d_preregisterQueue
            .borrow_mut()
            .push_back(preprocessed.clone());

        if !self.d_inPreregister.get() {
            // We're in pre-register
            self.d_inPreregister.set(true);

            // Process the pre-registration queue
            loop {
                // Get the next atom to pre-register
                let Some(preprocessed) = self.d_preregisterQueue.borrow_mut().pop_front() else {
                    break;
                };

                // the atom should not have free variables
                if Configuration::isAssertionBuild() {
                    let mut fvs = HashSet::default();
                    getFreeVariables(&preprocessed, &mut fvs);
                    if let Some(fv) = fvs.iter().next() {
                        Unhandled!(
                            "Preregistered term with free variable: {}, fv={}",
                            preprocessed.toString(),
                            fv.toString()
                        );
                    }
                }
                // should not have witness
                Assert!(!hasSubtermKind(Kind::WITNESS, &Node::from(&preprocessed)));

                // pre-register with the shared solver, which handles
                // calling prepregister on individual theories, adding shared
                // terms, and setting up equalities to propagate in the shared
                // term database.
                self.sharedSolver().preRegister(&preprocessed);
            }

            // Leaving pre-register
            self.d_inPreregister.set(false);
        }
    }

    /// Check all (currently-active) theories for conflicts.
    /// @param effort the effort level to use
    pub fn check(&self, effort: Effort) {
        // Reset the interrupt flag
        self.d_interrupted.set(false);

        // Do the checking
        let result = catch(|| {
            // Mark the output channel unused (if this is FULL_EFFORT, and
            // nothing is done by the theories, no additional check will be
            // needed)
            self.d_outputChannelUsed.set(false);

            // Mark the lemmas flag (no lemmas added)
            self.d_lemmasAdded.set(false);

            // If in full effort, we have a fake new assertion just to
            // jumpstart the checking
            if <dyn Theory>::fullEffort(effort) {
                self.spendResource(Resource::TheoryFullCheckStep);
                self.d_factsAsserted.set(&true);
                self.tc().resetRound();
            }

            // check with the theory modules
            for tem in self.modules() {
                tem.check(effort);
            }

            let rm = self.base.env().getResourceManager();

            macro_rules! CVC5_FOR_EACH_THEORY_STATEMENT {
                ($THEORY:ident) => {
                    if TheoryTraits::<{ $THEORY.0 }>::hasCheck && self.isTheoryEnabled($THEORY) {
                        self.theoryOf_id($THEORY).expect("a theory").check(effort);
                        if *self.d_inConflict.get() {
                            break;
                        }
                        if rm.out() {
                            self.interrupt();
                            return;
                        }
                    }
                };
            }

            // Check until done
            while *self.d_factsAsserted.get()
                && !*self.d_inConflict.get()
                && !self.d_lemmasAdded.get()
            {
                // Note that we've discharged all the facts
                self.d_factsAsserted.set(&false);

                // Do the checking
                CVC5_FOR_EACH_THEORY!(CVC5_FOR_EACH_THEORY_STATEMENT);

                // We are still satisfiable, propagate as much as possible
                self.propagate_effort(effort);

                // Interrupt in case we reached a resource limit.
                if rm.out() {
                    self.interrupt();
                    return;
                }

                if <dyn Theory>::fullEffort(effort) {
                    self.d_stats.d_fullEffortChecks.inc();
                    // We do combination if all has been processed and we are
                    // in fullcheck
                    if self.base.logicInfo().isSharingEnabled()
                        && !*self.d_factsAsserted.get()
                        && !self.needCheck()
                        && !*self.d_inConflict.get()
                    {
                        self.d_stats.d_combineTheoriesCalls.inc();
                        // Do the combination
                        {
                            let _combineTheoriesTimer =
                                CodeTimer::new(&self.d_stats.d_combineTheoriesTime, None);
                            self.tc().combineTheories();
                        }
                        if self.base.logicInfo().isQuantified() {
                            self.getQuantifiersEngine()
                                .expect("a quantifiers engine")
                                .notifyCombineTheories();
                        }
                    }
                } else {
                    Assert!(effort == EFFORT_STANDARD);
                    self.d_stats.d_stdEffortChecks.inc();
                }

                // Interrupt in case we reached a resource limit.
                if rm.out() {
                    self.interrupt();
                    return;
                }
            }

            // Must consult quantifiers theory for last call to ensure sat, or
            // otherwise add a lemma
            if <dyn Theory>::fullEffort(effort) && !*self.d_inConflict.get() && !self.needCheck() {
                self.d_stats.d_lcEffortChecks.inc();
                // reset the model in the combination engine
                self.tc().resetModel();
                // checks for theories requiring the model go at last call
                let mut theoryId = THEORY_FIRST;
                while theoryId < THEORY_LAST {
                    if theoryId != THEORY_QUANTIFIERS
                        && let Some(theory) = self.theoryOf_id(theoryId)
                        && self.isTheoryEnabled(theoryId)
                        && theory.needsCheckLastEffort()
                    {
                        if !self.tc().buildModel() {
                            // We don't check if the model building fails,
                            // but for uniformity ask all theories
                            // needsCheckLastEffort method.
                            theoryId.inc();
                            continue;
                        }
                        theory.check(EFFORT_LAST_CALL);
                    }
                    theoryId.inc();
                }
                if !*self.d_inConflict.get() {
                    if self.base.logicInfo().isQuantified() {
                        // quantifiers engine must check at last call effort
                        self.getQuantifiersEngine()
                            .expect("a quantifiers engine")
                            .check(EFFORT_LAST_CALL);
                    }
                    // notify the theory modules of the model
                    for tem in self.modules() {
                        if !tem.needsCandidateModel() {
                            // module does not need candidate model
                            continue;
                        }
                        if !self.tc().buildModel() {
                            // model failed to build, we are done
                            break;
                        }
                        tem.notifyCandidateModel(&self.getModel());
                    }
                }
            }

            // post check with the theory modules
            for tem in self.modules() {
                tem.postCheck(effort);
            }
            if <dyn Theory>::fullEffort(effort) && !*self.d_inConflict.get() && !self.needCheck() {
                // if some theory believes there is a conflict, but it is was
                // not processed, we mark incomplete.
                let mut theoryId = THEORY_FIRST;
                while theoryId < THEORY_LAST {
                    if let Some(state) = self
                        .theoryOf_id(theoryId)
                        .and_then(|theory| theory.getTheoryState())
                        && state.isInConflict()
                    {
                        self.setModelUnsound_theory(
                            theoryId,
                            IncompleteId::UNPROCESSED_THEORY_CONFLICT,
                        );
                        DebugUnhandled!("Unprocessed theory conflict from {}", theoryId);
                        break;
                    }
                    theoryId.inc();
                }
                // Do post-processing of model from the theories (e.g. used
                // for THEORY_SEP to construct heap model)
                self.tc().postProcessModel(*self.d_modelUnsound.get());
            }
        });
        match result {
            Ok(()) => {}
            Err(t) if t.is::<Interrupted>() => {}
            Err(t) => rethrow(t),
        }
    }

    /// Internal method to call the propagation routines and collect the
    /// propagated literals.
    fn propagate_effort(&self, effort: Effort) {
        // Reset the interrupt flag
        self.d_interrupted.set(false);

        // Definition of the statement that is to be run by every theory
        macro_rules! CVC5_FOR_EACH_THEORY_STATEMENT {
            ($THEORY:ident) => {
                if TheoryTraits::<{ $THEORY.0 }>::hasPropagate && self.isTheoryEnabled($THEORY) {
                    self.theoryOf_id($THEORY)
                        .expect("a theory")
                        .propagate(effort);
                }
            };
        }

        // Reset the interrupt flag
        self.d_interrupted.set(false);

        // Propagate for each theory using the statement above
        CVC5_FOR_EACH_THEORY!(CVC5_FOR_EACH_THEORY_STATEMENT);
    }

    /// Returns the next decision request, or null if none exist. The next
    /// decision request is a literal that this theory engine prefers the SAT
    /// solver to make as its next decision. Decision requests are managed by
    /// the decision manager d_decManager.
    pub fn getNextDecisionRequest(&self) -> Node {
        self.d_decManager.getNextDecisionRequest()
    }

    pub fn properConflict(&self, conflict: &TNode) -> bool {
        let mut value = false;
        if conflict.getKind() == Kind::AND {
            for i in 0..conflict.getNumChildren() {
                if !self.getPropEngine().hasValue(&conflict[i], &mut value) {
                    return false;
                }
                if !value {
                    return false;
                }
                if conflict[i] != self.base.rewrite(&conflict[i]) {
                    return false;
                }
            }
        } else {
            if !self.getPropEngine().hasValue(conflict, &mut value) {
                return false;
            }
            if !value {
                return false;
            }
            if *conflict != self.base.rewrite(conflict) {
                return false;
            }
        }
        true
    }

    /// Get the pointer to the model object used by this theory engine.
    pub fn getModel(&self) -> Rc<dyn TheoryModel> {
        Assert!(self.d_tc.borrow().is_some());
        self.tc().getModel()
    }

    /// Get the current model for the current set of assertions. This method
    /// should only be called immediately after a satisfiable response to a
    /// check-sat call, and only if produceModels is true.
    ///
    /// If the model is not already built, this will cause this theory engine
    /// to build the model.
    ///
    /// If the model cannot be built, then this returns the null pointer.
    pub fn getBuiltModel(&self) -> Option<Rc<dyn TheoryModel>> {
        Assert!(self.d_tc.borrow().is_some());
        // If this method was called, produceModels should be true.
        AlwaysAssert!(self.base.options().borrow().smt().produceModels);
        // we must build model at this point
        if !self.tc().buildModel() {
            return None;
        }
        Some(self.tc().getModel())
    }

    /// This forces the model maintained by the combination engine to be
    /// built if it has not been done so already. This should be called only
    /// during a last call effort check after theory combination is run.
    ///
    /// @return true if the model was successfully built (possibly prior to
    /// this call).
    pub fn buildModel(&self) -> bool {
        Assert!(self.d_tc.borrow().is_some());
        self.tc().buildModel()
    }

    pub fn isTheoryEnabled(&self, theoryId: TheoryId) -> bool {
        self.base.logicInfo().isTheoryEnabled(theoryId)
    }

    fn usesCentralEqualityEngine(&self, tid: TheoryId) -> bool {
        let opts = self.base.options();
        let opts = opts.borrow();
        opts.theory().eeMode == EqEngineMode::CENTRAL
            && EqEngineManagerCentral::usesCentralEqualityEngine(&opts, tid)
    }

    /// return the theory that should explain a propagation from TheoryId
    pub fn theoryExpPropagation(&self, tid: TheoryId) -> TheoryId {
        if self.usesCentralEqualityEngine(tid) && <dyn Theory>::expUsingCentralEqualityEngine(tid) {
            return THEORY_BUILTIN;
        }
        tid
    }

    /// Calls presolve() on all theories and returns true
    /// if one of the theories discovers a conflict.
    pub fn presolve(&self) -> bool {
        // Reset the interrupt flag
        self.d_interrupted.set(false);

        // Reset the decision manager. This clears its decision strategies
        // that are no longer valid in this user context.
        self.d_decManager.presolve();

        let result = catch(|| {
            // Definition of the statement that is to be run by every theory
            macro_rules! CVC5_FOR_EACH_THEORY_STATEMENT {
                ($THEORY:ident) => {
                    if TheoryTraits::<{ $THEORY.0 }>::hasPresolve {
                        self.theoryOf_id($THEORY).expect("a theory").presolve();
                        if *self.d_inConflict.get() {
                            return true;
                        }
                    }
                };
            }

            // Presolve for each theory using the statement above
            CVC5_FOR_EACH_THEORY!(CVC5_FOR_EACH_THEORY_STATEMENT);
            false
        });
        match result {
            Ok(true) => return true,
            Ok(false) => {}
            Err(t) if t.is::<Interrupted>() => {}
            Err(t) => rethrow(t),
        }
        // presolve with the theory engine modules as well
        for tem in self.modules() {
            tem.presolve();
        }

        // return whether we have a conflict
        false
    }

    /// Resets the internal state.
    pub fn postsolve(&self, result: SatValue) {
        // postsolve with the theory engine modules as well
        for tem in self.modules() {
            tem.postsolve(result);
        }

        // Reset the interrupt flag
        self.d_interrupted.set(false);
    }

    /// Calls notifyRestart() on all active theories.
    pub fn notifyRestart(&self) {
        // Reset the interrupt flag
        self.d_interrupted.set(false);

        // Definition of the statement that is to be run by every theory
        macro_rules! CVC5_FOR_EACH_THEORY_STATEMENT {
            ($THEORY:ident) => {
                if TheoryTraits::<{ $THEORY.0 }>::hasNotifyRestart && self.isTheoryEnabled($THEORY)
                {
                    self.theoryOf_id($THEORY).expect("a theory").notifyRestart();
                }
            };
        }

        // notify each theory using the statement above
        CVC5_FOR_EACH_THEORY!(CVC5_FOR_EACH_THEORY_STATEMENT);
    }

    /// Calls ppStaticLearn() on all theories.
    /// Adds any new lemmas learned to the learned vector.
    /// @param in The formula that holds.
    /// @param learned The vector storing the new lemmas learned.
    pub fn ppStaticLearn(&self, r#in: &TNode, learned: &mut Vec<TrustNode>) {
        // Reset the interrupt flag
        self.d_interrupted.set(false);

        // Definition of the statement that is to be run by every theory
        macro_rules! CVC5_FOR_EACH_THEORY_STATEMENT {
            ($THEORY:ident) => {
                if TheoryTraits::<{ $THEORY.0 }>::hasPpStaticLearn {
                    self.theoryOf_id($THEORY)
                        .expect("a theory")
                        .ppStaticLearn(r#in, learned);
                }
            };
        }

        // static learning for each theory using the statement above
        CVC5_FOR_EACH_THEORY!(CVC5_FOR_EACH_THEORY_STATEMENT);
    }

    /// Returns true if the node has a current SAT assignment. If yes, the
    /// argument "value" is set to its value.
    ///
    /// @return true if the literal has a current assignment, and returns the
    /// value in the "value" argument; otherwise false and the "value"
    /// argument is unmodified.
    ///
    /// Without "value", cvc5's overload that does not set it.
    pub fn hasSatValue(&self, n: &TNode, value: Option<&mut bool>) -> bool {
        let propEngine = self.getPropEngine();
        if propEngine.isSatLiteral(n) {
            let mut v = false;
            return propEngine.hasValue(n, value.unwrap_or(&mut v));
        }
        false
    }

    /// is legal elimination
    ///
    /// Returns true if x -> val is a legal elimination of variable x. This is
    /// useful for ppAssert, when x = val is an entailed equality. This
    /// function determines whether indeed x can be eliminated from the
    /// problem via the substitution x -> val.
    ///
    /// The following criteria imply that x -> val is *not* a legal
    /// elimination:
    /// (1) If x is contained in val,
    /// (2) If the type of val is not the same as the type of x,
    /// (3) If val contains an operator that cannot be evaluated, and
    /// produceModels is true. For example, x -> sqrt(2) is not a legal
    /// elimination if we are producing models. This is because we care about
    /// the value of x, and its value must be computed (approximated) by the
    /// non-linear solver.
    pub fn isLegalElimination(&self, x: &TNode, val: &TNode) -> bool {
        Assert!(x.isVar());
        if hasSubterm(val, x, None) {
            return false;
        }
        if val.getType(None) != x.getType(None) {
            return false;
        }
        {
            let opts = self.base.options();
            let opts = opts.borrow();
            if !opts.smt().produceModels || opts.smt().modelVarElimUneval {
                // Don't care about the model, or we allow variables to be
                // eliminated by unevaluatable terms, we can eliminate. Notice
                // that when options().smt.modelVarElimUneval is true, val may
                // contain unevaluatable kinds. This means that e.g. a Boolean
                // variable may be eliminated based on an equality (= b
                // (forall ((x)) (P x))), where its model value is (forall
                // ((x)) (P x)).
                return true;
            }
        }
        // If models are enabled, then it depends on whether the term contains
        // any unevaluable operators like FORALL, SINE, etc. Having such
        // operators makes model construction contain non-constant values for
        // variables, which is not ideal from a user perspective.
        // We also insist on this check since the term to eliminate should
        // never contain quantifiers, or else variable shadowing issues may
        // arise.
        // there should be a model object
        let tm = self.getModel();
        tm.isLegalElimination(val)
    }

    /// Solve the given literal with a theory that owns it. The proof of
    /// tliteral is carried in the trust node. The proof added to
    /// substitutionOut should take this proof into account (when proofs are
    /// enabled).
    ///
    /// @param tin The literal and its proof generator.
    /// @param outSubstitutions The substitution map to add to, if applicable.
    /// @return true iff the literal can be removed from the input, e.g. when
    /// the substitution it entails is added to outSubstitutions.
    pub fn solve(&self, tliteral: &TrustNode, substitutionOut: &TrustSubstitutionMap) -> bool {
        Assert!(tliteral.getKind() == TrustNodeKind::LEMMA);
        // Reset the interrupt flag
        self.d_interrupted.set(false);

        let literal = tliteral.getNode();
        let atom: TNode = if literal.getKind() == Kind::NOT {
            literal[0].clone()
        } else {
            TNode::from(&literal)
        };

        let tid = self.base.env().theoryOf_node(&atom);
        // Note that ppAssert is called before ppRewrite.
        if !self.isTheoryEnabled(tid) {
            // don't throw an exception yet
            // Instead ppStaticRewrite will be called on atom, which may throw
            // an exception if the term is not rewritten.
            return false;
        }

        self.theoryOf_id(tid)
            .expect("a theory")
            .ppAssert(tliteral, substitutionOut)
    }

    /// Preprocess rewrite, called:
    /// (1) on equalities by the preprocessor to rewrite equalities appearing
    /// in the input,
    /// (2) on non-equalities by the theory preprocessor.
    ///
    /// Calls the ppRewrite of the theory of term and adds the associated
    /// skolem lemmas to lems, for details see Theory::ppRewrite.
    pub fn ppRewrite(&self, term: &TNode, lems: &mut Vec<SkolemLemma>) -> TrustNode {
        Assert!(lems.is_empty());
        let tid = self.base.env().theoryOf_node(term);
        // We check whether the theory is enabled here (instead of only during
        // solve), since there are corner cases where facts may involve terms
        // that belong to other theories, e.g. equalities between variables
        // belong to UF when theoryof-mode is `term`.
        if !self.isTheoryEnabled(tid) {
            throw!(LogicException::new(format!(
                "The logic was specified as {}, which doesn't include {}, but got a term for that theory during solving.\nThe term:\n{}",
                self.base.logicInfo().getLogicString(),
                tid,
                term.toString()
            )));
        }
        let trn = self
            .theoryOf_id(tid)
            .expect("a theory")
            .ppRewrite(term, lems);
        // should never introduce a skolem to eliminate an equality
        Assert!(lems.is_empty() || term.getKind() != Kind::EQUAL);
        if !self.isProofEnabled() {
            return trn;
        }
        Assert!(self.d_lazyProof.is_some());
        // if proofs are enabled, must ensure we have proofs for all the
        // skolem lemmas
        for skl in lems.iter_mut() {
            let tskl = skl.d_lemma.clone();
            Assert!(tskl.getKind() == TrustNodeKind::LEMMA);
            if tskl.getGenerator().is_none() {
                let proven = tskl.getProven();
                let tidn = BuiltinProofRuleChecker::mkTheoryIdNode(&self.base.nodeManager(), tid);
                self.lazyProofSteps().addTrustedStep(
                    &proven,
                    TrustId::THEORY_PREPROCESS_LEMMA,
                    &[],
                    &[tidn],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                skl.d_lemma = TrustNode::mkTrustLemma(&proven, Some(&self.lazyProof()));
            }
        }
        // notice that we don't ensure proofs are processed for the returned
        // (rewrite) trust node, this is the responsibility of the caller,
        // i.e. theory preprocessor.
        trn
    }

    /// eikon: `d_lazyProof`, to add steps to.
    fn lazyProofSteps(&self) -> &LazyCDProof {
        self.d_lazyProof
            .as_deref()
            .expect("the lazy proof, which exists when proofs are enabled")
    }

    /// Same as above, but applied only at preprocess time.
    pub fn ppStaticRewrite(&self, term: &TNode) -> TrustNode {
        let tid = self.base.env().theoryOf_node(term);
        if !self.isTheoryEnabled(tid) {
            // If the theory is not enabled, then we require eliminating the
            // term here.
            let tret = self
                .theoryOf_id(THEORY_BUILTIN)
                .expect("a theory")
                .ppStaticRewrite(term);
            if !tret.isNull() {
                return tret;
            }
            throw!(LogicException::new(format!(
                "The logic was specified as {}, which doesn't include {}, but got a preprocessing-time term for that theory.\nThe term:\n{}",
                self.base.logicInfo().getLogicString(),
                tid,
                term.toString()
            )));
        }
        self.theoryOf_id(tid)
            .expect("a theory")
            .ppStaticRewrite(term)
    }

    /// Notify (preprocessed) assertions.
    pub fn notifyPreprocessedAssertions(&self, assertions: &[Node]) {
        // call all the theories
        let mut theoryId = THEORY_FIRST;
        while theoryId < THEORY_LAST {
            if let Some(theory) = self.theoryOf_id(theoryId) {
                theory.ppNotifyAssertions(assertions);
            }
            theoryId.inc();
        }
        let relManager = self.d_relManager.borrow().clone();
        if let Some(relManager) = relManager {
            relManager.notifyPreprocessedAssertions(assertions, true);
        }
    }

    /// Marks a theory propagation from a theory to a theory where a
    /// theory could be the THEORY_SAT_SOLVER for literals coming from
    /// or being propagated to the SAT solver. If the receiving theory
    /// already recieved the literal, the method returns false, otherwise
    /// it returns true.
    ///
    /// @param assertion the normalized assertion being sent
    /// @param originalAssertion the actual assertion that was sent
    /// @param toTheoryId the theory that is on the receiving end
    /// @param fromTheoryId the theory that sent the assertion
    /// @return true if a new assertion, false if theory already got it
    fn markPropagation(
        &self,
        assertion: &TNode,
        originalAssertion: &TNode,
        toTheoryId: TheoryId,
        fromTheoryId: TheoryId,
    ) -> bool {
        let timestamp = *self.d_propagationMapTimestamp.get();
        // What and where we are asserting
        let toAssert = NodeTheoryPair::new(assertion, toTheoryId, Some(timestamp));
        // What and where it came from
        let toExplain = NodeTheoryPair::new(originalAssertion, fromTheoryId, Some(timestamp));

        // See if the theory already got this literal
        if self.d_propagationMap.find(&toAssert).is_some() {
            // The theory already knows this
            return false;
        }

        // Mark the propagation
        self.d_propagationMap.index(&toAssert).set(&toExplain);
        self.d_propagationMapTimestamp.set(&(timestamp + 1));

        true
    }

    /// Assert the formula to the given theory.
    /// @param assertion the assertion to send (not necesserily normalized)
    /// @param original the assertion as it was sent in from the propagating
    /// theory
    /// @param toTheoryId the theory to assert to
    /// @param fromTheoryId the theory that sent it
    pub(crate) fn assertToTheory(
        &self,
        assertion: &TNode,
        originalAssertion: &TNode,
        toTheoryId: TheoryId,
        fromTheoryId: TheoryId,
    ) {
        Assert!(toTheoryId != fromTheoryId);
        if toTheoryId != THEORY_SAT_SOLVER && !self.isTheoryEnabled(toTheoryId) {
            throw!(LogicException::new(format!(
                "The logic was specified as {}, which doesn't include {}, but got an asserted fact to that theory.\nThe fact:\n{}",
                self.base.logicInfo().getLogicString(),
                toTheoryId,
                assertion.toString()
            )));
        }

        if *self.d_inConflict.get() {
            return;
        }

        // If sharing is disabled, things are easy
        if !self.base.logicInfo().isSharingEnabled() {
            Assert!(assertion == originalAssertion);
            if fromTheoryId == THEORY_SAT_SOLVER {
                // Send to the apropriate theory
                let toTheory = self.theoryOf_id(toTheoryId).expect("a theory");
                // We assert it, and we know it's preregistereed
                toTheory.assertFact(assertion, true);
                // Mark that we have more information
                self.d_factsAsserted.set(&true);
            } else {
                Assert!(toTheoryId == THEORY_SAT_SOLVER);
                // Check for propositional conflict
                let mut value = false;
                if self.getPropEngine().hasValue(assertion, &mut value) {
                    if !value {
                        self.markInConflict();
                    } else {
                        return;
                    }
                }
                self.d_propagatedLiterals.push_back(assertion);
            }
            return;
        }

        // determine the actual theory that will process/explain the fact,
        // which is THEORY_BUILTIN if the theory uses the central equality
        // engine
        let toTheoryIdProp = self.theoryExpPropagation(toTheoryId);
        // If sending to the shared solver, it's also simple
        if toTheoryId == THEORY_BUILTIN {
            if self.markPropagation(assertion, originalAssertion, toTheoryIdProp, fromTheoryId) {
                // assert to the shared solver
                let polarity = assertion.getKind() != Kind::NOT;
                let atom: TNode = if polarity {
                    assertion.clone()
                } else {
                    assertion[0].clone()
                };
                self.sharedSolver().assertShared(&atom, polarity, assertion);
            }
            return;
        }

        // Things from the SAT solver are already normalized, so they go
        // directly to the apropriate theory
        if fromTheoryId == THEORY_SAT_SOLVER {
            // We know that this is normalized, so just send it off to the
            // theory
            if self.markPropagation(assertion, originalAssertion, toTheoryIdProp, fromTheoryId) {
                // Is it preregistered
                let preregistered = self.getPropEngine().isSatLiteral(assertion)
                    && self.base.env().theoryOf_node(assertion) == toTheoryId;
                // We assert it
                self.theoryOf_id(toTheoryId)
                    .expect("a theory")
                    .assertFact(assertion, preregistered);
                // Mark that we have more information
                self.d_factsAsserted.set(&true);
            }
            return;
        }

        // Propagations to the SAT solver are just enqueued for pickup by
        // the SAT solver later
        if toTheoryId == THEORY_SAT_SOLVER {
            Assert!(toTheoryIdProp == toTheoryId);
            if self.markPropagation(assertion, originalAssertion, toTheoryId, fromTheoryId) {
                // Enqueue for propagation to the SAT solver
                self.d_propagatedLiterals.push_back(assertion);
                // Check for propositional conflicts
                let mut value = false;
                if self.getPropEngine().hasValue(assertion, &mut value) && !value {
                    self.markInConflict();
                }
            }
            return;
        }

        Assert!(
            assertion.getKind() == Kind::EQUAL
                || (assertion.getKind() == Kind::NOT && assertion[0].getKind() == Kind::EQUAL)
        );

        // Normalize
        let normalizedLiteral = self.base.rewrite(assertion);

        // See if it rewrites false directly -> conflict
        if normalizedLiteral.isConst() && !*normalizedLiteral.getConst::<bool>() {
            // Mark the propagation for explanations
            if self.markPropagation(
                &normalizedLiteral,
                originalAssertion,
                toTheoryIdProp,
                fromTheoryId,
            ) {
                // special case, trust node has no proof generator
                let trnn = TrustNode::mkTrustConflict(&normalizedLiteral, None);
                // Get the explanation (conflict will figure out where it came
                // from)
                self.conflict(&trnn, InferenceId::CONFLICT_REWRITE_LIT, toTheoryId);
            } else {
                Unreachable!();
            }
            return;
        }

        // Try and assert (note that we assert the non-normalized one)
        let mut doAssert =
            self.markPropagation(assertion, originalAssertion, toTheoryIdProp, fromTheoryId);
        if toTheoryIdProp != toTheoryId {
            // The theory uses the central equality engine, hence the mark
            // above (on THEORY_BUILTIN) only records whether the central
            // equality engine knows the literal, e.g., because the owner of
            // the literal asserted it. If the owner is not the theory of the
            // type of the equality, which is possible with
            // --theoryof-mode=term (e.g., THEORY_UF owns (= x t) for a
            // bit-vector variable x), the theory of the type would never
            // receive the literal as a fact. Theories that only reason via
            // the equality engine do not need it, but theories that are not
            // complete for their equalities without their facts do, e.g., the
            // bit-blasting solvers of THEORY_BV and THEORY_FP. We thus track
            // separately whether the theory received it.
            let atom: TNode = if assertion.getKind() == Kind::NOT {
                assertion[0].clone()
            } else {
                assertion.clone()
            };
            let env = self.base.env();
            if env.theoryOf_node(&atom) != toTheoryId
                && env.theoryOf(&atom[0].getType(None)) == toTheoryId
            {
                doAssert =
                    self.markPropagation(assertion, originalAssertion, toTheoryId, fromTheoryId);
            }
        }
        if doAssert {
            // Check if has been pre-registered with the theory
            let preregistered = self.getPropEngine().isSatLiteral(assertion)
                && self.base.env().theoryOf_node(assertion) == toTheoryId;
            // Assert away
            self.theoryOf_id(toTheoryId)
                .expect("a theory")
                .assertFact(assertion, preregistered);
            self.d_factsAsserted.set(&true);
        }
    }

    /// Assert the formula to the appropriate theory.
    /// @param node the assertion
    pub fn assertFact(&self, literal: &TNode) {
        // If we're in conflict, nothing to do
        if *self.d_inConflict.get() {
            return;
        }

        // Get the atom
        let polarity = literal.getKind() != Kind::NOT;
        let atom: TNode = if polarity {
            literal.clone()
        } else {
            literal[0].clone()
        };

        // notify the modules that track every fact
        let factModules: Vec<_> = self
            .d_factModules
            .borrow()
            .iter()
            .map(|tem| tem.get())
            .collect();
        for tem in factModules {
            tem.notifyFact(literal);
        }

        if self.base.logicInfo().isSharingEnabled() {
            // If any shared terms, it's time to do sharing work
            self.sharedSolver().preNotifySharedFact(&atom);

            // If it's an equality, assert it to the shared term manager, even
            // though the terms are not yet shared. As the terms become shared
            // later, the shared terms manager will then add them to the
            // assert the equality to the interested theories
            if atom.getKind() == Kind::EQUAL {
                // Assert it to the the owning theory
                self.assertToTheory(
                    literal,
                    literal,
                    /* to */ self.base.env().theoryOf_node(&atom),
                    /* from */ THEORY_SAT_SOLVER,
                );
                // Shared terms manager will assert to interested theories
                // directly, as the terms become shared
                self.assertToTheory(
                    literal,
                    literal,
                    /* to */ THEORY_BUILTIN,
                    /* from */ THEORY_SAT_SOLVER,
                );

                // Now, let's check for any atom triggers from lemmas
                let mut it = self.d_atomRequests.getAtomIterator(&atom);
                while !it.done() {
                    let request = it.get();
                    let toAssert = if polarity {
                        request.d_atom.clone()
                    } else {
                        request.d_atom.notNode()
                    };
                    self.assertToTheory(&toAssert, literal, request.d_toTheory, THEORY_SAT_SOLVER);
                    if self.base.options().borrow().theory().eeMode == EqEngineMode::CENTRAL {
                        // Also send to THEORY_BUILTIN, similar to above
                        self.assertToTheory(
                            &toAssert,
                            literal,
                            /* to */ THEORY_BUILTIN,
                            /* from */ THEORY_SAT_SOLVER,
                        );
                    }
                    it.next();
                }
            } else {
                // Not an equality, just assert to the appropriate theory
                let tid = self.base.env().theoryOf_node(&atom);
                self.assertToTheory(
                    literal,
                    literal,
                    /* to */ tid,
                    /* from */ THEORY_SAT_SOLVER,
                );
                // A theory that uses the central equality engine but explains
                // its own propagations (see
                // Theory::expUsingCentralEqualityEngine) may assert this
                // literal (e.g., a Boolean select of arrays) to the central
                // equality engine, which may then use it as an assumption when
                // explaining a propagation of THEORY_BUILTIN. We record that
                // THEORY_BUILTIN got this literal from the SAT solver, as we
                // do for equalities by asserting them to THEORY_BUILTIN above.
                // Otherwise, getExplanation() asks THEORY_BUILTIN to explain
                // the literal, whose explanation is the literal itself.
                if self.usesCentralEqualityEngine(tid)
                    && !<dyn Theory>::expUsingCentralEqualityEngine(tid)
                {
                    self.markPropagation(literal, literal, THEORY_BUILTIN, THEORY_SAT_SOLVER);
                }
            }
        } else {
            // Assert the fact to the appropriate theory directly
            self.assertToTheory(
                literal,
                literal,
                /* to */ self.base.env().theoryOf_node(&atom),
                /* from */ THEORY_SAT_SOLVER,
            );
        }
    }

    /// Called by the output channel to propagate literals and facts
    /// @return false if immediate conflict
    pub(crate) fn propagate(&self, literal: &TNode, theory: TheoryId) -> bool {
        if self.base.isOutputOn(OutputTag::THEORY_EVENTS) {
            let out = self.base.output(OutputTag::THEORY_EVENTS);
            let out = &mut *out.borrow_mut();
            stream!(
                out,
                "(propagate ",
                self.base.context().getLevel(),
                " ",
                theory,
                " ",
                literal,
                ")",
                endl
            );
        }

        // Get the atom
        let polarity = literal.getKind() != Kind::NOT;
        let atom: TNode = if polarity {
            literal.clone()
        } else {
            literal[0].clone()
        };

        if self.base.logicInfo().isSharingEnabled() && atom.getKind() == Kind::EQUAL {
            if self.getPropEngine().isSatLiteral(literal) {
                // We propagate SAT literals to SAT
                self.assertToTheory(
                    literal,
                    literal,
                    /* to */ THEORY_SAT_SOLVER,
                    /* from */ theory,
                );
            }
            if theory != THEORY_BUILTIN {
                // Assert to the shared terms database
                self.assertToTheory(
                    literal,
                    literal,
                    /* to */ THEORY_BUILTIN,
                    /* from */ theory,
                );
            }
        } else {
            // Just send off to the SAT solver
            Assert!(self.getPropEngine().isSatLiteral(literal));
            self.assertToTheory(
                literal,
                literal,
                /* to */ THEORY_SAT_SOLVER,
                /* from */ theory,
            );
        }

        !*self.d_inConflict.get()
    }

    /// Returns the equality status of the two terms, from the theory
    /// that owns the domain type.  The types of a and b must be the same.
    pub fn getEqualityStatus(&self, a: &TNode, b: &TNode) -> EqualityStatus {
        AssertEqual!(a.getType(None), b.getType(None));
        self.sharedSolver().getEqualityStatus(a, b)
    }

    /// Get difficulty map, which populates dmap, mapping preprocessed
    /// assertions to a value that estimates their difficulty for solving the
    /// current problem.
    ///
    /// For details, see theory/difficuly_manager.h.
    pub fn getDifficultyMap(&self, dmap: &mut BTreeMap<Node, Node>, includeLemmas: Option<bool>) {
        let includeLemmas = includeLemmas.unwrap_or(false);
        let relManager = self.d_relManager.borrow().clone();
        Assert!(relManager.is_some());
        relManager
            .expect("the relevance manager, made for --produce-difficulty")
            .getDifficultyMap(dmap, includeLemmas);
    }

    /// Get incomplete id, valid when isModelUnsound is true.
    pub fn getModelUnsoundId(&self) -> IncompleteId {
        *self.d_modelUnsoundId.get()
    }

    /// Get unsound id, valid when isRefutationUnsound is true.
    pub fn getRefutationUnsoundId(&self) -> IncompleteId {
        *self.d_refutationUnsoundId.get()
    }

    /// Returns the value that a theory that owns the type of var currently
    /// has (or null if none);
    pub fn getCandidateModelValue(&self, var: &TNode) -> Node {
        if var.isConst() {
            // the model value of a constant must be itself
            return Node::from(var);
        }
        Assert!(
            self.sharedSolver().isShared(var),
            "node {} is not shared",
            var.toString()
        );
        let tid = self.base.env().theoryOf(&var.getType(None));
        self.theoryOf_id(tid)
            .expect("a theory")
            .getCandidateModelValue(var)
    }

    /// Returns an explanation of the node propagated to the SAT solver.
    pub fn getExplanation(&self, node: &TNode) -> TrustNode {
        let polarity = node.getKind() != Kind::NOT;
        let atom: TNode = if polarity {
            node.clone()
        } else {
            node[0].clone()
        };

        // If we're not in shared mode, explanations are simple
        let mut texplanation;
        if !self.base.logicInfo().isSharingEnabled() {
            let theory = self.theoryOf(&atom).expect("a theory");
            texplanation = theory.explain(node);
            let explanation = texplanation.getNode();
            if self.isProofEnabled() {
                texplanation.debugCheckClosed(
                    &self.base.options().borrow(),
                    "te-proof-exp",
                    "texplanation no share",
                    false,
                );
                // check if no generator, if so, add THEORY_LEMMA
                if texplanation.getGenerator().is_none() {
                    let proven = texplanation.getProven();
                    let tid = theory.getId();
                    let tidn =
                        BuiltinProofRuleChecker::mkTheoryIdNode(&self.base.nodeManager(), tid);
                    self.lazyProofSteps().addTrustedStep(
                        &proven,
                        TrustId::THEORY_LEMMA,
                        &[],
                        &[tidn],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                    texplanation = TrustNode::mkTrustPropExp(
                        &Node::from(node),
                        &explanation,
                        Some(&self.lazyProof()),
                    );
                }
            }
        } else {
            // Initial thing to explain
            let toExplain = NodeTheoryPair::new(
                node,
                THEORY_SAT_SOLVER,
                Some(*self.d_propagationMapTimestamp.get()),
            );
            Assert!(self.d_propagationMap.find(&toExplain).is_some());

            // Create the workplace for explanations
            let mut vec = vec![self.d_propagationMap.index(&toExplain).get().clone()];
            // Process the explanation
            texplanation = self.getExplanation_vec(&mut vec);
        }
        // notify the conflict as a lemma
        for tem in self.modules() {
            tem.notifyLemma(
                &texplanation.getProven(),
                InferenceId::EXPLAINED_PROPAGATION,
                LemmaProperty::NONE,
                &[],
                &[],
            );
        }
        if self.base.isOutputOn(OutputTag::THEORY_EVENTS) {
            let out = self.base.output(OutputTag::THEORY_EVENTS);
            let out = &mut *out.borrow_mut();
            stream!(
                out,
                "(explain ",
                self.base.context().getLevel(),
                " ",
                node,
                " ",
                texplanation.getNode(),
                ")",
                endl
            );
        }
        texplanation
    }

    /// Ensure atoms from the given node are sent to the given theory
    pub(crate) fn ensureLemmaAtoms(&self, n: &TNode, atomsTo: TheoryId) {
        Assert!(atomsTo != THEORY_LAST);
        let collectAtoms = AtomsCollect::default();
        NodeVisitor::<AtomsCollect>::run(&collectAtoms, n);
        self.ensureLemmaAtoms_atoms(&collectAtoms.getAtoms(), atomsTo);
    }

    /// Ensure that the given atoms are sent to the given theory
    fn ensureLemmaAtoms_atoms(&self, atoms: &[TNode], atomsTo: TheoryId) {
        for atom in atoms {
            // Non-equality atoms are either owned by theory or they don't make
            // sense
            if atom.getKind() != Kind::EQUAL {
                continue;
            }

            // The equality
            let mut eq = Node::from(atom);
            // Simple normalization to not repeat stuff
            if eq[0] > eq[1] {
                eq = eq[1].eqNode(&eq[0]);
            }

            // Rewrite the equality
            let eqNormalized = self.base.rewrite(atom);

            // If the equality is a boolean constant, we send immediately
            if eqNormalized.isConst() {
                if *eqNormalized.getConst::<bool>() {
                    self.assertToTheory(
                        &eq,
                        &eqNormalized,
                        /* to */ atomsTo,
                        /* Sat solver */ THEORY_SAT_SOLVER,
                    );
                } else {
                    // Use notEq and notEqNormalized to ensure deterministic
                    // node ID assignments
                    let notEq = eq.notNode();
                    let notEqNormalized = eqNormalized.notNode();
                    self.assertToTheory(
                        &notEq,
                        &notEqNormalized,
                        /* to */ atomsTo,
                        /* Sat solver */ THEORY_SAT_SOLVER,
                    );
                }
                continue;
            } else if eqNormalized.getKind() != Kind::EQUAL {
                Assert!(
                    eqNormalized.getKind() == Kind::SKOLEM
                        || (eqNormalized.getKind() == Kind::NOT
                            && eqNormalized[0].getKind() == Kind::SKOLEM)
                );
                // this happens for Boolean term equalities V = true that are
                // rewritten to V, we should skip
                //  TODO : revisit this
                continue;
            }

            // If the normalization did the just flips, keep the flip
            if eqNormalized[0] == eq[1] && eqNormalized[1] == eq[0] {
                eq = eqNormalized.clone();
            }

            // Check if the equality is already known by the sat solver
            let propEngine = self.getPropEngine();
            if propEngine.isSatLiteral(&eqNormalized) {
                let mut value = false;
                if propEngine.hasValue(&eqNormalized, &mut value) {
                    if value {
                        self.assertToTheory(&eq, &eqNormalized, atomsTo, THEORY_SAT_SOLVER);
                        continue;
                    } else {
                        // Use notEq and notEqNormalized to ensure
                        // deterministic node ID assignments
                        let notEq = eq.notNode();
                        let notEqNormalized = eqNormalized.notNode();
                        self.assertToTheory(&notEq, &notEqNormalized, atomsTo, THEORY_SAT_SOLVER);
                        continue;
                    }
                }
            }

            // If the theory is asking about a different form, or the form is
            // ok but if will go to a different theory then we must figure it
            // out
            if eqNormalized != eq || self.base.env().theoryOf_node(&eq) != atomsTo {
                // If you get eqNormalized, send atoms[i] to atomsTo
                self.d_atomRequests.add(&eqNormalized, &eq, atomsTo);
            }
        }
    }

    /// Adds a new lemma, returning its status.
    /// @param node The lemma
    /// @param id The inference identifier for the lemma
    /// @param p The properties of the lemma.
    /// @param atomsTo The theory that atoms of the lemma should be sent to
    /// @param from The theory that sent the lemma (THEORY_LAST if omitted).
    pub(crate) fn lemma(
        &self,
        tlemma: &TrustNode,
        id: InferenceId,
        p: LemmaProperty,
        from: Option<TheoryId>,
    ) {
        let from = from.unwrap_or(THEORY_LAST);
        let mut tlemma = tlemma.clone();
        Assert!(
            tlemma.getKind() == TrustNodeKind::LEMMA || tlemma.getKind() == TrustNodeKind::CONFLICT
        );
        // note that conflict processing may turn a conflict into a lemma
        let isConflict = tlemma.getKind() == TrustNodeKind::CONFLICT;
        // eikon: the conflict processor is left out (see the header).

        // Print the clause as it is sent to the SAT solver, i.e. after conflict
        // processing and, for conflicts, after explaining with theory
        // combination. The theory-local form of a conflict is printed by
        // TheoryEngine::conflict.
        if self.base.isOutputOn(OutputTag::THEORY_EVENTS) {
            let out = self.base.output(OutputTag::THEORY_EVENTS);
            let out = &mut *out.borrow_mut();
            stream!(
                out,
                if isConflict {
                    "(conflict-clause "
                } else {
                    "(lemma "
                },
                self.base.context().getLevel(),
                " ",
                from,
                " ",
                id,
                " ",
                tlemma.getProven(),
                ")",
                endl
            );
        }

        // get the node
        let lemma = tlemma.getProven();

        // must rewrite when checking here since we may have shadowing in rare
        // cases, e.g. lazy lambda lifting lemmas
        Assert!(
            !hasFreeVar(&self.base.rewrite(&lemma)),
            "Lemma {} from {} has a free variable",
            lemma.toString(),
            from
        );

        // when proofs are enabled, we ensure the trust node has a generator
        // by adding a trust step to the lazy proof maintained by this class
        if self.isProofEnabled() {
            // ensure proof: set THEORY_LEMMA if no generator is provided
            if tlemma.getGenerator().is_none() {
                // add theory lemma step to proof
                let tidn = BuiltinProofRuleChecker::mkTheoryIdNode(&self.base.nodeManager(), from);
                self.lazyProofSteps().addTrustedStep(
                    &lemma,
                    TrustId::THEORY_LEMMA,
                    &[],
                    &[tidn],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                // update the trust node
                tlemma = TrustNode::mkTrustLemma(&lemma, Some(&self.lazyProof()));
            }
            // ensure closed
            tlemma.debugCheckClosed(
                &self.base.options().borrow(),
                "te-proof-debug",
                "TheoryEngine::lemma_initial",
                true,
            );
        }

        // assert the lemma
        self.getPropEngine().assertLemma(id, &tlemma, p, from);

        // If specified, we must add this lemma to the set of those that need
        // to be justified, where note we pass all auxiliary lemmas in
        // skAsserts as well, since these by extension must be justified as
        // well.
        let modules = self.modules();
        if !modules.is_empty() {
            let mut skAsserts = Vec::new();
            let mut sks = Vec::new();
            let retLemma = self.getPropEngine().getPreprocessedTerm(
                &tlemma.getProven(),
                Some(&mut skAsserts),
                Some(&mut sks),
            );

            // notify the modules of the lemma
            for tem in modules {
                // don't notify theory modules of their own lemmas
                if tem.getId() != from {
                    tem.notifyLemma(&retLemma, id, p, &skAsserts, &sks);
                }
            }
        }

        // Mark that we added some lemmas
        self.d_lemmasAdded.set(true);
    }

    /// set in conflict
    fn markInConflict(&self) {
        macro_rules! CVC5_FOR_EACH_THEORY_STATEMENT {
            ($THEORY:ident) => {
                self.theoryOf_id($THEORY)
                    .expect("a theory")
                    .notifyInConflict();
            };
        }
        CVC5_FOR_EACH_THEORY!(CVC5_FOR_EACH_THEORY_STATEMENT);
        self.d_inConflict.set(&true);
    }

    /// Called by the theories to notify of a conflict.
    ///
    /// @param conflict The trust node containing the conflict and its proof
    /// generator (if it exists),
    /// @param id The inference identifier for the conflict.
    /// @param theoryId The theory that sent the conflict
    pub(crate) fn conflict(&self, tconflict: &TrustNode, id: InferenceId, theoryId: TheoryId) {
        Assert!(tconflict.getKind() == TrustNodeKind::CONFLICT);

        let conflict = tconflict.getNode();
        if self.base.isOutputOn(OutputTag::THEORY_EVENTS) {
            let out = self.base.output(OutputTag::THEORY_EVENTS);
            let out = &mut *out.borrow_mut();
            stream!(
                out,
                "(conflict ",
                self.base.context().getLevel(),
                " ",
                theoryId,
                " ",
                id,
                " ",
                conflict,
                ")",
                endl
            );
        }
        // doesn't require proof generator, yet, since THEORY_LEMMA is added
        // below
        tconflict.debugCheckClosed(
            &self.base.options().borrow(),
            "te-proof-debug",
            "TheoryEngine::conflict_initial",
            false,
        );

        // Mark that we are in conflict
        self.markInConflict();

        // In the multiple-theories case, we need to reconstruct the conflict
        if self.base.logicInfo().isSharingEnabled() {
            // Create the workplace for explanations
            let mut vec = vec![NodeTheoryPair::new(
                &conflict,
                theoryId,
                Some(*self.d_propagationMapTimestamp.get()),
            )];

            // Process the explanation
            let tncExp = self.getExplanation_vec(&mut vec);
            let fullConflict = tncExp.getNode();

            if self.isProofEnabled() {
                tncExp.debugCheckClosed(
                    &self.base.options().borrow(),
                    "te-proof-debug",
                    "TheoryEngine::conflict_explained_sharing",
                    true,
                );
                let lazyProof = self.lazyProofSteps();
                if let Some(g) = tconflict.getGenerator() {
                    lazyProof.addLazyStep(
                        &tconflict.getProven(),
                        &g,
                        false,
                        "LazyCDProof::addLazyStep",
                        false,
                    );
                } else {
                    // add theory lemma step
                    let tidn =
                        BuiltinProofRuleChecker::mkTheoryIdNode(&self.base.nodeManager(), theoryId);
                    let conf = tconflict.getProven();
                    lazyProof.addTrustedStep(
                        &conf,
                        TrustId::THEORY_LEMMA,
                        &[],
                        &[tidn],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                }
                // store the explicit step, which should come from a different
                // generator, e.g. d_tepg.
                let proven = tncExp.getProven();
                let g = tncExp
                    .getGenerator()
                    .expect("the generator of the explanation");
                Assert!(!std::ptr::addr_eq(
                    Rc::as_ptr(&g),
                    lazyProof as *const LazyCDProof
                ));
                lazyProof.addLazyStep(&proven, &g, false, "LazyCDProof::addLazyStep", false);
                pfgEnsureClosed(
                    &self.base.options().borrow(),
                    &proven,
                    Some(lazyProof as &dyn ProofGenerator),
                    "te-proof-debug",
                    "TheoryEngine::conflict_during",
                    true,
                );
                let fullConflictNeg = fullConflict.notNode();
                // eikon: without the vectors `children` and `args`, which
                // cvc5 fills here and does not read.
                if conflict == self.d_false {
                    AlwaysAssert!(proven == fullConflictNeg);
                } else if !CDProof::isSame(&fullConflict, &conflict) {
                    // ------------------------- explained
                    // fullConflict => conflict
                    // ------------------------- IMPLIES_ELIM  ---------- from theory
                    // ~fullConflict V conflict                ~conflict
                    // -------------------------------------------------- RESOLUTION
                    // ~fullConflict
                    let provenOr = self
                        .base
                        .nodeManager()
                        .mkNode(Kind::OR, (&proven[0].notNode(), &proven[1]));
                    lazyProof.addStep(
                        &provenOr,
                        ProofRule::IMPLIES_ELIM,
                        std::slice::from_ref(&proven),
                        &[],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                    lazyProof.addStep(
                        &fullConflictNeg,
                        ProofRule::RESOLUTION,
                        &[provenOr, conflict.notNode()],
                        &[self.d_true.clone(), conflict.clone()],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                }
            }
            // pass the processed trust node
            let tconf = TrustNode::mkTrustConflict(
                &fullConflict,
                self.d_lazyProof
                    .clone()
                    .map(|lp| lp as Rc<dyn ProofGenerator>)
                    .as_ref(),
            );
            Assert!(self.properConflict(&fullConflict));
            if self.isProofEnabled() {
                tconf.debugCheckClosed(
                    &self.base.options().borrow(),
                    "te-proof-debug",
                    "TheoryEngine::conflict:sharing",
                    true,
                );
            }
            self.lemma(&tconf, id, LemmaProperty::NONE, Some(theoryId));
        } else {
            // When only one theory, the conflict should need no processing
            Assert!(self.properConflict(&conflict));
            // pass the trust node that was sent from the theory
            self.lemma(tconflict, id, LemmaProperty::NONE, Some(theoryId));
        }
    }

    /// Called externally to notify that the current branch is incomplete.
    pub fn setModelUnsound(&self, id: IncompleteId) {
        self.setModelUnsound_theory(THEORY_NONE, id);
    }

    /// Called externally that we are unsound (user-context).
    pub fn setRefutationUnsound(&self, id: IncompleteId) {
        self.setRefutationUnsound_theory(THEORY_NONE, id);
    }

    /// Called by the theories to notify that the current branch is
    /// incomplete.
    pub(crate) fn setModelUnsound_theory(&self, theory: TheoryId, id: IncompleteId) {
        if self.base.isOutputOn(OutputTag::THEORY_EVENTS) {
            let out = self.base.output(OutputTag::THEORY_EVENTS);
            let out = &mut *out.borrow_mut();
            stream!(
                out,
                "(model-unsound ",
                self.base.context().getLevel(),
                " ",
                theory,
                " ",
                id,
                ")",
                endl
            );
        }
        self.d_modelUnsound.set(&true);
        self.d_modelUnsoundId.set(&id);
    }

    /// Called by the theories to notify that we are unsound (user-context).
    pub(crate) fn setRefutationUnsound_theory(&self, theory: TheoryId, id: IncompleteId) {
        if self.base.isOutputOn(OutputTag::THEORY_EVENTS) {
            let out = self.base.output(OutputTag::THEORY_EVENTS);
            let out = &mut *out.borrow_mut();
            stream!(
                out,
                "(refutation-unsound ",
                self.base.context().getLevel(),
                " ",
                theory,
                " ",
                id,
                ")",
                endl
            );
        }
        self.d_refutationUnsound.set(&true);
        self.d_refutationUnsoundId.set(&id);
    }

    /// Computes the explanation by traversing the propagation graph and
    /// asking relevant theories to explain the propagations. Initially
    /// the explanation vector should contain only the element (node, theory)
    /// where the node is the one to be explained, and the theory is the
    /// theory that sent the literal.
    fn getExplanation_vec(&self, explanationVector: &mut Vec<NodeTheoryPair>) -> TrustNode {
        Assert!(explanationVector.len() == 1);
        let conclusion = explanationVector[0].d_node.clone();
        // if the theory explains using the central equality engine, we always
        // start with THEORY_BUILTIN.
        explanationVector[0].d_theory = self.theoryExpPropagation(explanationVector[0].d_theory);
        let mut lcp: Option<Rc<LazyCDProof>> = None;
        if self.isProofEnabled() {
            // We do not use auto-symmetry in this proof, since in very rare
            // cases, it is possible that the proof of explanations is cyclic
            // when considering (dis)equalities modulo symmetry, where such a
            // proof looks like:
            // x = y
            // -----
            //   A    ...
            // ----------
            //   y = x
            // Notice that this complication arises since propagations
            // consider equalities that are not in rewritten form. This
            // complication would not exist otherwise. It is the shared term
            // database that introduces these unrewritten equalities; it must
            // do so since theory combination requires communicating
            // arrangements between shared terms, and the rewriter for
            // arithmetic equalities does not preserve terms, e.g. x=y may
            // become x+-1*y=0.
            let pnm = self
                .base
                .env()
                .getProofNodeManager()
                .expect("a proof node manager when proofs are produced");
            lcp = Some(Rc::new(LazyCDProof::new(
                &pnm,
                None,
                None,
                "TheoryEngine::LazyCDProof::getExplanation",
                false,
                true,
            )));
        }
        let mut i = 0; // Index of the current literal we are processing

        // the overall explanation, in the order the literals are found (the
        // order of node ids would not be deterministic)
        let mut exp: Vec<TNode> = Vec::new();
        let mut expSet: HashSet<TNode> = HashSet::default();
        // vector of trust nodes to explain at the end
        let mut texplains: Vec<(TheoryId, TrustNode)> = Vec::new();
        // cache of nodes we have already explained by some theory
        let mut cache: HashMap<Node, usize> = HashMap::default();

        while i < explanationVector.len() {
            // Get the current literal to explain
            let toExplain = explanationVector[i].clone();

            if let Some(&ts) = cache.get(&toExplain.d_node)
                && ts < toExplain.d_timestamp
            {
                i += 1;
                continue;
            }
            cache.insert(toExplain.d_node.clone(), toExplain.d_timestamp);

            // If a true constant or a negation of a false constant we can
            // ignore it
            if (toExplain.d_node.isConst() && *toExplain.d_node.getConst::<bool>())
                || (toExplain.d_node.getKind() == Kind::NOT
                    && toExplain.d_node[0].isConst()
                    && !*toExplain.d_node[0].getConst::<bool>())
            {
                i += 1;
                // if we are building a proof
                if let Some(lcp) = &lcp {
                    // ------------------MACRO_SR_PRED_INTRO
                    // toExplain.d_node
                    lcp.addStep(
                        &toExplain.d_node,
                        ProofRule::MACRO_SR_PRED_INTRO,
                        &[],
                        std::slice::from_ref(&toExplain.d_node),
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                }
                continue;
            }

            // If from the SAT solver, keep it
            if toExplain.d_theory == THEORY_SAT_SOLVER {
                if expSet.insert(TNode::from(&explanationVector[i].d_node)) {
                    exp.push(TNode::from(&explanationVector[i].d_node));
                }
                i += 1;
                // it will be a free assumption in the proof
                continue;
            }

            // If an and, expand it
            if toExplain.d_node.getKind() == Kind::AND {
                let nchild = toExplain.d_node.getNumChildren();
                for k in 0..nchild {
                    let newExplain = NodeTheoryPair::new(
                        &toExplain.d_node[k],
                        toExplain.d_theory,
                        Some(toExplain.d_timestamp),
                    );
                    explanationVector.push(newExplain);
                }
                if lcp.is_some() {
                    // delay explanation, use a dummy trust node
                    let tnAndExp =
                        TrustNode::mkTrustPropExp(&toExplain.d_node, &toExplain.d_node, None);
                    texplains.push((THEORY_LAST, tnAndExp));
                }
                i += 1;
                continue;
            }

            // See if it was sent to the theory by another theory
            if let Some(find) = self.d_propagationMap.find(&toExplain) {
                let found = find.get().clone();
                // There is some propagation, check if its a timely one
                if found.d_timestamp < toExplain.d_timestamp {
                    explanationVector.push(found.clone());
                    i += 1;

                    if lcp.is_some() && toExplain.d_node != found.d_node {
                        // delay explanation, use a dummy trust node that says
                        // that (*find).second.d_node explains
                        // toExplain.d_node.
                        let tnRewExp =
                            TrustNode::mkTrustPropExp(&toExplain.d_node, &found.d_node, None);
                        texplains.push((THEORY_LAST, tnRewExp));
                    }
                    continue;
                }
            }
            // It was produced by the theory, so ask for an explanation
            let texplanation = self
                .sharedSolver()
                .explain(&toExplain.d_node, toExplain.d_theory);
            if lcp.is_some() {
                texplanation.debugCheckClosed(
                    &self.base.options().borrow(),
                    "te-proof-exp",
                    "texplanation",
                    false,
                );
                // should prove the propagation we asked for
                Assert!(
                    texplanation.getKind() == TrustNodeKind::PROP_EXP
                        && texplanation.getProven()[1] == toExplain.d_node
                );
                // We add it to the list of theory explanations, to be
                // processed at the end of this method. We wait to explain
                // here because it may be that a later explanation may preempt
                // the need for proving this step. For instance, if the
                // conclusion lit is later added as an assumption in the final
                // explanation. This avoids cyclic proofs.
                texplains.push((toExplain.d_theory, texplanation.clone()));
            }
            let explanation = texplanation.getNode();

            Assert!(
                explanation != toExplain.d_node,
                "wasn't sent to you, so why are you explaining it trivially, for fact {}",
                explanation.toString()
            );
            // Mark the explanation
            let newExplain = NodeTheoryPair::new(
                &explanation,
                toExplain.d_theory,
                Some(toExplain.d_timestamp),
            );
            explanationVector.push(newExplain);

            i += 1;
        }

        // make the explanation node
        let expNode = if exp.is_empty() {
            // Normalize to true
            self.base.nodeManager().mkConst(&true)
        } else if exp.len() == 1 {
            // All the same, or just one
            Node::from(&exp[0])
        } else {
            let conjunction: Vec<Node> = exp.iter().map(Node::from).collect();
            self.base.nodeManager().mkNode(Kind::AND, &conjunction)
        };
        // if we are building a proof, go back through the explanations and
        // build the proof
        if let Some(lcp) = lcp {
            // Now, go back and add the necessary steps of theory explanations,
            // i.e. add those that prove things that aren't in the final
            // explanation. We iterate in reverse order so that most recent
            // steps take priority. This avoids cyclic proofs in the lazy proof
            // we are building (lcp).
            for (ttid, trn) in texplains.iter().rev() {
                Assert!(trn.getKind() == TrustNodeKind::PROP_EXP);
                let proven = trn.getProven();
                Assert!(proven.getKind() == Kind::IMPLIES);
                let tConc = Node::from(&proven[1]);
                if expSet.contains(&*tConc) {
                    // already added to proof
                    continue;
                }
                // remember that we've explained this formula, to avoid cycles
                // in lcp
                expSet.insert(TNode::from(&tConc));
                let ttid = *ttid;
                let tExp = Node::from(&proven[0]);
                if ttid == THEORY_LAST {
                    if tConc == tExp {
                        // dummy trust node, do AND expansion
                        Assert!(tConc.getKind() == Kind::AND);
                        // tConc[0] ... tConc[n]
                        // ---------------------- AND_INTRO
                        // tConc
                        let pfChildren: Vec<Node> = tConc.begin().map(Node::from).collect();
                        lcp.addStep(
                            &tConc,
                            ProofRule::AND_INTRO,
                            &pfChildren,
                            &[],
                            false,
                            CDPOverwrite::ASSUME_ONLY,
                        );
                        continue;
                    }
                    // otherwise should hold by rewriting
                    AssertEqual!(self.base.rewrite(&tConc), self.base.rewrite(&tExp));
                    // tExp
                    // ---- MACRO_SR_PRED_TRANSFORM
                    // tConc
                    lcp.addStep(
                        &tConc,
                        ProofRule::MACRO_SR_PRED_TRANSFORM,
                        std::slice::from_ref(&tExp),
                        std::slice::from_ref(&tConc),
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                    continue;
                }
                if tExp == tConc {
                    // trivial
                    continue;
                }
                //       ------------- Via theory
                // tExp  tExp => tConc
                // ---------------------------------MODUS_PONENS
                // tConc
                if let Some(g) = trn.getGenerator() {
                    lcp.addLazyStep(&proven, &g, false, "LazyCDProof::addLazyStep", false);
                } else {
                    // otherwise, trusted theory lemma
                    let tidn =
                        BuiltinProofRuleChecker::mkTheoryIdNode(&self.base.nodeManager(), ttid);
                    lcp.addTrustedStep(
                        &proven,
                        TrustId::THEORY_LEMMA,
                        &[],
                        &[tidn],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                }
                let pfChildren = vec![trn.getNode(), proven.clone()];
                lcp.addStep(
                    &tConc,
                    ProofRule::MODUS_PONENS,
                    &pfChildren,
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            }
            // If we don't have a step and the conclusion is not part of the
            // explanation (for unit T-conflicts), it must be by symmetry. We
            // must do this manually since lcp does not have auto-symmetry
            // enabled due to the complication mentioned above.
            if !lcp.hasStep(&conclusion) && !expSet.contains(&*conclusion) {
                let sconc = CDProof::getSymmFact(&conclusion);
                if !sconc.isNull() {
                    lcp.addStep(
                        &conclusion,
                        ProofRule::SYMM,
                        std::slice::from_ref(&sconc),
                        &[],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                } else {
                    DebugUnhandled!(
                        "TheoryEngine::getExplanation: no step found for conclusion {}",
                        conclusion.toString()
                    );
                }
            }
            // store in the proof generator
            let trn = self.d_tepg.mkTrustExplain(&conclusion, &expNode, &lcp);
            // return the trust node
            return trn;
        }

        TrustNode::mkTrustPropExp(&conclusion, &expNode, None)
    }

    /// Are proofs enabled?
    fn isProofEnabled(&self) -> bool {
        self.base.env().isTheoryProofProducing()
    }

    /// Check that the theory assertions are satisfied in the model.
    /// This function is called from the smt engine's checkModel routine.
    pub fn checkTheoryAssertionsWithModel(&self, hardFailure: bool) {
        let mut hasFailure = false;
        let mut serror = String::new();
        // If possible, get the list of relevant assertions. Those that are
        // not relevant will be skipped.
        let mut relevantAssertions: HashSet<TNode> = HashSet::default();
        let mut hasRelevantAssertions = false;
        let relManager = self.d_relManager.borrow().clone();
        if let Some(relManager) = relManager {
            relevantAssertions = relManager.getRelevantAssertions(&mut hasRelevantAssertions);
        }
        let mut theoryId = THEORY_FIRST;
        while theoryId < THEORY_LAST {
            if let Some(theory) = self.theoryOf_id(theoryId)
                && self.isTheoryEnabled(theoryId)
            {
                let facts: Vec<Node> = theory
                    .facts_begin()
                    .map(|a| a.d_assertion.clone())
                    .collect();
                for assertion in facts {
                    if hasRelevantAssertions && !relevantAssertions.contains(&*assertion) {
                        // not relevant, skip
                        continue;
                    }
                    let atom: TNode = if assertion.getKind() == Kind::NOT {
                        assertion[0].clone()
                    } else {
                        TNode::from(&assertion)
                    };
                    if atom.getKind() == Kind::FORALL
                        && TermUtil::hasInstConstAttr(&Node::from(&atom))
                    {
                        // Quantified formulas with instantiation constants are
                        // internal to counterexample-guided quantifier
                        // instantiation, and need not be satisfied by the
                        // model, e.g. if the counterexample lemma they occur
                        // in is disabled.
                        continue;
                    }
                    let model = self.tc().getModel();
                    let val = model.getValue(&assertion);
                    if val != self.d_true {
                        let mut ss = String::new();
                        for child in assertion.begin() {
                            let value = model.getValue(child);
                            ss +=
                                &format!("getValue({}): {}\n", child.toString(), value.toString());
                        }
                        ss += &format!(" {theoryId} has an asserted fact that");
                        if val == self.d_false {
                            ss += " the model doesn't satisfy.\n";
                        } else {
                            ss += " the model may not satisfy.\n";
                        }
                        ss += &format!(
                            "The fact: {}\nModel value: {}\n",
                            assertion.toString(),
                            val.toString()
                        );
                        if hardFailure {
                            if val == self.d_false {
                                // Always an error if it is false
                                hasFailure = true;
                                serror += &ss;
                            } else {
                                // Otherwise just a warning. Notice this case
                                // may happen for assertions with unevaluable
                                // operators, e.g. transcendental functions. It
                                // also may happen for separation logic, where
                                // check-model support is limited.
                                let warning = self.base.warning();
                                crate::stream!(&mut *warning.borrow_mut(), ss);
                            }
                        }
                    }
                }
            }
            theoryId.inc();
        }
        if hasFailure {
            InternalError!("{}", serror);
        }
    }

    /// Forwards an entailment check according to the given theoryOfMode.
    /// See theory.h for documentation on entailmentCheck().
    pub fn entailmentCheck(&self, mode: TheoryOfMode, lit: &TNode) -> (bool, Node) {
        let atom: TNode = if lit.getKind() == Kind::NOT {
            lit[0].clone()
        } else {
            lit.clone()
        };
        if atom.getKind() == Kind::AND
            || atom.getKind() == Kind::OR
            || atom.getKind() == Kind::IMPLIES
        {
            // Boolean connective, recurse
            let mut children = Vec::new();
            let pol = lit.getKind() != Kind::NOT;
            let is_conjunction = pol == (lit.getKind() == Kind::AND);
            for i in 0..atom.getNumChildren() {
                let mut ch = Node::from(&atom[i]);
                if pol == (lit.getKind() == Kind::IMPLIES && i == 0) {
                    ch = atom[i].negate();
                }
                let chres = self.entailmentCheck(mode, &ch);
                if chres.0 {
                    if !is_conjunction {
                        return chres;
                    } else {
                        children.push(chres.1);
                    }
                } else if !chres.0 && is_conjunction {
                    return (false, Node::null());
                }
            }
            if is_conjunction {
                (true, self.base.nodeManager().mkNode(Kind::AND, &children))
            } else {
                (false, Node::null())
            }
        } else if atom.getKind() == Kind::ITE
            || (atom.getKind() == Kind::EQUAL && atom[0].getType(None).isBoolean())
        {
            let pol = lit.getKind() != Kind::NOT;
            for r in 0..2 {
                let mut ch = Node::from(&atom[0]);
                if r == 1 {
                    ch = ch.negate();
                }
                let chres = self.entailmentCheck(mode, &ch);
                if chres.0 {
                    let mut ch2 = Node::from(
                        &atom[if atom.getKind() == Kind::ITE {
                            r + 1
                        } else {
                            1
                        }],
                    );
                    if pol
                        == (if atom.getKind() == Kind::ITE {
                            true
                        } else {
                            r == 1
                        })
                    {
                        ch2 = ch2.negate();
                    }
                    let chres2 = self.entailmentCheck(mode, &ch2);
                    if chres2.0 {
                        return (
                            true,
                            self.base
                                .nodeManager()
                                .mkNode(Kind::AND, (&chres.1, &chres2.1)),
                        );
                    } else {
                        break;
                    }
                }
            }
            (false, Node::null())
        } else {
            // it is a theory atom
            let tid = <dyn Theory>::theoryOf_node(&atom, Some(mode), None);
            let th = self.theoryOf_id(tid);

            Assert!(th.is_some());
            th.expect("a theory").entailmentCheck(lit)
        }
    }

    /// "Spend" a resource during a search or preprocessing.
    pub fn spendResource(&self, r: Resource) {
        self.base.env().getResourceManager().spendResource(r);
    }

    /// Register theory proof rule checkers to the given proof checker
    pub fn initializeProofChecker(&self, pc: &ProofChecker) {
        let mut id = THEORY_FIRST;
        while id < THEORY_LAST {
            if let Some(prc) = self.theoryOf_id(id).expect("a theory").getProofChecker() {
                prc.registerTo(pc);
            }
            id.inc();
        }
    }

    /// Get a pointer to the rewriter owned by the associated Env.
    fn getRewriter(&self) -> Rc<Rewriter> {
        self.base.env().getRewriter()
    }
}
