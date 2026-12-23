//! Port of src/smt/env.{h,cpp}.
//!
//! The solver environment owns the contexts and shared rewriting, evaluation,
//! options, and resource state. The solver registers the theory rewriters.
//! Shutdown support waits for its port. User plugins are left out
//! (docs/porting.md, "User plugins are not supported"). The oracle checker and
//! separation-logic heap are excluded by safe mode.

use std::cell::{Cell, OnceCell, RefCell};
use std::rc::{Rc, Weak};

use crate::base::configuration::Configuration;
use crate::base::ostream::{cerr, cout, ostream};
use crate::base::output::null_os;
use crate::context::cdhashset::CDHashSet;
use crate::context::context::{Context, UserContext};
use crate::options::base_options::{OutputTag, stringToOutputTag};
use crate::options::smt_options::ProofMode;
use crate::proof::method_id::MethodId;
use crate::proof::proof_node_manager::ProofNodeManager;
use crate::smt::proof_manager::PfManager;
use crate::theory::evaluator::Evaluator;
use crate::theory::rewriter::Rewriter;
use crate::theory::theory::Theory;
use crate::theory::trust_substitutions::TrustSubstitutionMap;
use crate::theory::{THEORY_BOOL, THEORY_UF, TheoryId};
use crate::util::hash::HashMap;
use crate::util::resource_manager::ResourceManager;
use crate::util::statistics_registry::StatisticsRegistry;
use crate::{
    Assert, CardinalityClass, LogicInfo, Node, NodeManager, Options, TNode, TypeNode, Unhandled,
    isCardinalityClassFinite,
};

pub struct Env {
    // Context-dependent values drop before their contexts. The rewriter drops
    // before the resource manager, and both drop before the statistics registry.
    d_boolTermSkolems: CDHashSet<Node>,
    d_topLevelSubs: RefCell<Option<Rc<TrustSubstitutionMap>>>,
    d_nm: Rc<NodeManager>,
    d_context: Rc<Context>,
    d_userContext: Rc<UserContext>,
    d_proofNodeManager: RefCell<Weak<ProofNodeManager>>,
    /// The proof manager, which the solver engine owns
    d_pfManager: RefCell<Weak<PfManager>>,
    d_rewriter: Rc<Rewriter>,
    /// The evaluators, which finishInit makes
    d_evalRew: OnceCell<Evaluator>,
    d_eval: OnceCell<Evaluator>,
    /// The logic, which SolverEngine, a friend, sets.
    pub(crate) d_logic: RefCell<Rc<LogicInfo>>,
    d_options: Rc<RefCell<Options>>,
    d_resourceManager: Rc<ResourceManager>,
    d_statisticsRegistry: Rc<StatisticsRegistry>,
    d_uninterpretedSortOwner: Cell<TheoryId>,
}

impl Env {
    pub fn new(nm: &NodeManager, opts: Option<&Options>) -> Rc<Self> {
        let d_context = Context::new();
        let d_userContext = UserContext::new();
        let d_rewriter = Rewriter::new(nm);
        let mut options = Options::default();
        if let Some(opts) = opts {
            options.copyValues(opts);
        }
        let d_statisticsRegistry = Rc::new(StatisticsRegistry::new(
            Some(options.base().statisticsInternal),
            Some(options.base().statisticsAll),
            None,
        ));
        d_statisticsRegistry
            .registerTimer("global::totalTime", None)
            .start();
        let d_options = Rc::new(RefCell::new(options));
        let d_resourceManager = Rc::new(ResourceManager::new(&d_statisticsRegistry, &d_options));
        d_rewriter.setResourceManager(Some(Rc::clone(&d_resourceManager)));
        Rc::new(Self {
            d_boolTermSkolems: CDHashSet::new(&d_userContext),
            d_topLevelSubs: RefCell::default(),
            d_nm: nm.this(),
            d_context,
            d_userContext,
            d_proofNodeManager: RefCell::default(),
            d_pfManager: RefCell::default(),
            d_rewriter,
            d_evalRew: OnceCell::new(),
            d_eval: OnceCell::new(),
            d_logic: RefCell::new(Rc::new(LogicInfo::new())),
            d_options,
            d_resourceManager,
            d_statisticsRegistry,
            d_uninterpretedSortOwner: Cell::new(THEORY_UF),
        })
    }

    pub fn getNodeManager(&self) -> Rc<NodeManager> {
        Rc::clone(&self.d_nm)
    }

    /// Finish initializing this, with the proof manager when proofs are
    /// produced. The solver engine owns the proof manager and makes it after
    /// configuring its options.
    pub fn finishInit(self: &Rc<Self>, pm: Option<&Rc<PfManager>>) {
        if let Some(pm) = pm {
            *self.d_pfManager.borrow_mut() = Rc::downgrade(pm);
        }
        self.finishInit_pnm(pm.map(|pm| pm.getProofNodeManager()).as_ref());
    }

    /// eikon: `finishInit` given a proof node manager without a proof
    /// manager, for the unit tests and the comparison driver, which make
    /// their own as cvc5's test drivers do (by setting `d_proofNodeManager`
    /// as a friend).
    ///
    /// It begins with what begins cvc5's `finishInit`: the string alphabet
    /// can be set after Env construction, so the evaluators are made once
    /// the solver options have been finalized.
    pub fn finishInit_pnm(self: &Rc<Self>, pnm: Option<&Rc<ProofNodeManager>>) {
        // The string alphabet can be set after Env construction. Initialize the
        // evaluators once the solver options have been finalized.
        let alphaCard = Some(self.d_options.borrow().strings().stringsAlphaCard as u32);
        let evalRew = self
            .d_evalRew
            .set(Evaluator::new(Some(&self.d_rewriter), alphaCard));
        let eval = self.d_eval.set(Evaluator::new(None, alphaCard));
        Assert!(evalRew.is_ok() && eval.is_ok());
        if let Some(pnm) = pnm {
            Assert!(self.getProofNodeManager().is_none());
            *self.d_proofNodeManager.borrow_mut() = Rc::downgrade(pnm);
            self.d_rewriter.finishInit(self);
        }
        let subs = TrustSubstitutionMap::new(self, &self.d_userContext, None, None, None);
        self.d_topLevelSubs.replace(Some(subs));
        let options = self.d_options.borrow();
        self.d_statisticsRegistry
            .setStatsAll(options.base().statisticsAll);
        self.d_statisticsRegistry
            .setStatsInternal(options.base().statisticsInternal);
    }

    pub fn getContext(&self) -> Rc<Context> {
        Rc::clone(&self.d_context)
    }

    pub fn getUserContext(&self) -> Rc<UserContext> {
        Rc::clone(&self.d_userContext)
    }

    /// Get the proof manager, if proofs are produced
    pub fn getProofManager(&self) -> Option<Rc<PfManager>> {
        self.d_pfManager.borrow().upgrade()
    }

    pub fn getProofNodeManager(&self) -> Option<Rc<ProofNodeManager>> {
        self.d_proofNodeManager.borrow().upgrade()
    }

    pub fn isProofProducing(&self) -> bool {
        self.getProofNodeManager().is_some()
    }

    pub fn isSatProofProducing(&self) -> bool {
        self.isProofProducing() && self.d_options.borrow().smt().proofMode != ProofMode::PP_ONLY
    }

    pub fn isTheoryProofProducing(&self) -> bool {
        self.isProofProducing()
            && matches!(
                self.d_options.borrow().smt().proofMode,
                ProofMode::FULL | ProofMode::FULL_STRICT
            )
    }

    pub fn getRewriter(&self) -> Rc<Rewriter> {
        Rc::clone(&self.d_rewriter)
    }

    pub fn getEvaluator(&self, useRewriter: bool) -> &Evaluator {
        if useRewriter {
            self.d_evalRew
                .get()
                .expect("finishInit makes the evaluators")
        } else {
            self.d_eval.get().expect("finishInit makes the evaluators")
        }
    }

    pub fn getTopLevelSubstitutions(&self) -> Rc<TrustSubstitutionMap> {
        self.d_topLevelSubs
            .borrow()
            .as_ref()
            .expect("top-level substitutions require Env::finishInit")
            .clone()
    }

    pub fn getLogicInfo(&self) -> Rc<LogicInfo> {
        Rc::clone(&self.d_logic.borrow())
    }

    /// Replace the active logic during solver initialization.
    ///
    /// eikon only: for the tests that make an environment without a
    /// SolverEngine, which sets `d_logic` itself.
    pub fn setLogicInfo(&self, logic: LogicInfo) {
        Assert!(logic.isLocked());
        *self.d_logic.borrow_mut() = Rc::new(logic);
    }

    pub fn getStatisticsRegistry(&self) -> Rc<StatisticsRegistry> {
        Rc::clone(&self.d_statisticsRegistry)
    }

    pub fn getOptions(&self) -> Rc<RefCell<Options>> {
        Rc::clone(&self.d_options)
    }

    pub fn getResourceManager(&self) -> Rc<ResourceManager> {
        Rc::clone(&self.d_resourceManager)
    }

    pub fn isOutputOn(&self, tag: OutputTag) -> bool {
        self.d_options.borrow().base().outputTagHolder[tag as usize]
    }

    pub fn isOutputOn_name(&self, tag: &str) -> bool {
        self.isOutputOn(stringToOutputTag(tag))
    }

    pub fn output_name(&self, tag: &str) -> Rc<RefCell<dyn ostream>> {
        self.output(stringToOutputTag(tag))
    }

    pub fn output(&self, tag: OutputTag) -> Rc<RefCell<dyn ostream>> {
        if self.isOutputOn(tag) {
            // eikon: cvc5's options().base.out; --out is expert, so it is the
            // standard output (docs/porting.md, "Safe mode decides the scope").
            cout()
        } else {
            null_os()
        }
    }

    pub fn isVerboseOn(&self, level: i64) -> bool {
        !Configuration::isMuzzledBuild() && self.d_options.borrow().base().verbosity >= level
    }

    pub fn verbose(&self, level: i64) -> Rc<RefCell<dyn ostream>> {
        if self.isVerboseOn(level) {
            // eikon: cvc5's options().base.err; --err is expert, so it is the
            // standard error.
            cerr()
        } else {
            null_os()
        }
    }

    pub fn warning(&self) -> Rc<RefCell<dyn ostream>> {
        self.verbose(0)
    }

    pub fn evaluate(&self, n: &TNode, args: &[Node], vals: &[Node], useRewriter: bool) -> Node {
        self.getEvaluator(useRewriter).eval(n, args, vals, None)
    }

    pub fn evaluate_visited(
        &self,
        n: &TNode,
        args: &[Node],
        vals: &[Node],
        visited: &HashMap<Node, Node>,
        useRewriter: bool,
    ) -> Node {
        self.getEvaluator(useRewriter)
            .eval(n, args, vals, Some(visited))
    }

    pub fn rewriteViaMethod(&self, n: &TNode, idr: MethodId) -> Node {
        match idr {
            MethodId::RW_REWRITE => self.d_rewriter.rewrite(n),
            MethodId::RW_EXT_REWRITE => self.d_rewriter.extendedRewrite(n, Some(false)),
            MethodId::RW_EXT_REWRITE_AGG => self.d_rewriter.extendedRewrite(n, Some(true)),
            MethodId::RW_REWRITE_EQ_EXT => self.d_rewriter.rewriteEqualityExt(n),
            MethodId::RW_EVALUATE => self.evaluate(n, &[], &[], false),
            MethodId::RW_IDENTITY => Node::from(n),
            _ => Unhandled!("Env::rewriteViaMethod: no rewriter for {idr}"),
        }
    }

    pub fn isFiniteType(&self, tn: &TypeNode) -> bool {
        self.isFiniteCardinalityClass(tn.getCardinalityClass())
    }

    pub fn isFiniteCardinalityClass(&self, cc: CardinalityClass) -> bool {
        isCardinalityClassFinite(cc, self.d_options.borrow().quantifiers().finiteModelFind)
    }

    pub fn isFirstClassType(&self, tn: &TypeNode) -> bool {
        // re-first-class is an expert option fixed to false in safe mode.
        !tn.isRegExp() && tn.isFirstClass()
    }

    pub fn setUninterpretedSortOwner(&self, theory: TheoryId) {
        self.d_uninterpretedSortOwner.set(theory);
    }

    pub fn getUninterpretedSortOwner(&self) -> TheoryId {
        self.d_uninterpretedSortOwner.get()
    }

    pub fn theoryOf(&self, tn: &TypeNode) -> TheoryId {
        <dyn Theory>::theoryOf(tn, Some(self.getUninterpretedSortOwner()))
    }

    pub fn theoryOf_node(&self, node: &TNode) -> TheoryId {
        let tid = <dyn Theory>::theoryOf_node(
            node,
            Some(self.d_options.borrow().theory().theoryOfMode),
            Some(self.getUninterpretedSortOwner()),
        );
        if tid == THEORY_BOOL && self.isBooleanTermSkolem(node) {
            THEORY_UF
        } else {
            tid
        }
    }

    pub fn registerBooleanTermSkolem(&self, k: &Node) {
        Assert!(k.isVar());
        self.d_boolTermSkolems.insert(k);
    }

    pub fn isBooleanTermSkolem(&self, k: &TNode) -> bool {
        k.isVar() && self.d_boolTermSkolems.contains(&Node::from(k))
    }
}
