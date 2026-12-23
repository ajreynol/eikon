//! Port of src/smt/solver_engine.{h,cpp}.
//!
//! SolverEngine: the main public entry point of libcvc5.
//!
//! The main entry point into the cvc5 library's SMT interface.
//!
//! eikon: the engine lives in an `Rc` (`SolverEngine::new`), as its
//! resource-out listener points back to it. Its parts that others point to
//! (the environment, the state, the context manager, the SMT solver and
//! driver, the statistics, the listener) are `Rc`s, and its fields are in
//! the order in which cvc5's destructor destroys them. What changes after
//! construction is in `Cell`s and `RefCell`s, so that the methods take
//! `&self`. The environment's logic and options, which cvc5's engine writes
//! as a friend of `Env`, are written through `Env::d_logic` and
//! `Env::getOptions`; SetDefaults changes copies of them (docs/porting.md,
//! "SetDefaults changes a copy of the options"). `ResourceLimitedCall` is a
//! guard whose `Drop` ends the call, also when an exception unwinds through
//! it. The private methods that cvc5's friend `cvc5::Solver` calls are
//! `pub(crate)`. Overloads take a suffix: `setLogic_str`,
//! `checkSat_assumption`, `checkSat_assumptions`, `defineFunction_lambda`,
//! `declareSynthFun_vars`; trailing default parameters are `Option`s. A
//! `const char*` naming the caller is a `&str`, and a `std::map` is a
//! `BTreeMap`. `get-info :time` answers the wall-clock microseconds since
//! the first engine was made, where cvc5 answers `std::clock()`, the
//! processor time, which the standard library cannot read (docs/porting.md
//! compares no timing).
//!
//! Left out, as safe mode excludes them (docs/porting.md, "Safe mode decides
//! the scope"): the driver for deep restarts (`--deep-restart` is expert);
//! abstract values (`--abstract-values` is expert); the test of
//! `--proof-elim-subtypes` (expert, always true) in
//! `eliminateSubtypesForProof`, and of `--assign-function-values` (expert,
//! set only true) in `checkModelAvailable`; what follows the safe-mode
//! exception in `defineFunctionsRec` and `declarePool`; `declareOracleFun`
//! (`--oracles` is expert); and separation logic (`declareSepHeap`,
//! `getSepHeapTypes`, `getSepHeapExpr`, `getSepNilExpr`,
//! `getSepHeapAndNilExpr` and the heap of `getModel`). Not ported:
//! `printStatisticsSafe`, which writes to a file descriptor (as
//! `StatisticsRegistry::printSafe`), and the `Trace` statements (docs/
//! porting.md, "Not built"). cvc5's `Env::shutdown` destroys the rewriter
//! and the resource manager early, the latter before the statistics
//! registry; eikon's `Env` drops them in that order with its other members,
//! so `shutdown` does not call it.
//!
//! `checkProof` gives the proof, once the proof manager has connected and
//! checked it as cvc5's does, to pathos's checker, whose `correct` alone
//! lets `unsat` stand (docs/porting.md, "The rule for `unsat`").
//!
//! `addPlugin` is left out (docs/porting.md, "User plugins are not supported").
//!
//! The overload of `getInstantiationTermVectors` for all quantified formulas
//! is `getInstantiationTermVectors_all`. `getRelevantQuantTermVectors` has no
//! `getDebugInfo`, which only the expert `--dump-instantiations-debug` sets
//! (src/smt/unsat_core_manager.rs). `getQuantifierElimination` counts its
//! query as a query (docs/cvc5-changes.md, "A get-qe query stays asserted
//! without `--incremental`").

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::Rc;
use std::sync::OnceLock;
use std::time::Instant;

use crate::base::configuration::Configuration;
use crate::base::exception::{Exception, IllegalArgumentException, catch, rethrow};
use crate::base::listener::Listener;
use crate::base::modal_exception::{ModalException, RecoverableModalException};
use crate::base::ostream::{cerr, endl, ostream, stringstream};
use crate::expr::node::{Node, TypeCheckingExceptionPrivate};
use crate::expr::node_algorithm::{getFreeVariables, hasFreeVar};
use crate::expr::node_converter::NodeConverter;
use crate::expr::non_closed_node_converter::NonClosedNodeConverter;
use crate::expr::subtype_elim_node_converter::SubtypeElimNodeConverter;
use crate::expr::type_node::TypeNode;
use crate::include::cvc5::cvc5_types::modes::{
    BlockModelsMode, FindSynthTarget, LearnedLitType, ProofComponent, ProofFormat,
};
use crate::options::base_options::OutputTag;
use crate::options::option_exception::FatalOptionException;
use crate::options::options::Options;
use crate::options::{
    self, Category, ModelCoresMode, ProofCheckMode, ProofGranularityMode, SimplificationMode,
    UnsatCoresMode,
};
use crate::preprocessing::passes::synth_rew_rules::SynthRewRulesPass;
use crate::proof::proof_node::Pf;
use crate::proof::trust_id::TrustId;
use crate::proof::unsat_core::UnsatCore;
use crate::smt::abduction_solver::AbductionSolver;
use crate::smt::check_models::CheckModels;
use crate::smt::context_manager::ContextManager;
use crate::smt::env::Env;
use crate::smt::expand_definitions::ExpandDefs;
use crate::smt::find_synth_solver::FindSynthSolver;
use crate::smt::interpolation_solver::InterpolationSolver;
use crate::smt::listeners::ResourceOutListener;
use crate::smt::logic_exception::{LogicException, SafeLogicException};
use crate::smt::model::Model;
use crate::smt::model_blocker::ModelBlocker;
use crate::smt::model_core_builder::ModelCoreBuilder;
use crate::smt::proof_manager::{PfManager, ProofFormatMode, ProofScopeMode};
use crate::smt::quant_elim_solver::QuantElimSolver;
use crate::smt::set_defaults::SetDefaults;
use crate::smt::smt_driver::{SmtDriver, SmtDriverSingleCall};
use crate::smt::smt_mode::SmtMode;
use crate::smt::smt_solver::SmtSolver;
use crate::smt::solver_engine_state::SolverEngineState;
use crate::smt::solver_engine_stats::SolverEngineStatistics;
use crate::smt::sygus_solver::SygusSolver;
use crate::smt::timeout_core_manager::TimeoutCoreManager;
use crate::smt::unsat_core_manager::UnsatCoreManager;
use crate::theory::datatypes::sygus_datatype_utils as dt_sygus_utils;
use crate::theory::logic_info::LogicInfo;
use crate::theory::quantifiers::instantiation_list::{
    InstantiationList, InstantiationVec, SkolemList,
};
use crate::theory::quantifiers_engine::QuantifiersEngine;
use crate::theory::smt_engine_subsolver::{
    SubsolverSetupInfo, assertToSubsolver, initializeSubsolver, initializeSubsolver_env,
};
use crate::theory::theory_model::TheoryModel;
use crate::util::hash::HashSet;
use crate::util::random::Random;
use crate::util::resource_manager::{ResourceManager, Terminator};
use crate::util::result::{Result, Status};
use crate::util::sexpr::{ToSExpr, toSExpr};
use crate::util::statistics_registry::StatisticsRegistry;
use crate::util::statistics_stats::CodeTimer;
use crate::util::synth_result::SynthResult;
use crate::util::utility::container_to_stream;
use crate::{
    AlwaysAssert, Assert, InternalError, InternalSkolemId, Kind, Language, NodeManager, Warning,
    stream, throw,
};

/// eikon: the moment the first SolverEngine was made, from which `get-info
/// :time` counts.
static START: OnceLock<Instant> = OnceLock::new();

/// Utility class to begin and end a call to the solver engine, so that the
/// resource limits apply to it.
struct ResourceLimitedCall<'a> {
    d_slv: &'a SolverEngine,
}

impl<'a> ResourceLimitedCall<'a> {
    fn new(slv: &'a SolverEngine) -> Self {
        slv.beginCall(Some(true));
        Self { d_slv: slv }
    }
}

impl Drop for ResourceLimitedCall<'_> {
    fn drop(&mut self) {
        self.d_slv.endCall();
    }
}

pub struct SolverEngine {
    /// The proof manager, which manages all things related to checking and
    /// printing proofs; made by finishInit when proofs are produced.
    d_pfManager: RefCell<Option<Rc<PfManager>>>,
    /// The unsat core manager, which produces unsat cores and related
    /// information from refutations; made by finishInit with the proof
    /// manager.
    d_ucManager: RefCell<Option<Rc<UnsatCoreManager>>>,
    /// The timeout core manager, made by the first get-timeout-core.
    d_tcm: RefCell<Option<TimeoutCoreManager>>,
    /// The solver for sygus queries
    d_sygusSolver: SygusSolver,
    /// The solver for find-synth queries, made by the first find-synth.
    d_findSynthSolver: RefCell<Option<FindSynthSolver>>,
    /// The solver for abduction queries, made by finishInit when abducts are
    /// produced.
    d_abductSolver: RefCell<Option<AbductionSolver>>,
    /// The solver for interpolation queries, made by finishInit when
    /// interpolants are produced.
    d_interpolSolver: RefCell<Option<InterpolationSolver>>,
    /// The solver for quantifier elimination queries
    d_quantElimSolver: QuantElimSolver,
    /// The SMT solver driver, which makes calls to the SMT solver; set by
    /// finishInit.
    d_smtDriver: RefCell<Option<Rc<dyn SmtDriver>>>,
    /// The SMT solver
    d_smtSolver: Rc<SmtSolver>,
    /// The statistics class
    d_stats: Rc<SolverEngineStatistics>,
    /// The listener for resource outs. Owned here; the resource manager
    /// points at it with a `Weak`.
    #[allow(dead_code)]
    d_routListener: Rc<ResourceOutListener>,
    /// The state of this SolverEngine, which is responsible for maintaining
    /// which SMT mode we are in, the last result, etc.
    d_state: Rc<SolverEngineState>,
    /// The environment object, which contains all utilities that are globally
    /// available to internal code.
    d_env: Rc<Env>,
    /// The logic set by the user. The actual logic, which may extend the
    /// user's logic, lives in the Env class.
    d_userLogic: RefCell<LogicInfo>,
    /// Has the above logic been initialized?
    d_userLogicSet: Cell<bool>,
    /// Have we set a regular option yet? (for --safe-options)
    d_safeOptsSetRegularOption: Cell<bool>,
    /// The regular option we set (for --safe-options)
    d_safeOptsRegularOption: RefCell<String>,
    /// The value of the regular option we set (for --safe-options)
    d_safeOptsRegularOptionValue: RefCell<String>,
    /// Was the option already the default setting
    d_safeOptsSetRegularOptionToDefault: Cell<bool>,
    /// Whether this is an internal subsolver.
    d_isInternalSubsolver: Cell<bool>,
    /// The expand definition module, responsible for expanding definitions
    d_expDef: ExpandDefs,
    /// The utility used for checking models, made by finishInit if
    /// `--check-models` is on.
    d_checkModels: RefCell<Option<CheckModels>>,
    /// The context manager of this SolverEngine, which is responsible for
    /// maintaining which SAT and user contexts are active.
    d_ctxManager: Rc<ContextManager>,
}

impl SolverEngine {
    /// Construct an SolverEngine with the given expression manager.
    /// If provided, optr is a pointer to a set of options that should
    /// initialize the values of the options object owned by this class.
    pub fn new(nm: &NodeManager, optr: Option<&Options>) -> Rc<SolverEngine> {
        START.get_or_init(Instant::now);
        Rc::new_cyclic(|this| {
            let d_env = Env::new(nm, optr);
            let d_state = Rc::new(SolverEngineState::new(&d_env));
            let d_routListener = Rc::new(ResourceOutListener::new(this));
            // listen to resource out
            let listener: Rc<dyn Listener> = d_routListener.clone();
            d_env
                .getResourceManager()
                .registerListener(Rc::downgrade(&listener));
            // make statistics
            let d_stats = Rc::new(SolverEngineStatistics::new(
                &d_env.getStatisticsRegistry(),
                None,
            ));
            // make the SMT solver
            let d_smtSolver = Rc::new(SmtSolver::new(&d_env, &d_stats));
            // make the expand definitions utility, used for getting model values
            let d_expDef = ExpandDefs::new(&d_env);
            // make the context manager
            let d_ctxManager = Rc::new(ContextManager::new(&d_env, &d_state));
            // make the SyGuS solver
            let d_sygusSolver = SygusSolver::new(&d_env, &d_smtSolver);
            // make the quantifier elimination solver
            let d_quantElimSolver = QuantElimSolver::new(&d_env, &d_smtSolver, &d_ctxManager);
            SolverEngine {
                d_pfManager: RefCell::new(None),
                d_ucManager: RefCell::new(None),
                d_tcm: RefCell::new(None),
                d_sygusSolver,
                d_findSynthSolver: RefCell::new(None),
                d_abductSolver: RefCell::new(None),
                d_interpolSolver: RefCell::new(None),
                d_quantElimSolver,
                d_smtDriver: RefCell::new(None),
                d_smtSolver,
                d_stats,
                d_routListener,
                d_state,
                d_env,
                d_userLogic: RefCell::new(LogicInfo::new()),
                d_userLogicSet: Cell::new(false),
                d_safeOptsSetRegularOption: Cell::new(false),
                d_safeOptsRegularOption: RefCell::default(),
                d_safeOptsRegularOptionValue: RefCell::default(),
                d_safeOptsSetRegularOptionToDefault: Cell::new(false),
                d_isInternalSubsolver: Cell::new(false),
                d_expDef,
                d_checkModels: RefCell::new(None),
                d_ctxManager,
            }
        })
    }

    /// Return true if this SolverEngine is fully initialized (post-construction)
    /// by the user.
    pub fn isFullyInited(&self) -> bool {
        self.d_state.isFullyInited()
    }
    /// Return true if a checkSatisfiability() has been made.
    pub fn isQueryMade(&self) -> bool {
        self.d_state.isQueryMade()
    }
    /// Return the user context level.
    pub fn getNumUserLevels(&self) -> usize {
        self.d_ctxManager.getNumUserLevels()
    }
    /// Return the current mode of the solver.
    pub fn getSmtMode(&self) -> SmtMode {
        self.d_state.getMode()
    }
    /// Whether the SmtMode allows for get-value, get-model, get-assignment,
    /// etc. This is equivalent to:
    /// getSmtMode()==SmtMode::SAT || getSmtMode()==SmtMode::SAT_UNKNOWN
    pub fn isSmtModeSat(&self) -> bool {
        let mode = self.getSmtMode();
        mode == SmtMode::SAT || mode == SmtMode::SAT_UNKNOWN
    }

    /// This is called by the destructor, just before destroying the
    /// PropEngine, TheoryEngine, and DecisionEngine (in that order).  It
    /// is important because there are destruction ordering issues
    /// between PropEngine and Theory.
    fn shutdown(&self) {
        self.d_ctxManager.shutdown();
        // eikon: cvc5's `d_env->shutdown()` (above)
    }

    /// Finish initialization: set the logic, the default options, and make
    /// the solvers and the driver. It is done on the first use of the engine
    /// after its options are set.
    pub fn finishInit(&self) {
        if self.d_state.isFullyInited() {
            // already initialized, return
            return;
        }

        // Notice that finishInit is called when options are finalized. If we are
        // parsing smt2, this occurs at the moment we enter "Assert mode", page 52 of
        // SMT-LIB 2.6 standard.

        // set the logic
        let logic = self.getLogicInfo();
        if !logic.isLocked() {
            self.setLogicInternal();
        }

        // set the random seed
        Random::getRandom().setSeed(self.d_env.getOptions().borrow().driver().seed);

        // Call finish init on the set defaults module. This inializes the logic
        // and the best default options based on our heuristics.
        let sdefaults = SetDefaults::new(&self.d_env, self.d_isInternalSubsolver.get());
        let mut logic = (*self.d_env.getLogicInfo()).clone();
        let mut opts = Options::default();
        opts.copyValues(&self.d_env.getOptions().borrow());
        sdefaults.setDefaults(&mut logic, &mut opts);
        self.d_env.getOptions().borrow_mut().copyValues(&opts);
        *self.d_env.d_logic.borrow_mut() = Rc::new(logic);

        if self.d_env.getOptions().borrow().smt().produceProofs {
            // make the proof manager
            *self.d_pfManager.borrow_mut() = Some(PfManager::new(&self.d_env));
            // start the unsat core manager
            *self.d_ucManager.borrow_mut() = Some(Rc::new(UnsatCoreManager::new(
                &self.d_env,
                &self.d_smtSolver,
                &self.pfManager(),
            )));
        }
        if self.d_env.isOutputOn(OutputTag::RARE_DB)
            || self.d_env.isOutputOn(OutputTag::RARE_DB_EXPERT)
        {
            let opts = self.d_env.getOptions();
            let opts = opts.borrow();
            if !opts.smt().produceProofs
                || opts.proof().proofGranularityMode != ProofGranularityMode::DSL_REWRITE
            {
                // eikon: cvc5 also asks for --proof-granularity=dsl-rewrite,
                // an expert option that safe mode refuses and that cvc5 sets
                // itself with proofs (cvc5-changes.md, "Safe-mode errors
                // suggest options that safe mode refuses").
                Warning!("WARNING: -o rare-db requires --produce-proofs", endl);
            }
        }
        // enable proof support in the environment/rewriter
        self.d_env.finishInit(self.d_pfManager.borrow().as_ref());

        self.d_smtSolver.finishInit();

        // make SMT solver driver based on options
        {
            let ctx = &self.d_ctxManager;
            // deep restarts not enabled
            let driver: Rc<dyn SmtDriver> = Rc::new(SmtDriverSingleCall::new(
                &self.d_env,
                &self.d_smtSolver,
                Some(ctx),
            ));
            *self.d_smtDriver.borrow_mut() = Some(driver);
        }

        // global push/pop around everything, to ensure proper destruction
        // of context-dependent data structures
        self.d_ctxManager.setup(&self.smtDriver());

        // subsolvers
        if self.d_env.getOptions().borrow().smt().produceAbducts {
            *self.d_abductSolver.borrow_mut() = Some(AbductionSolver::new(&self.d_env));
        }
        if self.d_env.getOptions().borrow().smt().produceInterpolants {
            *self.d_interpolSolver.borrow_mut() = Some(InterpolationSolver::new(&self.d_env));
        }
        // check models utility
        if self.d_env.getOptions().borrow().smt().checkModels {
            *self.d_checkModels.borrow_mut() = Some(CheckModels::new(&self.d_env));
        }

        AlwaysAssert!(
            self.d_smtSolver.getPropEngine().getAssertionLevel() == 0,
            "The PropEngine has pushed but the SolverEngine hasn't finished initializing!"
        );

        Assert!(self.getLogicInfo().isLocked());

        // store that we are finished initializing
        self.d_state.markFinishInit();
    }

    /// Set the logic of the script.
    /// @throw ModalException, LogicException
    pub fn setLogic(&self, logic: &LogicInfo) {
        if self.d_state.isFullyInited() {
            throw!(ModalException::new(
                "Cannot set logic in SolverEngine after the engine has finished initializing."
            ));
        }
        *self.d_env.d_logic.borrow_mut() = Rc::new(logic.clone());
        *self.d_userLogic.borrow_mut() = logic.clone();
        self.d_userLogicSet.set(true);
        self.setLogicInternal();
    }

    /// Set the logic of the script.
    /// @throw ModalException, LogicException
    pub fn setLogic_str(&self, s: &str) {
        match catch(|| self.setLogic(&LogicInfo::fromLogicString(s))) {
            Ok(()) => {}
            Err(e) if e.is::<IllegalArgumentException>() => {
                throw!(LogicException::new(e.what()))
            }
            Err(e) => rethrow(e),
        }
    }

    /// Has the logic been set by the user?
    pub fn isLogicSet(&self) -> bool {
        self.d_userLogicSet.get()
    }

    /// Get the logic information currently set.
    pub fn getLogicInfo(&self) -> Rc<LogicInfo> {
        self.d_env.getLogicInfo()
    }

    /// Get the logic information set by the user.
    pub fn getUserLogicInfo(&self) -> LogicInfo {
        // Lock the logic to make sure that this logic can be queried. We create a
        // copy of the user logic here to keep this method const.
        let mut res = self.d_userLogic.borrow().clone();
        res.lock();
        res
    }

    /// Set the logic of the script, using the current logic of the
    /// environment, and lock it.
    fn setLogicInternal(&self) {
        Assert!(
            !self.d_state.isFullyInited(),
            "setting logic in SolverEngine but the engine has already finished initializing for this run"
        );
        let mut logic = (*self.d_env.getLogicInfo()).clone();
        logic.lock();
        *self.d_env.d_logic.borrow_mut() = Rc::new(logic);
        self.d_userLogic.borrow_mut().lock();
    }

    /// Set information about the script executing.
    pub fn setInfo(&self, key: &str, value: &str) {
        if key == "filename" {
            self.d_env.getOptions().borrow_mut().write_driver().filename = value.to_owned();
            self.d_env.getStatisticsRegistry().registerValue::<String>(
                "driver::filename",
                Some(value.to_owned()),
                None,
            );
        } else if key == "smt-lib-version" {
            if value != "2" && value != "2.6" {
                let warning = self.d_env.warning();
                stream!(
                    &mut *warning.borrow_mut(),
                    "SMT-LIB version ",
                    value,
                    " unsupported, defaulting to language (and semantics of) SMT-LIB 2.6\n"
                );
            }
            self.getOptions().borrow_mut().write_base().inputLanguage = Language::LANG_SMTLIB_V2_6;
            // also update the output language
            if !self
                .getOptions()
                .borrow()
                .printer()
                .outputLanguageWasSetByUser
            {
                self.setOption("output-language", "smtlib2.6", None);
                self.getOptions()
                    .borrow_mut()
                    .write_printer()
                    .outputLanguageWasSetByUser = false;
            }
        } else if key == "status" {
            self.d_state.notifyExpectedStatus(value);
        }
    }

    /// Return true if given keyword is a valid SMT-LIB v2 get-info flag.
    pub fn isValidGetInfoFlag(&self, key: &str) -> bool {
        matches!(
            key,
            "all-statistics"
                | "error-behavior"
                | "filename"
                | "name"
                | "version"
                | "authors"
                | "status"
                | "time"
                | "reason-unknown"
                | "assertion-stack-levels"
                | "all-options"
        )
    }

    /// Query information about the SMT environment.
    pub fn getInfo(&self, key: &str) -> String {
        if key == "all-statistics" {
            // eikon: toSExpr(begin, end), written out, as the registry lends
            // its statistics one at a time
            let mut ss = stringstream::new();
            stream!(&mut ss, "(");
            let mut first = true;
            self.d_env.getStatisticsRegistry().for_each(|name, sbv| {
                if !first {
                    stream!(&mut ss, " ");
                }
                first = false;
                (name, sbv).toSExpr_out(&mut ss);
            });
            stream!(&mut ss, ")");
            return ss.str();
        }
        if key == "error-behavior" {
            return "immediate-exit".to_owned();
        }
        if key == "filename" {
            return self.d_env.getOptions().borrow().driver().filename.clone();
        }
        if key == "name" {
            return toSExpr(&Configuration::getName());
        }
        if key == "version" {
            return toSExpr(&Configuration::getVersionString());
        }
        if key == "authors" {
            return toSExpr(&format!("the {} authors", Configuration::getName()));
        }
        if key == "status" {
            // sat | unsat | unknown
            let status = self.d_state.getStatus();
            return match status.getStatus() {
                Status::SAT => "sat",
                Status::UNSAT => "unsat",
                _ => "unknown",
            }
            .to_owned();
        }
        if key == "time" {
            // eikon: the wall-clock time (above)
            let start = START.get_or_init(Instant::now);
            return toSExpr(&(start.elapsed().as_micros() as u64));
        }
        if key == "reason-unknown" {
            let status = self.d_state.getStatus();
            if !status.isNull() && status.isUnknown() {
                let mut ss = stringstream::new();
                stream!(&mut ss, status.getUnknownExplanation());
                return ss.str().to_ascii_lowercase();
            } else {
                throw!(RecoverableModalException::new(
                    "Can't get-info :reason-unknown when the last result wasn't unknown!"
                ));
            }
        }
        if key == "assertion-stack-levels" {
            let ulevel = self.d_ctxManager.getNumUserLevels();
            return toSExpr(&ulevel);
        }
        Assert!(key == "all-options");
        // get the options, like all-statistics
        let opts = self.getOptions();
        let opts = opts.borrow();
        let res: Vec<Vec<String>> = options::getNames()
            .into_iter()
            .map(|opt| {
                let value = options::get(&opts, &opt);
                vec![opt, value]
            })
            .collect();
        toSExpr(&res)
    }

    /// Fully type-check the argument, and also type-check that it's
    /// actually Boolean.
    ///
    /// throw@ TypeCheckingException
    fn debugCheckFormals(&self, formals: &[Node], func: &Node) {
        let mut vars: HashSet<Node> = HashSet::default();
        for v in formals {
            if v.getKind() != Kind::BOUND_VARIABLE {
                let mut ss = stringstream::new();
                stream!(
                    &mut ss,
                    "All formal arguments to defined functions must be BOUND_VARIABLEs, but in the\n",
                    "definition of function ",
                    func,
                    ", formal\n",
                    "  ",
                    v,
                    "\n",
                    "has kind ",
                    v.getKind()
                );
                throw!(TypeCheckingExceptionPrivate::new(func, ss.str()));
            }
            if !vars.insert(v.clone()) {
                let mut ss = stringstream::new();
                stream!(
                    &mut ss,
                    "All formal arguments to defined functions must be unique, but a duplicate \
                     variable was used in the definition of function ",
                    func
                );
                throw!(TypeCheckingExceptionPrivate::new(func, ss.str()));
            }
        }
    }

    /// Checks whether formula is a valid function body for func whose formal
    /// argument list is stored in formals. If this method returns normally,
    /// then formula has the type of the range of func's type.
    fn debugCheckFunctionBody(&self, formula: &Node, formals: &[Node], func: &Node) {
        // eikon: --type-checking is expert, and true.
        let typeChecking = true;
        let formulaType = formula.getType(Some(typeChecking));
        let funcType = func.getType(None);
        // We distinguish here between definitions of constants and functions,
        // because the type checking for them is subtly different.  Perhaps we
        // should instead have SolverEngine::defineFunction() and
        // SolverEngine::defineConstant() for better clarity, although then that
        // doesn't match the SMT-LIBv2 standard...
        if !formals.is_empty() {
            let rangeType = funcType.getRangeType();
            if formulaType != rangeType {
                let mut ss = stringstream::new();
                stream!(
                    &mut ss,
                    "Type of defined function does not match its declaration\n",
                    "The function  : ",
                    func,
                    "\n",
                    "Declared type : ",
                    &rangeType,
                    "\n",
                    "The body      : ",
                    formula,
                    "\n",
                    "Body type     : ",
                    &formulaType
                );
                throw!(TypeCheckingExceptionPrivate::new(func, ss.str()));
            }
        } else if formulaType != funcType {
            let mut ss = stringstream::new();
            stream!(
                &mut ss,
                "Declared type of defined constant does not match its definition\n",
                "The constant   : ",
                func,
                "\n",
                "Declared type  : ",
                &funcType,
                "\n",
                "The definition : ",
                formula,
                "\n",
                "Definition type: ",
                &formulaType
            );
            throw!(TypeCheckingExceptionPrivate::new(func, ss.str()));
        }
    }

    /// Declare a constant: notifies the state.
    pub fn declareConst(&self, _c: &Node) {
        self.d_state.notifyDeclaration();
    }

    /// Declare a sort: notifies the state.
    pub fn declareSort(&self, _tn: &TypeNode) {
        self.d_state.notifyDeclaration();
    }

    /// Define function func in the current context to be:
    ///   (lambda (formals) formula)
    /// This adds func to the list of defined functions, which indicates that
    /// all occurrences of func should be replaced by its definition.
    ///
    /// @param func a variable of function type that expects the arguments in
    /// formal
    /// @param formals a list of BOUND_VARIABLE expressions
    /// @param formula The body of the function, must not contain func
    /// @param global True if this definition is global (i.e. should persist
    /// when popping the user context)
    pub fn defineFunction(
        &self,
        func: &Node,
        formals: &[Node],
        formula: &Node,
        global: Option<bool>,
    ) {
        let global = global.unwrap_or(false);
        self.beginCall(None);
        self.debugCheckFormals(formals, func);

        // type check body
        self.debugCheckFunctionBody(formula, formals, func);

        let mut def = formula.clone();
        if !formals.is_empty() {
            let nm = self.d_env.getNodeManager();
            def = nm.mkNode(
                Kind::LAMBDA,
                (&nm.mkNode(Kind::BOUND_VAR_LIST, formals), &def),
            );
        }
        // eliminate subtypes (mixed arithmetic) if proof producing, see cvc5#12754
        let feq = self.eliminateSubtypesForProof(&func.eqNode(&def));
        self.d_smtSolver
            .getAssertions()
            .addDefineFunDefinition(feq, global);
        // Definitions invalidate the previous check-sat result.
        self.d_state.notifyDefinition();
    }

    /// Same as above, with lambda
    pub fn defineFunction_lambda(&self, func: &Node, lambda: &Node, global: Option<bool>) {
        let global = global.unwrap_or(false);
        self.beginCall(None);
        // A define-fun is treated as a (higher-order) assertion. It is provided
        // to the assertions object. It will be added as a top-level substitution
        // within this class, possibly multiple times if global is true.
        // eliminate subtypes (mixed arithmetic) if proof producing, see cvc5#12754
        let feq = self.eliminateSubtypesForProof(&func.eqNode(lambda));
        self.d_smtSolver
            .getAssertions()
            .addDefineFunDefinition(feq, global);
        self.d_state.notifyDefinition();
    }

    /// Define functions recursive
    ///
    /// For each i, this constrains funcs[i] in the current context to be:
    ///   (lambda (formals[i]) formulas[i])
    /// where formulas[i] may contain variables from funcs. Unlike defineFunction
    /// above, we do not add funcs[i] to the set of defined functions. Instead,
    /// we consider funcs[i] to be a free uninterpreted function, and add:
    ///   forall formals[i]. f(formals[i]) = formulas[i]
    /// to the set of assertions in the current context.
    /// This method expects input such that for each i:
    /// - func[i] : a variable of function type that expects the arguments in
    ///   formals[i], and
    /// - formals[i] : a list of BOUND_VARIABLE expressions.
    ///
    /// @param global True if this definition is global (i.e. should persist
    /// when popping the user context)
    ///
    /// eikon: safe mode refuses recursive definitions, so the rest is left
    /// out.
    pub fn defineFunctionsRec(
        &self,
        _funcs: &[Node],
        _formals: &[Vec<Node>],
        _formulas: &[Node],
        _global: Option<bool>,
    ) {
        self.beginCall(None);
        throw!(SafeLogicException::new(
            "Recursive function definitions are not supported in safe mode."
        ));
    }

    /// Define function recursive
    /// Same as above, but for a single function.
    pub fn defineFunctionRec(
        &self,
        func: &Node,
        formals: &[Node],
        formula: &Node,
        global: Option<bool>,
    ) {
        let funcs = vec![func.clone()];
        let formals_multi = vec![formals.to_vec()];
        let formulas = vec![formula.clone()];
        self.defineFunctionsRec(&funcs, &formals_multi, &formulas, global);
    }

    /// Check that a model is available: that the last check-sat answered
    /// sat or unknown, and that models are produced.
    ///
    /// @param c used for giving an error message to indicate the context
    /// this method was called.
    fn checkModelAvailable(&self, c: &str) {
        if self.d_state.getMode() != SmtMode::SAT && self.d_state.getMode() != SmtMode::SAT_UNKNOWN
        {
            throw!(RecoverableModalException::new(format!(
                "Cannot {c} unless immediately preceded by SAT or UNKNOWN response."
            )));
        }

        if !self.d_env.getOptions().borrow().smt().produceModels {
            throw!(ModalException::new(format!(
                "Cannot {c} when produce-models options is off."
            )));
        }
    }

    /// Get the model, if it is available and return a pointer to it
    ///
    /// This ensures that the model is currently available, which means that
    /// SolverEngine is currently in SmtMode::SAT or SmtMode::SAT_UNKNOWN, and
    /// the model can be built.
    ///
    /// @param c used for giving an error message to indicate the context
    /// this method was called.
    fn getAvailableModel(&self, c: &str) -> Rc<dyn TheoryModel> {
        self.checkModelAvailable(c);
        let te = self.d_smtSolver.getTheoryEngine();
        // If the solver is in UNKNOWN mode, we use the latest available model (e.g.,
        // one that was generated for a last call check). Note that the model is SAT
        // context-independent internally, so this works even if the SAT solver has
        // backtracked since the model was generated. We disable the resource manager
        // while building or getting the model. In general, we should not be spending
        // resources while building a model, but this ensures that we return a model
        // if a problem was solved within the allocated resources.
        self.getResourceManager().setEnabled(false);
        let m = if self.d_state.getMode() == SmtMode::SAT_UNKNOWN {
            Some(te.getModel())
        } else {
            te.getBuiltModel()
        };
        self.getResourceManager().setEnabled(true);

        let Some(m) = m else {
            throw!(RecoverableModalException::new(format!(
                "Cannot {c} since model is not available. Perhaps the most recent call to \
                 check-sat was interrupted?"
            )));
        };
        // compute the model core if necessary and not done so already
        if self.d_env.getOptions().borrow().smt().modelCoresMode != ModelCoresMode::NONE
            && !m.isUsingModelCore()
        {
            // If we enabled model cores, we compute a model core for m based on
            // our (expanded) assertions using the model core builder utility.
            // Notice that we get the assertions using the
            // getAssertionsInternal, which does not impact whether we are in
            // "sat" mode
            let mut asserts = self.getAssertionsInternal();
            self.d_smtSolver
                .getPreprocessor()
                .applySubstitutions_vec(&mut asserts);
            let mcb = ModelCoreBuilder::new(&self.d_env);
            let mode = self.d_env.getOptions().borrow().smt().modelCoresMode;
            mcb.setModelCore(&asserts, &m, mode);
        }

        m
    }

    /// Get the proof of false from the SAT solver, if the last check-sat
    /// answered unsat.
    fn getAvailableSatProof(&self) -> Option<Pf> {
        if self.d_state.getMode() != SmtMode::UNSAT {
            throw!(RecoverableModalException::new(
                "Cannot get proof unless immediately preceded by UNSAT response."
            ));
        }
        if self.d_env.isSatProofProducing() {
            // get the proof from the prop engine
            let pe = self.d_smtSolver.getPropEngine();
            let pePfn = pe.getProof(None);
            Assert!(pePfn.is_some());
            pePfn
        } else {
            let assertions = self.d_smtSolver.getPreprocessedAssertions();
            // if not SAT proof producing, we construct a trusted step here
            let mut ps = Vec::new();
            let pnm = self.pfManager().getProofNodeManager();
            for a in assertions {
                // skip true assertions
                if !a.isConst() || !*a.getConst::<bool>() {
                    ps.push(pnm.mkAssume(&a));
                }
            }
            // since we do not have the theory lemmas, this is an SMT refutation
            // trust step, not a SAT refutation.
            let nm = self.d_env.getNodeManager();
            let fnode = nm.mkConst(&false);
            pnm.mkTrustedNode(TrustId::SMT_REFUTATION, &ps, &[], &fnode)
        }
    }

    /// Get the quantifiers engine, throwing a ModalException naming c when
    /// quantifiers are not present.
    fn getAvailableQuantifiersEngine(&self, c: &str) -> Rc<QuantifiersEngine> {
        let Some(qe) = self.d_smtSolver.getQuantifiersEngine() else {
            let mut ss = stringstream::new();
            stream!(&mut ss, "Cannot ", c, " when quantifiers are not present.");
            throw!(ModalException::new(ss.str()));
        };
        qe
    }

    /// Check satisfiability of the current assertions.
    pub fn checkSat(&self) -> Result {
        let _call = ResourceLimitedCall::new(self);
        self.checkSatInternal(&[])
    }

    /// Check satisfiability of the current assertions and an assumption.
    pub fn checkSat_assumption(&self, assumption: &Node) -> Result {
        let _call = ResourceLimitedCall::new(self);
        let mut assump = Vec::new();
        if !assumption.isNull() {
            assump.push(assumption.clone());
        }
        self.checkSatInternal(&assump)
    }

    /// Check satisfiability of the current assertions and assumptions.
    pub fn checkSat_assumptions(&self, assumptions: &[Node]) -> Result {
        let _call = ResourceLimitedCall::new(self);
        self.checkSatInternal(assumptions)
    }

    /// Check satisfiability (used for query and check-sat).
    fn checkSatInternal(&self, assumptions: &[Node]) -> Result {
        self.ensureWellFormedTerms(assumptions, "checkSat");

        // update the state to indicate we are about to run a check-sat
        self.d_state.notifyCheckSat();

        // Call the SMT solver driver to check for satisfiability. Note that in the
        // case of options like e.g. deep restarts, this may invokve multiple calls
        // to check satisfiability in the underlying SMT solver
        let r = self.smtDriver().checkSat(assumptions);

        // notify our state of the check-sat result
        self.d_state.notifyCheckSatResult(&r, None);

        let (checkModels, checkProofs, checkUnsatCores, statisticsEveryQuery) = {
            let opts = self.d_env.getOptions();
            let opts = opts.borrow();
            (
                opts.smt().checkModels,
                opts.smt().checkProofs,
                opts.smt().checkUnsatCores,
                opts.base().statisticsEveryQuery,
            )
        };
        // Check that SAT results generate a model correctly.
        if checkModels && r.getStatus() == Status::SAT {
            self.checkModel(None);
        }
        // Check that UNSAT results generate a proof correctly.
        if checkProofs && r.getStatus() == Status::UNSAT {
            self.checkProof();
        }
        // Check that UNSAT results generate an unsat core correctly.
        if checkUnsatCores && r.getStatus() == Status::UNSAT {
            let _checkUnsatCoreTimer = CodeTimer::new(&self.d_stats.d_checkUnsatCoreTime, None);
            self.checkUnsatCore();
        }

        if statisticsEveryQuery {
            self.printStatisticsDiff();
        }

        // set the filename on the result
        let filename = self.d_env.getOptions().borrow().driver().filename.clone();
        Result::new_named(&r, filename)
    }

    /// Get a timeout core, which computes a subset of the current assertions
    /// that cause a timeout.
    pub fn getTimeoutCore(&self, assumptions: &[Node]) -> (Result, Vec<Node>) {
        let _call = ResourceLimitedCall::new(self);
        let mut tcmRef = self.d_tcm.borrow_mut();
        let tcm = tcmRef.get_or_insert_with(|| TimeoutCoreManager::new(&self.d_env));
        // refresh the assertions, to ensure we have applied preprocessing to
        // all current assertions
        self.smtDriver().refreshAssertions();
        // get the preprocessed assertions
        let passerts: Vec<Node> = self
            .d_smtSolver
            .getPreprocessedAssertions()
            .into_iter()
            .map(|a| a.clone())
            .collect();
        let ppsm = self.d_smtSolver.getPreprocessedSkolemMap();
        let mut ppSkolemMap: BTreeMap<usize, Node> = BTreeMap::new();
        for pk in ppsm {
            ppSkolemMap.insert(*pk.getKey(), pk.get().clone());
        }
        let ret = tcm.getTimeoutCore(&passerts, &ppSkolemMap, assumptions);
        // convert the preprocessed assertions to input assertions
        let mut core: Vec<Node> = Vec::new();
        if assumptions.is_empty() {
            if !ret.1.is_empty() {
                core = self.ucManager().convertPreprocessedToInput(&ret.1, true);
            }
        } else {
            // not necessary to convert, since we computed the assumptions
            // already
            core = ret.1;
        }
        // A call to get-timeout-core is the same as a check-sat, except that
        // the solver that has the model/proof is the SMT solver owned by the
        // timeout core manager.
        let solver = tcm.getSubSolver();
        Assert!(solver.is_some());
        self.d_state.notifyCheckSatResult(&ret.0, solver.as_ref());
        (ret.0, core)
    }

    /// Get a list of the assumptions of the last check-sat that are in its
    /// unsat core.
    pub fn getUnsatAssumptions(&self) -> Vec<Node> {
        // see if another solver engine was responsible for the last status
        if let Some(ssolver) = self.d_state.getStatusSolver() {
            return ssolver.getUnsatAssumptions();
        }
        if !self.d_env.getOptions().borrow().smt().unsatAssumptions {
            throw!(ModalException::new(
                "Cannot get unsat assumptions when produce-unsat-assumptions option is off."
            ));
        }
        if self.d_state.getMode() != SmtMode::UNSAT {
            throw!(RecoverableModalException::new(
                "Cannot get unsat assumptions unless immediately preceded by UNSAT."
            ));
        }
        let core = self.getUnsatCoreInternal(None);
        let mut res = Vec::new();
        let mut asserts = self.d_smtSolver.getAssertions();
        let assumps = asserts.getAssumptions();
        for e in assumps.iter() {
            if core.getCore().contains(e) {
                res.push(e.clone());
            }
        }
        res
    }

    /// Add a formula to the current context: preprocess, do per-theory
    /// setup, use processAssertionList(), asserting to T-solver for
    /// literals and conjunction of literals.  Returns false if
    /// immediately determined to be inconsistent.
    pub fn assertFormula(&self, formula: &Node) {
        self.beginCall(None);
        self.ensureWellFormedTerm(formula, "assertFormula");
        self.assertFormulaInternal(formula);
        // Assertions invalidate the previous check-sat result. Note that the call
        // to beginCall above may have reset the state of the SAT solver, hence we
        // cannot e.g. get unsat cores or unsat assumptions anymore.
        self.d_state.notifyAssertion();
    }

    /// If we are proof producing and don't permit subtypes, eliminate them
    /// from n.
    fn eliminateSubtypesForProof(&self, n: &Node) -> Node {
        // If we are proof producing and don't permit subtypes, we rewrite now.
        // Otherwise we will have an assumption with mixed arithmetic which is
        // not permitted in proofs that cannot be eliminated, and will require a
        // trust step.
        // We don't care if we are an internal subsolver, as this rewriting only
        // impacts having exportable, complete proofs, which is not an issue for
        // internal subsolvers.
        if self.d_env.isProofProducing() && !self.d_isInternalSubsolver.get() {
            let senc = SubtypeElimNodeConverter::new(&self.d_env.getNodeManager());
            return senc.convert(n, None);
        }
        n.clone()
    }

    /// Internal version of assertFormula
    fn assertFormulaInternal(&self, formula: &Node) {
        // as an optimization we do not check whether formula is well-formed here, and
        // defer this check for certain cases within the assertions module.
        // note we could throw a warning here if formula and f are different,
        // but currently don't.
        let f = self.eliminateSubtypesForProof(formula);
        self.d_smtSolver.getAssertions().assertFormula(&f);
    }

    // --------------------------------------------------------------------------
    //  Handling SyGuS commands
    // --------------------------------------------------------------------------

    /// Add variable declaration.
    ///
    /// Declared SyGuS variables may be used in SyGuS constraints, in which
    /// they are assumed to be universally quantified.
    pub fn declareSygusVar(&self, var: &Node) {
        self.beginCall(None);
        self.d_sygusSolver.declareSygusVar(var);
    }

    /// Add a function-to-synthesize declaration.
    ///
    /// The given sygusType may not correspond to the actual function type of
    /// func but to a datatype encoding the syntax restrictions for the
    /// allowed solutions. The null type is used when there is no grammar.
    pub fn declareSynthFun(&self, func: &Node, sygusType: &TypeNode, vars: &[Node]) {
        self.beginCall(None);
        self.d_sygusSolver.declareSynthFun(func, sygusType, vars);
    }

    /// Same as above, without a sygus type.
    pub fn declareSynthFun_vars(&self, func: &Node, vars: &[Node]) {
        self.beginCall(None);
        // use a null sygus type
        let sygusType = TypeNode::null();
        self.d_sygusSolver.declareSynthFun(func, &sygusType, vars);
    }

    /// Add a regular sygus constraint or assumption.
    pub fn assertSygusConstraint(&self, n: &Node, isAssume: Option<bool>) {
        self.beginCall(None);
        self.d_sygusSolver
            .assertSygusConstraint(n, isAssume.unwrap_or(false));
    }

    /// @return The list of sygus constraints.
    pub fn getSygusConstraints(&self) -> Vec<Node> {
        self.beginCall(None);
        self.d_sygusSolver.getSygusConstraints()
    }

    /// @return The list of sygus assumptions.
    pub fn getSygusAssumptions(&self) -> Vec<Node> {
        self.beginCall(None);
        self.d_sygusSolver.getSygusAssumptions()
    }

    /// @return The declared sygus variables, including those introduced for
    /// invariant constraints, and the functions to synthesize.
    pub fn getSygusSymbols(&self) -> Vec<Node> {
        self.beginCall(None);
        self.d_sygusSolver.getSygusSymbols()
    }

    /// Add an invariant constraint.
    ///
    /// Invariant constraints are not explicitly declared: they are given in
    /// terms of the invariant-to-synthesize, the pre condition, transition
    /// relation and post condition. The actual constraint is built based on
    /// the inputs of these place holder predicates :
    ///
    /// PRE(x) -> INV(x)
    /// INV() ^ TRANS(x, x') -> INV(x')
    /// INV(x) -> POST(x)
    ///
    /// The regular and primed variables are retrieved from the declaration of
    /// the invariant-to-synthesize.
    pub fn assertSygusInvConstraint(&self, inv: &Node, pre: &Node, trans: &Node, post: &Node) {
        self.beginCall(None);
        self.d_sygusSolver
            .assertSygusInvConstraint(inv, pre, trans, post);
    }

    /// Assert a synthesis conjecture to the current context and call
    /// check().  Returns sat, unsat, or unknown result.
    ///
    /// @param isNext Whether we are asking for the next synthesis solution
    /// (if using incremental).
    pub fn checkSynth(&self, isNext: Option<bool>) -> SynthResult {
        let isNext = isNext.unwrap_or(false);
        let _call = ResourceLimitedCall::new(self);
        if isNext && self.d_state.getMode() != SmtMode::SYNTH {
            throw!(RecoverableModalException::new(
                "Cannot check-synth-next unless immediately preceded by a successful call to \
                 check-synth(-next)."
            ));
        }
        let r = self.d_sygusSolver.checkSynth(isNext);
        self.d_state.notifyCheckSynthResult(&r);
        r
    }

    /// Find synth for the given target and grammar.
    pub fn findSynth(&self, fst: FindSynthTarget, gtn: &TypeNode) -> Node {
        let _call = ResourceLimitedCall::new(self);
        // The grammar(s) we will use. This may be more than one if doing
        // rewrite rule synthesis from input or if no grammar is specified,
        // indicating we wish to use grammars for each function-to-synthesize.
        let mut gtnu: Vec<TypeNode> = Vec::new();
        if !gtn.isNull() {
            // Must generalize the free symbols in the grammar to variables.
            // Otherwise, certain algorithms (e.g. sampling) will fail to treat
            // the free symbols of the grammar as inputs to the term to find.
            let ggtn = dt_sygus_utils::generalizeSygusType(gtn);
            gtnu.push(ggtn);
        }
        // if synthesizing rewrite rules from input, we infer the grammar here
        if fst == FindSynthTarget::REWRITE_INPUT {
            if !gtn.isNull() {
                Warning!(
                    "Ignoring grammar provided to find-synth :rewrite_input",
                    endl
                );
            }
            // eikon: --sygus-rr-synth-input-nvars is expert, so its value
            // is its default.
            let nvars: u64 = 3;
            let asserts = self.getAssertionsInternal();
            gtnu = SynthRewRulesPass::getGrammarsFrom(&self.d_env, &asserts, nvars);
            if gtnu.is_empty() {
                Warning!("Could not find grammar in find-synth :rewrite_input", endl);
                return Node::null();
            }
        }
        if gtnu.is_empty() {
            // if no type provided, and the sygus solver exists,
            let funs = self.d_sygusSolver.getSynthFunctions();
            for f in &funs {
                if !f.1.isNull() {
                    gtnu.push(f.1.clone());
                }
            }
        }
        if gtnu.is_empty() {
            throw!(RecoverableModalException::new(
                "No grammar available in call to find-synth. Either provide one or ensure \
                 synth-fun has been called."
            ));
        }
        // initialize find synthesis solver if not done so already
        let ret = self
            .d_findSynthSolver
            .borrow_mut()
            .get_or_insert_with(|| FindSynthSolver::new(&self.d_env))
            .findSynth(fst, &gtnu);
        self.d_state.notifyFindSynth(!ret.isNull());
        ret
    }

    /// Find synth for the given target and grammar.
    pub fn findSynthNext(&self) -> Node {
        let _call = ResourceLimitedCall::new(self);
        if self.d_state.getMode() != SmtMode::FIND_SYNTH {
            throw!(RecoverableModalException::new(
                "Cannot find-synth-next unless immediately preceded by a successful call to \
                 find-synth(-next)."
            ));
        }
        let ret = self
            .d_findSynthSolver
            .borrow_mut()
            .as_mut()
            .expect("made by findSynth, as the mode is FIND_SYNTH")
            .findSynthNext();
        self.d_state.notifyFindSynth(!ret.isNull());
        ret
    }

    // --------------------------------------------------------------------------
    //  End of Handling SyGuS commands
    // --------------------------------------------------------------------------

    /// Declare pool whose initial value is the terms in initValue. A pool is
    /// a constant of type (Set T) that is used in quantifier annotations and
    /// does not occur in constraints.
    ///
    /// eikon: safe mode refuses pools, so the rest is left out.
    pub fn declarePool(&self, p: &Node, _initValue: &[Node]) {
        Assert!(p.isVar() && p.getType(None).isSet());
        self.beginCall(None);
        throw!(SafeLogicException::new(
            "Pool declarations are only supported in unrestricted mode."
        ));
    }

    /// Set the terminator, which is polled periodically to determine whether
    /// the current call should be terminated.
    pub fn setTerminator(&self, terminator: Option<Terminator>) {
        self.getResourceManager().setTerminator(terminator);
    }

    /// Simplify a formula without doing "much" work.  Does not involve
    /// the SAT Engine in the simplification, but uses the current
    /// definitions, assertions, and the current partial model, if one
    /// has been constructed.  It also involves theory normalization.
    ///
    /// @param t The formula to simplify
    /// @param applySubs Whether to apply substitutions to t. Note this
    /// will process assertions if applySubs is true.
    /// @return the simplified formula
    pub fn simplify(&self, t: &Node, applySubs: bool) -> Node {
        let _call = ResourceLimitedCall::new(self);
        // eikon: check t as assertions are checked, which cvc5 does not
        // (docs/cvc5-changes.md, "`simplify` and `get-value` accept operators
        // safe mode refuses")
        self.d_smtSolver.getIllegalChecker().checkTerm(t);
        let mut tt = t.clone();
        // if we are applying substitutions
        if applySubs {
            // ensure we've processed assertions
            self.smtDriver().refreshAssertions();
            // apply substitutions
            tt = self.d_smtSolver.getPreprocessor().applySubstitutions(&tt);
        }
        // now rewrite
        let mut ret = self.d_env.getRewriter().rewrite(&tt);
        // make so that the returned term does not involve arithmetic subtyping
        let senc = SubtypeElimNodeConverter::new(&self.d_env.getNodeManager());
        ret = senc.convert(&ret, None);
        ret
    }

    /// Get the assigned value of an expr (only if immediately preceded by a
    /// SAT or UNKNOWN query).  Only permitted if the SolverEngine is set to
    /// operate interactively and produce-models is on.
    ///
    /// @param fromUser Whether this call was made by the user, which permits
    /// a check of the value by a subsolver (--check-model-subsolver).
    pub fn getValue(&self, t: &Node, fromUser: Option<bool>) -> Node {
        let fromUser = fromUser.unwrap_or(false);
        if fromUser {
            // eikon: check t as assertions are checked, which cvc5 does not
            // (docs/cvc5-changes.md, "`simplify` and `get-value` accept
            // operators safe mode refuses")
            self.d_smtSolver.getIllegalChecker().checkTerm(t);
        }
        // see if another solver engine was responsible for the last status
        if let Some(ssolver) = self.d_state.getStatusSolver() {
            // eikon: of t with the top-level substitutions of this solver
            // applied, which the status solver does not have; cvc5 asks for
            // the value of t (docs/cvc5-changes.md, "The model after
            // `get-timeout-core` forgets the solved variables")
            let ts = self.d_smtSolver.getPreprocessor().applySubstitutions(t);
            return ssolver.getValue(&ts, Some(fromUser));
        }
        self.ensureWellFormedTerm(t, "get value");
        let expectedType = t.getType(None);

        // We must expand definitions here, which replaces certain subterms of t
        // by the form that is used internally. This is necessary for some corner
        // cases of get-value to be accurate, e.g., when getting the value of
        // a division-by-zero term, we require getting the appropriate skolem
        // function corresponding to division-by-zero which may have been used during
        // the previous satisfiability check.
        //
        // Note that each of the three steps below (substitution, expand definitions,
        // rewriting) is cached by the utility that implements it, where each such
        // cache is invalidated when the state it depends on changes. In particular,
        // d_expDef maintains its cache for the lifetime of this solver engine, since
        // expanded forms do not depend on the current assertions. This makes
        // repeated calls to get-value on the same term (e.g. when enumerating
        // models) constant time in the size of that term.
        //
        // Must apply substitutions first to ensure we expand definitions in the
        // solved form of t as well.
        let mut n = self.d_smtSolver.getPreprocessor().applySubstitutions(t);
        n = self.d_expDef.expandDefinitions(&n);

        // There are two ways model values for terms are computed (for historical
        // reasons).  One way is that used in check-model; the other is that
        // used by the Model classes.  It's not clear to me exactly how these
        // two are different, but they need to be unified.  This ugly hack here
        // is to fix bug 554 until we can revamp boolean-terms and models [MGD]

        // AJR : necessary?
        if !n.getType(None).isFunction() {
            n = self.d_env.getRewriter().rewrite(&n);
        }

        // Fast path: if n is a Boolean term that the prop engine already has a SAT
        // literal for, and that literal has a value on the current SAT trail, then
        // that value is its value in the model. This is since the model is
        // constructed to satisfy the literals that were asserted to the theories,
        // which are those of the trail, and since the values of Boolean variables in
        // the model are read directly from the SAT solver, see
        // ModelManager::collectModelBooleanVariables.
        //
        // Taking this path means we do not build the theory model at all, which is
        // the main motivation for it: a caller that repeatedly checks satisfiability
        // and reads the values of literals of the input (e.g. to compute an
        // implicant or to add a blocking clause) never pays for model construction.
        //
        // We are conservative in the conditions under which we do this:
        // (1) We require SAT mode. In SAT_UNKNOWN mode the available model may have
        // been generated for a last call check, after which the SAT solver may have
        // backtracked, in which case the trail does not correspond to the model.
        // (2) We require that model cores are not being computed, since these are
        // computed as a side effect of getting the model in getAvailableModel.
        // (3) We do not call PropEngine::ensureLiteral, that is, we only take this
        // path for terms that already have a SAT literal. Getting a value should not
        // add literals or clauses to the SAT solver.
        // Note that we still check that a model is available, so that the exceptions
        // thrown by this method do not depend on which path is taken.
        let mut bvalue = false;
        let pe = self.d_smtSolver.getPropEngine();
        let modelCoresMode = self.d_env.getOptions().borrow().smt().modelCoresMode;
        if expectedType.isBoolean()
            && self.d_state.getMode() == SmtMode::SAT
            && modelCoresMode == ModelCoresMode::NONE
            && pe.isSatLiteral(&n)
            && pe.hasValue(&n, &mut bvalue)
        {
            self.checkModelAvailable("get-value");
            let bret = self.d_env.getNodeManager().mkConst(&bvalue);
            // Check that this agrees with the value the model would give. Note this
            // builds the model, hence we only do this when assertions are enabled.
            Assert!(
                bret == self.getAvailableModel("get-value").getValue(&n),
                "Value of {} on the SAT trail is {}, but its value in the model is {}",
                n.toString(),
                bret.toString(),
                self.getAvailableModel("get-value").getValue(&n).toString()
            );
            return bret;
        }

        let m = self.getAvailableModel("get-value");
        let mut resultNode = m.getValue(&n);

        // type-check the result we got
        Assert!(
            resultNode.isNull() || resultNode.getType(None) == expectedType,
            "Run with -t smt for details."
        );

        // Ensure it's a value (constant or const-ish like real algebraic
        // numbers), or a lambda (for uninterpreted functions). This assertion only
        // holds for models that do not have approximate values.
        if !m.isValue(&resultNode) {
            let mut subSuccess = false;
            if fromUser && self.d_env.getOptions().borrow().smt().checkModelSubsolver {
                // invoke satisfiability check
                // ensure symbols have been substituted
                resultNode = m.simplify(&resultNode);
                // Note that we must be a "closed" term, i.e. one that can be
                // given in an assertion.
                if NonClosedNodeConverter::isClosed(&self.d_env, &resultNode) {
                    // set up a resource limit
                    let rm = self.getResourceManager();
                    rm.beginCall();
                    let rtn = resultNode.getType(None);
                    let nm = self.d_env.getNodeManager();
                    let skm = nm.getSkolemManager();
                    let k = skm.mkInternalSkolemFunction(
                        InternalSkolemId::GET_VALUE_PURIFY,
                        &rtn,
                        Some(&[resultNode.clone()]),
                    );
                    // the query is (k = resultNode)
                    let checkQuery = resultNode.eqNode(&k);
                    let mut subOptions = Options::default();
                    subOptions.copyValues(&self.d_env.getOptions().borrow());
                    SetDefaults::disableChecking(&mut subOptions);
                    // ensure no infinite loop
                    subOptions.write_smt().checkModelSubsolver = false;
                    subOptions.write_smt().modelVarElimUneval = false;
                    subOptions.write_smt().simplificationMode = SimplificationMode::NONE;
                    // initialize the subsolver
                    let ssi = SubsolverSetupInfo::new_env_opts(&self.d_env, &subOptions);
                    let mut getValueChecker = None;
                    initializeSubsolver(&nm, &mut getValueChecker, &ssi, None, None);
                    let getValueChecker = getValueChecker.expect("made by initializeSubsolver");
                    // disable all checking options
                    SetDefaults::disableChecking(&mut getValueChecker.getOptions().borrow_mut());
                    getValueChecker.assertFormula(&checkQuery);
                    let r = getValueChecker.checkSat();
                    if r == Result::new(Status::SAT, None) {
                        // value is the result of getting the value of k
                        resultNode = getValueChecker.getValue(&k, None);
                        subSuccess = m.isValue(&resultNode);
                    }
                    // end resource limit
                    rm.refresh();
                }
            }
            if !subSuccess {
                let warning = self.d_env.warning();
                stream!(
                    &mut *warning.borrow_mut(),
                    "Could not evaluate ",
                    &resultNode,
                    " in getValue.",
                    endl
                );
            }
        }

        resultNode
    }

    /// @return the domain elements for uninterpreted sort tn.
    pub fn getModelDomainElements(&self, tn: &TypeNode) -> Vec<Node> {
        Assert!(tn.isUninterpretedSort());
        let m = self.getAvailableModel("getModelDomainElements");
        m.getDomainElements(tn)
    }

    /// @return true if v is a model core symbol
    pub fn isModelCoreSymbol(&self, n: &Node) -> bool {
        Assert!(n.isVar());
        if self.d_env.getOptions().borrow().smt().modelCoresMode == ModelCoresMode::NONE {
            // if the model core mode is none, we are always a model core symbol
            return true;
        }
        let tm = self.getAvailableModel("isModelCoreSymbol");
        tm.isModelCoreSymbol(n)
    }

    /// Get a model (only if immediately preceded by an SAT or unknown query).
    /// Only permitted if the model option is on.
    ///
    /// @param declaredSorts The sorts to print in the model
    /// @param declaredFuns The free constants to print in the model. A subset
    /// of these may be printed based on isModelCoreSymbol.
    /// @return the string corresponding to the model. If the output language is
    /// smt2, then this corresponds to a response to the get-model command.
    pub fn getModel(&self, declaredSorts: &[TypeNode], declaredFuns: &[Node]) -> String {
        // see if another solver engine was responsible for the last status
        if let Some(ssolver) = self.d_state.getStatusSolver() {
            // eikon: with the values of the declared symbols under the
            // top-level substitutions of this solver, which the status solver
            // does not have; cvc5 asks for its model of the symbols
            // (docs/cvc5-changes.md, "The model after `get-timeout-core`
            // forgets the solved variables")
            let pp = self.d_smtSolver.getPreprocessor();
            let solved: Vec<Node> = declaredFuns
                .iter()
                .map(|n| pp.applySubstitutions(n))
                .collect();
            return ssolver.getModelInternal(declaredSorts, declaredFuns, Some(&solved));
        }
        self.getModelInternal(declaredSorts, declaredFuns, None)
    }

    /// eikon: getModel, after its forwarding to the status solver, where
    /// `solved`, if given, has the solved form of each declared symbol in the
    /// solver that forwarded, whose value is then the symbol's.
    fn getModelInternal(
        &self,
        declaredSorts: &[TypeNode],
        declaredFuns: &[Node],
        solved: Option<&[Node]>,
    ) -> String {
        // !!! Note that all methods called here should have a version at the API
        // level. This is to ensure that the information associated with a model is
        // completely accessible by the user. This is currently not rigorously
        // enforced. An alternative design would be to have this method implemented
        // at the API level, but this makes exceptions in the text interface less
        // intuitive.
        let tm = self.getAvailableModel("get model");
        // use the smt::Model model utility for printing
        let (filename, usingModelCores) = {
            let opts = self.d_env.getOptions();
            let opts = opts.borrow();
            (
                opts.driver().filename.clone(),
                opts.smt().modelCoresMode != ModelCoresMode::NONE,
            )
        };
        let isKnownSat = self.d_state.getMode() == SmtMode::SAT;
        let mut m = Model::new(isKnownSat, &filename);
        // set the model declarations, which determines what is printed in the model
        for tn in declaredSorts {
            m.addDeclarationSort(tn.clone(), &self.getModelDomainElements(tn));
        }
        for (i, n) in declaredFuns.iter().enumerate() {
            if usingModelCores && !tm.isModelCoreSymbol(n) {
                // skip if not in model core
                continue;
            }
            let value = match solved {
                Some(s) if s[i] != *n => self.getValue(&s[i], Some(false)),
                _ => tm.getValue(n),
            };
            m.addDeclarationTerm(n.clone(), value);
        }
        // print the model
        let mut ssm = stringstream::new();
        stream!(&mut ssm, &m);
        ssm.str()
    }

    /// Block the current model. Can be called only if immediately preceded by
    /// a SAT or INVALID query. Only permitted if produce-models is on, and the
    /// block-models option is set to a mode other than "none".
    ///
    /// This adds an assertion to the assertion stack that blocks the current
    /// model based on the current options configured by cvc5.
    pub fn blockModel(&self, mode: BlockModelsMode) {
        let m = self.getAvailableModel("block model");

        // get expanded assertions
        let eassertsProc = self.getSubstitutedAssertions();
        let mb = ModelBlocker::new(&self.d_env);
        let eblocker = mb.getModelBlocker(&eassertsProc, &m, mode, &[]);

        // Must begin call now to ensure pops are processed. We cannot call this
        // above since we are accessing the model.
        self.beginCall(None);
        self.assertFormulaInternal(&eblocker);
        // the blocking formula invalidates the current model
        self.d_state.notifyAssertion();
    }

    /// Block the current model values of (at least) the values in exprs.
    /// Can be called only if immediately preceded by a SAT query. Only
    /// permitted if produce-models is on, and the block-models option is set
    /// to a mode other than "none".
    ///
    /// This adds an assertion to the assertion stack of the form:
    ///  (or (not (= exp1 M(exp1))) ... (not (= expn M(expn))))
    /// where M is the current model.
    pub fn blockModelValues(&self, exprs: &[Node]) {
        self.ensureWellFormedTerms(exprs, "block model values");

        let m = self.getAvailableModel("block model values");

        // get expanded assertions
        let eassertsProc = self.getSubstitutedAssertions();
        // we always do block model values mode here
        let mb = ModelBlocker::new(&self.d_env);
        let eblocker = mb.getModelBlocker(&eassertsProc, &m, BlockModelsMode::VALUES, exprs);

        // Call begin call here, for same reasons as above.
        self.beginCall(None);
        self.assertFormulaInternal(&eblocker);
        // the blocking formula invalidates the current model
        self.d_state.notifyAssertion();
    }

    /// Get assertions internal, which is only called after initialization. This
    /// should be used internally to get the assertions instead of getAssertions
    /// or getExpandedAssertions, which may trigger initialization and SMT state
    /// changes.
    fn getAssertionsInternal(&self) -> Vec<Node> {
        Assert!(self.d_state.isFullyInited());
        // ensure that global declarations are processed
        let mut asserts = self.d_smtSolver.getAssertions();
        asserts.refresh();
        let al = asserts.getAssertionList();
        al.into_iter().map(|n| n.clone()).collect()
    }

    /// Get the current options of this engine.
    fn options(&self) -> Rc<RefCell<Options>> {
        self.d_env.getOptions()
    }

    /// Return true if the given term is a valid closed term, which can be
    /// used as an argument to, e.g., assert, get-value, block-model-values,
    /// etc.
    ///
    /// @param n The node to check
    /// @return true if n is a well formed term.
    pub(crate) fn isWellFormedTerm(&self, n: &Node) -> bool {
        // Well formed if it does not have free variables. Note that n may have
        // variable shadowing.
        !hasFreeVar(n)
    }

    /// Check that the given term is a valid closed term, which can be used
    /// as an argument to, e.g., assert, get-value, block-model-values, etc.
    ///
    /// @param n The node to check
    /// @param src The source of the check, which is printed in the exception
    /// if this check fails.
    fn ensureWellFormedTerm(&self, n: &Node, src: &str) {
        if Configuration::isAssertionBuild() {
            // Don't check for shadowing here, since shadowing may occur from API
            // users, including the smt2 parser. We don't need to rewrite since
            // getFreeVariables is robust to variable shadowing.
            let mut fvs: HashSet<Node> = HashSet::default();
            getFreeVariables(n, &mut fvs);
            if !fvs.is_empty() {
                let mut se = stringstream::new();
                stream!(&mut se, "Cannot process term ", n, " with ");
                stream!(&mut se, "free variables: ");
                container_to_stream(&mut se, &fvs, None, None, None);
                stream!(&mut se, " in context ", src, endl);
                throw!(ModalException::new(se.str()));
            }
        }
    }

    /// Check that the given terms are well formed (above).
    fn ensureWellFormedTerms(&self, ns: &[Node], src: &str) {
        if Configuration::isAssertionBuild() {
            for n in ns {
                self.ensureWellFormedTerm(n, src);
            }
        }
    }

    /// Print a proof in the given format, with the given names of the
    /// assertions.
    ///
    /// eikon: `assertionNames` is only passed on: of the printers, only the
    /// Alethe printer reads it, and eikon leaves it out (docs/cvc5-changes.md,
    /// "The API prints proofs in the formats that safe mode refuses").
    #[allow(clippy::only_used_in_recursion)]
    pub(crate) fn printProof(
        &self,
        out: &mut dyn ostream,
        fp: &Pf,
        proofFormat: ProofFormat,
        assertionNames: &BTreeMap<Node, String>,
    ) {
        // see if another solver engine was responsible for the last status
        if let Some(ssolver) = self.d_state.getStatusSolver() {
            return ssolver.printProof(out, fp, proofFormat, assertionNames);
        }
        stream!(out, "(", endl);
        // we print in the format based on the proof mode
        let mode = match proofFormat {
            // eikon: --proof-format-mode is expert, so the default is cpc.
            ProofFormat::DEFAULT => ProofFormatMode::CPC,
            ProofFormat::NONE => ProofFormatMode::NONE,
            ProofFormat::CPC => ProofFormatMode::CPC,
        };

        self.pfManager().printProof(
            out,
            fp,
            mode,
            ProofScopeMode::DEFINITIONS_AND_ASSERTIONS,
            assertionNames,
        );
        stream!(out, ")", endl);
    }

    /// Get substituted assertions.
    ///
    /// Return the set of assertions, after applying top-level substitutions.
    pub fn getSubstitutedAssertions(&self) -> Vec<Node> {
        let mut easserts = self.getAssertions();
        // must expand definitions
        self.d_smtSolver
            .getPreprocessor()
            .applySubstitutions_vec(&mut easserts);
        easserts
    }

    /// Get the environment from this solver engine.
    pub fn getEnv(&self) -> Rc<Env> {
        Rc::clone(&self.d_env)
    }

    /// eikon: the proof manager, which finishInit makes when proofs are
    /// produced (cvc5 dereferences `d_pfManager`).
    fn pfManager(&self) -> Rc<PfManager> {
        self.d_pfManager
            .borrow()
            .clone()
            .expect("the proof manager, made when proofs are produced")
    }

    /// eikon: the unsat core manager, which finishInit makes with the proof
    /// manager (cvc5 dereferences `d_ucManager`).
    fn ucManager(&self) -> Rc<UnsatCoreManager> {
        self.d_ucManager
            .borrow()
            .clone()
            .expect("the unsat core manager, made when proofs are produced")
    }

    /// Get the learned literals of the given type.
    pub fn getLearnedLiterals(&self, t: LearnedLitType) -> Vec<Node> {
        // note that the default mode for learned literals is via the prop engine,
        // although other modes could use the preprocessor
        let pe = self.d_smtSolver.getPropEngine();
        pe.getLearnedZeroLevelLiterals(t)
    }

    /// Check that a generated proof checks. This method is the same as
    /// getProof, but does not return the proof. Like that method, it should
    /// only be called after an UNSAT response.
    ///
    /// eikon: the final check of the proof is pathos's (docs/porting.md, "The
    /// rule for `unsat`"), not the proof manager's.
    fn checkProof(&self) {
        // see if another solver engine was responsible for the last status
        if let Some(ssolver) = self.d_state.getStatusSolver() {
            return ssolver.checkProof();
        }
        Assert!(self.d_env.getOptions().borrow().smt().produceProofs);
        if self.d_env.isSatProofProducing() {
            // internal check the proof
            let pe = self.d_smtSolver.getPropEngine();
            if self.d_env.getOptions().borrow().proof().proofCheck == ProofCheckMode::EAGER {
                // Function definitions may be justified in proofs by their quantified
                // formula, which we use in place of the definition if applicable.
                let assertions: Vec<Node> = {
                    let asserts = self.d_smtSolver.getAssertions();
                    asserts
                        .getAssertionList()
                        .into_iter()
                        .map(|a| {
                            let q = asserts.getDefinitionQuant(&a);
                            if q.isNull() { a.clone() } else { q }
                        })
                        .collect()
                };
                pe.checkProof(&assertions);
            }
        }
        let pePfn = self
            .getAvailableSatProof()
            .expect("a proof of the last unsat response");
        if self.d_env.getOptions().borrow().smt().checkProofs {
            let pfm = self.pfManager();
            // connect proof to assertions, which will fail if the proof is malformed
            let pfn = pfm.connectProofToAssertions(
                &pePfn,
                &self.d_smtSolver.getAssertions(),
                Some(ProofScopeMode::UNIFIED),
            );
            // now check the proof
            pfm.checkFinalProof(&pePfn);
            // eikon: then pathos's checker checks the proof closed by the
            // scope over the input, and only its `correct` lets the answer
            // `unsat` stand; anything else is an error (docs/porting.md, "The
            // rule for `unsat`"). cvc5 keeps only its own check.
            if let Err(e) = pfm.checkWithPathos(&pfn, &self.d_smtSolver.getAssertions()) {
                InternalError!("the proof of unsat was not accepted: {}", e);
            }
        }
    }

    /// Begin a call: initialize this engine if it is not yet, and process
    /// the pending pops.
    ///
    /// @param needsRLlimit If true, then beginCall() of the resource manager
    /// maintained by this SolverEngine is also called.
    pub(crate) fn beginCall(&self, needsRLlimit: Option<bool>) {
        let needsRLlimit = needsRLlimit.unwrap_or(false);
        // ensure this solver engine has been initialized
        self.finishInit();
        // ensure the context is current
        self.d_ctxManager.doPendingPops();
        // optionally, ensure the resource manager's state is current
        if needsRLlimit {
            let rm = self.getResourceManager();
            rm.beginCall();
        }
    }

    /// End a call: refresh the resource manager.
    pub(crate) fn endCall(&self) {
        // refresh the resource manager (for stats)
        let rm = self.getResourceManager();
        rm.refresh();
    }

    /// Get a pointer to the StatisticsRegistry owned by this SolverEngine.
    pub fn getStatisticsRegistry(&self) -> Rc<StatisticsRegistry> {
        self.d_env.getStatisticsRegistry()
    }

    /// Internal method to get an unsatisfiable core (only if immediately preceded
    /// by an UNSAT query). Only permitted if cvc5 was built with unsat-core
    /// support and produce-unsat-cores is on. Does not dump the command.
    ///
    /// @param isInternal Whether this call was made internally (not by the user).
    /// This impacts whether the unsat core is post-processed.
    pub(crate) fn getUnsatCoreInternal(&self, isInternal: Option<bool>) -> UnsatCore {
        let isInternal = isInternal.unwrap_or(true);
        // note that unsat cores may be computed internally for unsat assumptions
        // even if produce-unsat-cores is off
        if self.d_env.getOptions().borrow().smt().unsatCoresMode == UnsatCoresMode::OFF {
            throw!(ModalException::new(
                "Cannot get an unsat core when produce-unsat-cores or produce-proofs option is off."
            ));
        }
        if self.d_state.getMode() != SmtMode::UNSAT {
            throw!(RecoverableModalException::new(
                "Cannot get an unsat core unless immediately preceded by UNSAT response."
            ));
        }
        let core = self.ucManager().getUnsatCore(isInternal);
        UnsatCore::new(&core)
    }

    /// Check that an unsatisfiable core is indeed unsatisfiable.
    fn checkUnsatCore(&self) {
        // see if another solver engine was responsible for the last status
        if let Some(ssolver) = self.d_state.getStatusSolver() {
            return ssolver.checkUnsatCore();
        }
        Assert!(
            self.d_env.getOptions().borrow().smt().produceUnsatCores,
            "cannot check unsat core if unsat cores are turned off"
        );

        {
            let verbose = self.d_env.verbose(1);
            stream!(
                &mut *verbose.borrow_mut(),
                "SolverEngine::checkUnsatCore(): generating unsat core",
                endl
            );
        }
        let core = self.getUnsatCoreInternal(None);

        // initialize the core checker
        let mut coreChecker = None;
        initializeSubsolver_env(&mut coreChecker, &self.d_env, None, None);
        let coreChecker = coreChecker.expect("made by initializeSubsolver");
        // disable all proof options
        SetDefaults::disableChecking(&mut coreChecker.getOptions().borrow_mut());

        {
            let verbose = self.d_env.verbose(1);
            stream!(
                &mut *verbose.borrow_mut(),
                "SolverEngine::checkUnsatCore(): pushing core assertions",
                endl
            );
        }
        // set up the subsolver
        let adefs = self
            .d_smtSolver
            .getAssertions()
            .getCurrentAssertionListDefitions();
        let removed: HashSet<Node> = HashSet::default();
        assertToSubsolver(&coreChecker, core.getCore(), &adefs, &removed);
        let r = coreChecker.checkSat();
        {
            let verbose = self.d_env.verbose(1);
            stream!(
                &mut *verbose.borrow_mut(),
                "SolverEngine::checkUnsatCore(): result is ",
                &r,
                endl
            );
        }
        if r.isUnknown() {
            let warning = self.d_env.warning();
            stream!(
                &mut *warning.borrow_mut(),
                "SolverEngine::checkUnsatCore(): could not check core result unknown.",
                endl
            );
        } else if r.getStatus() == Status::SAT {
            InternalError!("SolverEngine::checkUnsatCore(): produced core was satisfiable.");
        }
    }

    /// Check that a generated Model (via getModel()) actually satisfies all
    /// user assertions.
    ///
    /// @param hardFailure True have model check failures be hard failures
    /// rather than just warnings.
    fn checkModel(&self, hardFailure: Option<bool>) {
        let hardFailure = hardFailure.unwrap_or(true);
        // see if another solver engine was responsible for the last status
        if let Some(ssolver) = self.d_state.getStatusSolver() {
            return ssolver.checkModel(Some(hardFailure));
        }
        // we always enable the assertion list, so it is able to be checked

        let _checkModelTimer = CodeTimer::new(&self.d_stats.d_checkModelTime, None);

        {
            let verbose = self.d_env.verbose(1);
            stream!(
                &mut *verbose.borrow_mut(),
                "SolverEngine::checkModel(): generating model",
                endl
            );
        }
        let m = self.getAvailableModel("check model");

        // check the model with the theory engine for debugging
        if self.options().borrow().smt().debugCheckModels {
            self.smtDriver().debugCheckModels(hardFailure);
        }

        // check the model with the check models utility
        let checkModels = self.d_checkModels.borrow();
        let checkModels = checkModels.as_ref();
        Assert!(checkModels.is_some());
        let asserts = self.d_smtSolver.getAssertions();
        let al = asserts.getAssertionList();
        checkModels
            .expect("made by finishInit under --check-models")
            .checkModel(&*m, al, hardFailure);
    }

    /// Get an unsatisfiable core (only if immediately preceded by an UNSAT
    /// query). Only permitted if produce-unsat-cores is on.
    pub fn getUnsatCore(&self) -> UnsatCore {
        // see if another solver engine was responsible for the last status
        if let Some(ssolver) = self.d_state.getStatusSolver() {
            return ssolver.getUnsatCore();
        }
        if !self.d_env.getOptions().borrow().smt().produceUnsatCores {
            throw!(ModalException::new(
                "Cannot get an unsat core when produce-unsat-cores or produce-proofs option is off."
            ));
        }
        self.getUnsatCoreInternal(Some(false))
    }

    /// Get the lemmas used to derive unsat. Only permitted if
    /// produce-unsat-cores is on.
    pub fn getUnsatCoreLemmas(&self) -> Vec<Node> {
        // see if another solver engine was responsible for the last status
        if let Some(ssolver) = self.d_state.getStatusSolver() {
            return ssolver.getUnsatCoreLemmas();
        }
        self.finishInit();
        if !self.d_env.getOptions().borrow().smt().produceUnsatCores {
            throw!(ModalException::new(
                "Cannot get lemmas used to derive unsat when produce-unsat-cores is off."
            ));
        }
        if self.d_state.getMode() != SmtMode::UNSAT {
            throw!(RecoverableModalException::new(
                "Cannot get lemmas used to derive unsat unless immediately preceded by UNSAT \
                 response."
            ));
        }
        self.ucManager().getUnsatCoreLemmas(false)
    }

    /// Get the instantiations and skolemizations that the refutation of the
    /// last query used, from its proof. Only permitted immediately after an
    /// UNSAT response, with theory proofs.
    fn getRelevantQuantTermVectors(
        &self,
        insts: &mut BTreeMap<Node, InstantiationList>,
        sks: &mut BTreeMap<Node, Vec<Node>>,
    ) {
        // see if another solver engine was responsible for the last status
        if let Some(ssolver) = self.d_state.getStatusSolver() {
            return ssolver.getRelevantQuantTermVectors(insts, sks);
        }
        Assert!(self.d_state.getMode() == SmtMode::UNSAT);
        Assert!(self.d_env.isTheoryProofProducing());
        // note that we don't have to connect the SAT proof to the input
        // assertions, and preprocessing proofs don't impact what
        // instantiations are used
        self.ucManager().getRelevantQuantTermVectors(insts, sks);
    }

    /// Get a refutation proof (only if immediately preceded by an UNSAT
    /// query). Only permitted if cvc5 was built with proof support and the
    /// proof option is on.
    pub fn getProof(&self, c: ProofComponent) -> Vec<Pf> {
        // see if another solver engine was responsible for the last status
        if let Some(ssolver) = self.d_state.getStatusSolver() {
            return ssolver.getProof(c);
        }
        if !self.d_env.getOptions().borrow().smt().produceProofs {
            throw!(ModalException::new(
                "Cannot get a proof when proof option is off."
            ));
        }
        if (c == ProofComponent::SAT
            || c == ProofComponent::THEORY_LEMMAS
            || c == ProofComponent::PREPROCESS)
            && !self.d_env.isSatProofProducing()
        {
            throw!(ModalException::new(
                "Cannot get a proof for this component when SAT solver is not proof producing."
            ));
        }
        // The component modes::ProofComponent::PREPROCESS returns
        // the proof of all preprocessed assertions. It does not require being in an
        // unsat state.
        if c != ProofComponent::RAW_PREPROCESS && self.d_state.getMode() != SmtMode::UNSAT {
            throw!(RecoverableModalException::new(
                "Cannot get a proof unless immediately preceded by UNSAT response."
            ));
        }
        // determine if we should get the full proof from the SAT solver
        let pe = self.d_smtSolver.getPropEngine();
        let mut ps: Vec<Pf> = Vec::new();
        let mut connectToPreprocess = false;
        let mut connectMkOuterScope = false;
        let pfm = self.pfManager();
        if c == ProofComponent::RAW_PREPROCESS {
            // use all preprocessed assertions
            let assertions = self.d_smtSolver.getPreprocessedAssertions();
            connectToPreprocess = true;
            // We start with (ASSUME a) for each preprocessed assertion a. This
            // proof will be connected to the proof of preprocessing for a.
            let pnm = pfm.getProofNodeManager();
            for a in assertions {
                ps.push(pnm.mkAssume(&a));
            }
        } else if c == ProofComponent::SAT {
            ps.push(pe.getProof(Some(false)).expect("the SAT proof"));
        } else if c == ProofComponent::THEORY_LEMMAS || c == ProofComponent::PREPROCESS {
            ps = pe.getProofLeaves(c);
            // connect to preprocess proofs for preprocess mode
            connectToPreprocess = c == ProofComponent::PREPROCESS;
        } else if c == ProofComponent::FULL {
            ps.push(
                self.getAvailableSatProof()
                    .expect("a proof of the last unsat response"),
            );
            connectToPreprocess = true;
            connectMkOuterScope = true;
        } else {
            let mut ss = stringstream::new();
            stream!(&mut ss, "Unknown proof component ", c, endl);
            throw!(RecoverableModalException::new(ss.str()));
        }

        // connect proofs to preprocessing, if specified
        if connectToPreprocess {
            let scopeMode = if connectMkOuterScope {
                ProofScopeMode::DEFINITIONS_AND_ASSERTIONS
            } else {
                ProofScopeMode::NONE
            };
            for p in ps.iter_mut() {
                *p = pfm.connectProofToAssertions(
                    p,
                    &self.d_smtSolver.getAssertions(),
                    Some(scopeMode),
                );
            }
        }
        ps
    }

    /// Print the proof fp to the output stream, in the format of the options.
    pub fn proofToString(&self, out: &mut dyn ostream, fp: &Pf) {
        // eikon: --proof-format-mode is expert, and cpc.
        self.pfManager().printProof(
            out,
            fp,
            ProofFormatMode::CPC,
            ProofScopeMode::DEFINITIONS_AND_ASSERTIONS,
            &BTreeMap::new(),
        );
    }

    /// Print all instantiations made by the quantifiers module.
    pub fn printInstantiations(&self, out: &mut dyn ostream) {
        // see if another solver engine was responsible for the last status
        if let Some(ssolver) = self.d_state.getStatusSolver() {
            return ssolver.printInstantiations(out);
        }
        let qe = self.getAvailableQuantifiersEngine("printInstantiations");

        // First, extract and print the skolemizations
        let mut printed = false;
        let (reqNames, printInstMode) = {
            let opts = self.d_env.getOptions();
            let opts = opts.borrow();
            (
                !opts.quantifiers().printInstFull,
                opts.quantifiers().printInstMode,
            )
        };

        // Extract the skolemizations and instantiations
        let mut sks: BTreeMap<Node, Vec<Node>> = BTreeMap::new();
        let mut rinsts: BTreeMap<Node, InstantiationList> = BTreeMap::new();
        if (self.d_env.getOptions().borrow().smt().produceProofs
            && self.d_env.isTheoryProofProducing())
            && self.getSmtMode() == SmtMode::UNSAT
        {
            // minimize skolemizations and instantiations based on proof
            // manager
            self.getRelevantQuantTermVectors(&mut rinsts, &mut sks);
        } else {
            // get all skolem term vectors
            qe.getSkolemTermVectors(&mut sks);
            // get all instantiations
            let mut insts: BTreeMap<Node, Vec<Vec<Node>>> = BTreeMap::new();
            qe.getInstantiationTermVectors_all(&mut insts);
            for (q, ivs) in &insts {
                // convert to instantiation list
                let ilq = rinsts.entry(q.clone()).or_default();
                ilq.initialize(q);
                for ii in ivs {
                    ilq.d_inst.push(InstantiationVec::new(ii));
                }
            }
        }
        // only print when in list mode
        if printInstMode == options::PrintInstMode::LIST {
            for (q, sk) in &sks {
                let mut name = Node::null();
                if !qe.getNameForQuant_out(q, &mut name, Some(reqNames)) {
                    // did not have a name and we are only printing formulas
                    // with names
                    continue;
                }
                let slist = SkolemList::new(&name, sk);
                stream!(out, &slist);
                printed = true;
            }
        }
        for (q, il) in rinsts.iter_mut() {
            if il.d_inst.is_empty() {
                // no instantiations, skip
                continue;
            }
            let mut name = Node::null();
            if !qe.getNameForQuant_out(q, &mut name, Some(reqNames)) {
                // did not have a name and we are only printing formulas with
                // names
                continue;
            }
            // must have a name
            if printInstMode == options::PrintInstMode::NUM {
                stream!(
                    out,
                    "(num-instantiations ",
                    &name,
                    " ",
                    il.d_inst.len(),
                    ")",
                    endl
                );
            } else {
                // take the name
                il.d_quant = name;
                Assert!(printInstMode == options::PrintInstMode::LIST);
                stream!(out, &*il);
            }
            printed = true;
        }
        // if we did not print anything, we indicate this
        if !printed {
            stream!(out, "none", endl);
        }
    }

    /// Get instantiation term vectors for each quantified formula, made by
    /// the quantifiers module.
    pub fn getInstantiationTermVectors_all(&self, insts: &mut BTreeMap<Node, Vec<Vec<Node>>>) {
        // see if another solver engine was responsible for the last status
        if let Some(ssolver) = self.d_state.getStatusSolver() {
            return ssolver.getInstantiationTermVectors_all(insts);
        }
        let qe = self.getAvailableQuantifiersEngine("getInstantiationTermVectors");
        // get the list of all instantiations
        qe.getInstantiationTermVectors_all(insts);
    }

    /// Get synth solution.
    ///
    /// This method returns true if we are in a state immediately preceded by
    /// a successful call to checkSynth.
    pub fn getSynthSolutions(&self, solMap: &mut BTreeMap<Node, Node>) -> bool {
        Assert!(self.d_state.getStatusSolver().is_none());
        // eikon: the SyGuS solver is always made, so cvc5's check that it
        // exists is left out.
        let ret = self.d_sygusSolver.getSynthSolutions(solMap);
        // we return false if solMap is empty, that is, when we ask for a solution
        // when none is available.
        ret && !solMap.is_empty()
    }

    /// Same as above, but used for getting synthesis solutions from a
    /// "subsolver" that has been initialized to assert the synthesis
    /// conjecture as a normal assertion.
    pub fn getSubsolverSynthSolutions(&self, solMap: &mut BTreeMap<Node, Node>) -> bool {
        Assert!(self.d_state.getStatusSolver().is_none());
        let ret = self.d_sygusSolver.getSubsolverSynthSolutions(solMap);
        // we return false if solMap is empty, that is, when we ask for a solution
        // when none is available.
        ret && !solMap.is_empty()
    }

    /// Do quantifier elimination.
    pub fn getQuantifierElimination(&self, q: &Node, doFull: bool) -> Node {
        Assert!(self.d_state.getStatusSolver().is_none());
        let _call = ResourceLimitedCall::new(self);
        let ret = self.d_quantElimSolver.getQuantifierElimination(
            q,
            doFull,
            self.d_isInternalSubsolver.get(),
        );
        // eikon: cvc5 does not count this query, whose negated formula stays
        // asserted unless solving is incremental (docs/cvc5-changes.md, "A
        // get-qe query stays asserted without `--incremental`").
        self.d_state.notifyQuantElim();
        ret
    }

    /// This method asks this SMT engine to find an interpolant with respect to
    /// the current assertion stack (call it A) and the conjecture (call it B).
    /// If this method returns true, then interpolant is set to a formula I such
    /// that A ^ ~I and I ^ ~B are both unsatisfiable.
    pub fn getInterpolant(&self, conj: &Node, grammarType: &TypeNode) -> Node {
        Assert!(self.d_state.getStatusSolver().is_none());
        let _call = ResourceLimitedCall::new(self);
        // Analogous to getAbduct, ensure that assertions are current.
        self.smtDriver().refreshAssertions();
        let axioms = self.getAssertions();
        let mut interpol = Node::null();
        let success =
            self.interpolSolver()
                .getInterpolant(&axioms, conj, grammarType, &mut interpol);
        // notify the state of whether the get-interpolant call was successfuly, which
        // impacts the SMT mode.
        self.d_state.notifyGetInterpol(success);
        Assert!(success == !interpol.isNull());
        interpol
    }

    /// Get next interpolant. This can only be called immediately after a
    /// successful call to getInterpolant or getInterpolantNext.
    pub fn getInterpolantNext(&self) -> Node {
        Assert!(self.d_state.getStatusSolver().is_none());
        let _call = ResourceLimitedCall::new(self);
        if self.d_state.getMode() != SmtMode::INTERPOL {
            throw!(RecoverableModalException::new(
                "Cannot get-interpolant-next unless immediately preceded by a successful call to \
                 get-interpolant(-next)."
            ));
        }
        let mut interpol = Node::null();
        let success = self.interpolSolver().getInterpolantNext(&mut interpol);
        // notify the state of whether the get-interpolantant-next call was successful
        self.d_state.notifyGetInterpol(success);
        Assert!(success == !interpol.isNull());
        interpol
    }

    /// This method asks this SMT engine to find an abduct with respect to the
    /// current assertion stack (call it A) and the conjecture (call it B).
    /// If this method returns true, then abd is set to a formula C such that
    /// A ^ C is satisfiable, and A ^ ~B ^ C is unsatisfiable.
    pub fn getAbduct(&self, conj: &Node, grammarType: &TypeNode) -> Node {
        Assert!(self.d_state.getStatusSolver().is_none());
        let _call = ResourceLimitedCall::new(self);
        // ensure that assertions are current
        self.smtDriver().refreshAssertions();
        let axioms = self.getAssertions();
        // expand definitions in the conjecture as well
        let mut abd = Node::null();
        let success = self
            .abductSolver()
            .getAbduct(&axioms, conj, grammarType, &mut abd);
        // notify the state of whether the get-abduct call was successful, which
        // impacts the SMT mode.
        self.d_state.notifyGetAbduct(success);
        Assert!(success == !abd.isNull());
        abd
    }

    /// Get next abduct. This can only be called immediately after a successful
    /// call to getAbduct or getAbductNext.
    pub fn getAbductNext(&self) -> Node {
        Assert!(self.d_state.getStatusSolver().is_none());
        let _call = ResourceLimitedCall::new(self);
        if self.d_state.getMode() != SmtMode::ABDUCT {
            throw!(RecoverableModalException::new(
                "Cannot get-abduct-next unless immediately preceded by a successful call to \
                 get-abduct(-next)."
            ));
        }
        let mut abd = Node::null();
        let success = self.abductSolver().getAbductNext(&mut abd);
        // notify the state of whether the get-abduct-next call was successful
        self.d_state.notifyGetAbduct(success);
        Assert!(success == !abd.isNull());
        abd
    }

    /// eikon: the abduction solver, which cvc5 dereferences directly. It is
    /// made by finishInit when abducts are produced; the API refuses
    /// get-abduct otherwise.
    fn abductSolver(&self) -> std::cell::Ref<'_, AbductionSolver> {
        std::cell::Ref::map(self.d_abductSolver.borrow(), |s| {
            s.as_ref().expect("the abduction solver")
        })
    }

    /// eikon: the interpolation solver, as abductSolver.
    fn interpolSolver(&self) -> std::cell::Ref<'_, InterpolationSolver> {
        std::cell::Ref::map(self.d_interpolSolver.borrow(), |s| {
            s.as_ref().expect("the interpolation solver")
        })
    }

    /// Get list of quantified formulas that were instantiated on the last
    /// call to check-sat.
    pub fn getInstantiatedQuantifiedFormulas(&self, qs: &mut Vec<Node>) {
        let qe = self.getAvailableQuantifiersEngine("getInstantiatedQuantifiedFormulas");
        qe.getInstantiatedQuantifiedFormulas(qs);
    }

    /// Get instantiation term vectors for quantified formula q.
    ///
    /// This method is similar to above, but in the example above, we return
    /// the term vectors instead of the instantiated formulas.
    pub fn getInstantiationTermVectors(&self, q: &Node, tvecs: &mut Vec<Vec<Node>>) {
        let qe = self.getAvailableQuantifiersEngine("getInstantiationTermVectors");
        qe.getInstantiationTermVectors(q, tvecs);
    }

    /// Get the current set of assertions.  Only permitted if the
    /// SolverEngine is set to operate interactively.
    pub fn getAssertions(&self) -> Vec<Node> {
        // ensure this solver engine has been initialized
        self.finishInit();
        // note we always enable assertions, so it is available here
        self.getAssertionsInternal()
    }

    /// Get difficulty map, which populates dmap, mapping input assertions
    /// to a value that estimates their difficulty for solving the current
    /// problem.
    pub fn getDifficultyMap(&self, dmap: &mut BTreeMap<Node, Node>) {
        // ensure this solver engine has been initialized
        self.finishInit();
        if !self.d_env.getOptions().borrow().smt().produceDifficulty {
            throw!(ModalException::new(
                "Cannot get difficulty when difficulty option is off."
            ));
        }
        // the prop engine has the proof of false
        Assert!(self.d_pfManager.borrow().is_some());
        // get difficulty map from theory engine first
        let te = self.d_smtSolver.getTheoryEngine();
        // do not include lemmas
        te.getDifficultyMap(dmap, Some(false));
        // then ask proof manager to translate dmap in terms of the input
        self.pfManager()
            .translateDifficultyMap(dmap, &self.d_smtSolver.getAssertions());
    }

    /// Push a user-level context.
    /// throw@ ModalException, LogicException
    pub fn push(&self) {
        self.beginCall(None);
        self.smtDriver().refreshAssertions();
        self.d_ctxManager.userPush();
    }

    /// Pop a user-level context.  Throws an exception if nothing to pop.
    /// @throw ModalException
    pub fn pop(&self) {
        self.beginCall(None);
        self.d_ctxManager.userPop();

        // clear the learned literals from the preprocessor
        self.d_smtSolver.getPreprocessor().clearLearnedLiterals();

        // should we reset d_status here?
        // SMT-LIBv2 spec seems to imply no, but it would make sense to..
    }

    /// Resets the assertions of this SolverEngine. Both the assertions and
    /// the context levels are reset; the options and the declarations are
    /// kept.
    pub fn resetAssertions(&self) {
        if !self.d_state.isFullyInited() {
            // We're still in Start Mode, nothing asserted yet, do nothing.
            // (see solver execution modes in the SMT-LIB standard)
            Assert!(self.d_env.getContext().getLevel() == 0);
            Assert!(self.d_env.getUserContext().getLevel() == 0);
            return;
        }

        // This does not recover from a failure, since it does not reset e.g.
        // the theory engine. Check this before the context manager pops any
        // levels.
        self.d_smtSolver.checkUsable();
        self.d_ctxManager.notifyResetAssertions();

        // reset SmtSolver, which will construct a new prop engine
        self.d_smtSolver.resetAssertions();
    }

    /// Interrupt a running query.  This can be called from another thread
    /// or from a signal handler.  Throws a ModalException if the SolverEngine
    /// isn't currently in a query.
    pub fn interrupt(&self) {
        if !self.d_state.isFullyInited() {
            return;
        }
        self.d_smtSolver.interrupt();
    }

    /// Set a resource limit for SolverEngine operations.  This is like a time
    /// limit, but it's deterministic so that reproducible results can be
    /// obtained.  Currently, it's based on the number of conflicts.
    /// However, please bear in mind that the solver will check the limit
    /// only occasionally.
    ///
    /// @param cumulative Whether the limit applies to all calls (true), or to
    /// each call separately (false).
    pub fn setResourceLimit(&self, units: u64, cumulative: Option<bool>) {
        let cumulative = cumulative.unwrap_or(false);
        let opts = self.d_env.getOptions();
        let mut opts = opts.borrow_mut();
        if cumulative {
            opts.write_base().cumulativeResourceLimit = units;
        } else {
            opts.write_base().perCallResourceLimit = units;
        }
    }

    /// Set a per-call time limit for SolverEngine operations.
    ///
    /// A per-call time limit can be set at any time during the SolverEngine
    /// session, and applies to each call to checkSat() and the like that
    /// follows.
    pub fn setTimeLimit(&self, millis: u64) {
        self.d_env
            .getOptions()
            .borrow_mut()
            .write_base()
            .perCallMillisecondLimit = millis;
    }

    /// Print statistics changes since the last query.
    pub fn printStatisticsDiff(&self) {
        let err = cerr();
        self.d_env
            .getStatisticsRegistry()
            .printDiff(&mut *err.borrow_mut());
        self.d_env.getStatisticsRegistry().storeSnapshot();
    }

    /// Set an aspect of the current SMT execution environment.
    /// @param key The option to set
    /// @param value The value to set
    /// @param fromUser Whether this call was made by the user (as opposed to
    /// internally), which subjects it to the checks of safe mode
    /// @throw OptionException, ModalException
    pub fn setOption(&self, key: &str, value: &str, fromUser: Option<bool>) {
        let fromUser = fromUser.unwrap_or(false);
        // eikon: --safe-mode is expert, and safe (src/options/options_template.rs).
        if fromUser {
            let modeName = "safe mode";
            // Note that a regression that sets such an option must be marked with
            // "REQUIRES: unrestricted-mode" (or "REQUIRES: no-safe-mode" if the
            // option is admissible in stable mode), as the regression testers do not
            // infer this from the output of cvc5.
            // eikon: cvc5 refuses `trace` here, and expert options below; eikon
            // has neither, and getInfo throws for an unknown option.
            // verify its a regular option
            let oinfo = options::getInfo(&self.getOptions().borrow(), key);
            if oinfo.category == Category::REGULAR {
                if !oinfo.noSupports.is_empty() {
                    throw!(FatalOptionException::new(format!(
                        "cannot set option {key} in {modeName}, as this option does not support {}",
                        oinfo.noSupports.join(", ")
                    )));
                }
                if !self.d_safeOptsSetRegularOption.get() {
                    self.d_safeOptsSetRegularOption.set(true);
                    *self.d_safeOptsRegularOption.borrow_mut() = key.to_owned();
                    *self.d_safeOptsRegularOptionValue.borrow_mut() = value.to_owned();
                    self.d_safeOptsSetRegularOptionToDefault
                        .set(self.getOption(key) == value);
                } else {
                    // option exception
                    let regularOption = self.d_safeOptsRegularOption.borrow().clone();
                    let regularOptionValue = self.d_safeOptsRegularOptionValue.borrow().clone();
                    let mut ss = format!(
                        "cannot set two regular options ({regularOption} and {key}) in {modeName}."
                    );
                    // similar to above, if setting to default value for either of the
                    // regular options.
                    for i in 0..2 {
                        let rkey = if i == 0 { regularOption.as_str() } else { key };
                        let rvalue = if i == 0 {
                            regularOptionValue.as_str()
                        } else {
                            value
                        };
                        let isDefault = if i == 0 {
                            self.d_safeOptsSetRegularOptionToDefault.get()
                        } else {
                            self.getOption(key) == value
                        };
                        if isDefault {
                            // note this is not the case for options which safe mode
                            // explicitly disables.
                            ss += &format!(
                                " The value for {rkey} is already its current value ({rvalue}). \
                                 Omitting this option may avoid this exception."
                            );
                        }
                    }
                    throw!(FatalOptionException::new(ss));
                }
            }
        }
        options::set(&mut self.getOptions().borrow_mut(), key, value);
    }

    /// Set whether this SolverEngine is being used as an internal subsolver.
    pub fn setIsInternalSubsolver(&self) {
        self.d_isInternalSubsolver.set(true);
    }

    /// Is this an internal subsolver?
    pub fn isInternalSubsolver(&self) -> bool {
        self.d_isInternalSubsolver.get()
    }

    /// Get an aspect of the current SMT execution environment.
    /// @throw OptionException
    pub fn getOption(&self, key: &str) -> String {
        options::get(&self.getOptions().borrow(), key)
    }

    /// Get the options object of this engine.
    pub fn getOptions(&self) -> Rc<RefCell<Options>> {
        self.d_env.getOptions()
    }

    /// Get the resource manager of this SMT engine.
    pub fn getResourceManager(&self) -> Rc<ResourceManager> {
        self.d_env.getResourceManager()
    }

    /// eikon: `d_smtDriver`, which finishInit sets.
    fn smtDriver(&self) -> Rc<dyn SmtDriver> {
        self.d_smtDriver
            .borrow()
            .clone()
            .expect("the SMT driver is made by SolverEngine::finishInit")
    }
}

impl Drop for SolverEngine {
    fn drop(&mut self) {
        let cleanup = catch(|| {
            self.shutdown();

            // global push/pop around everything, to ensure proper destruction
            // of context-dependent data structures
            self.d_ctxManager.cleanup();

            // destroy all passes before destroying things that they refer to
            self.d_smtSolver.getPreprocessor().cleanup();
        });
        // eikon: the members are then destroyed in the order of their
        // declaration, which is the order in which cvc5 resets them.
        match cleanup {
            Ok(()) => {}
            Err(e) if e.is::<Exception>() => {
                let warning = self.d_env.warning();
                stream!(
                    &mut *warning.borrow_mut(),
                    "cvc5 threw an exception during cleanup.",
                    endl,
                    e.toString(),
                    endl
                );
            }
            Err(e) => rethrow(e),
        }
    }
}
