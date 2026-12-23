//! Port of src/theory/arith/linear/theory_arith_private.{h,cpp}.
//!
//! The linear arithmetic solver's state: the tableau, the partial model, the
//! constraint database, the simplex procedure and the members that follow
//! them. Its parts that point back to it (the callbacks, the constraint
//! database, the congruence manager and the simplex procedure) hold a
//! `Weak` to it, so it is built with `Rc::new_cyclic`; the LinearSolver that
//! owns it and the BranchAndBound, state and inference manager of
//! TheoryArith are followed through `Weak`s (docs/porting.md, "Mutual
//! references"). Its members are cells and its methods take `&self`. The
//! EagerProofGenerator and the LazyCDProof that cvc5 always builds exist
//! only with a proof node manager (docs/porting.md, "Trust nodes and eager
//! generators").
//!
//! Only the dual simplex runs in safe mode (docs/porting.md, "Safe mode
//! decides the scope"). So the following are not ported, with the members
//! and statistics that only they use: the FC, SOI and attempt-solution
//! simplex procedures (`d_fcSimplex`, `d_soiSimplex`,
//! `d_attemptSolSimplex`, `d_pass1SDP`, `d_otherSDP`); the approximate
//! simplex and what replays its results (`attemptSolveInteger`, which
//! returns false unless `--use-approx`, `solveInteger`, `replayLog`,
//! `replayLogRec`, `replayGetConstraint`, `replayAssert`, `replayLemmas`,
//! `tryBranchCut`, `importSolution`, `safeToCallApprox`,
//! `turnOffApproxFor`, `getSolveIntegerResource`, `getTreeLog`,
//! `getApproxStats`, `branchToNode`, `cutToLiteral`, `toSumNode`,
//! `complexityBelow`, `contains`, `drop`, `resolve`,
//! `resolveOutPropagated`, `subsumption`, `vectorToIntHoleConflict`,
//! `intHoleConflictToVector`, `d_replayedLemmas`,
//! `d_lastContextIntegerAttempted`, `d_likelyIntegerInfeasible`,
//! `d_guessedCoeffSet`, `d_guessedCoeffs`, `d_treeLog`, `d_replayVariables`,
//! `d_replayConstraints`, `d_lhsTmp`, `d_approxStats`,
//! `d_attemptSolveIntTurnedOff`, `d_solveIntMaybeHelp`,
//! `d_solveIntAttempts`), and `releaseArithVar`, which only the replay and
//! the temporary variables of the FC and SOI procedures call; the cuts they
//! queue (`d_approxCuts`, `d_acTmp`,
//! `hasFreshArithLiteral`, and the branch that `solveRelaxationOrPanic`
//! makes when the status is still unknown at full effort, which it never is
//! there); and the old bound propagation (`propagateCandidates`,
//! `propagateCandidate`, `propagateCandidateBound` and its two inline
//! callers, `d_candidateBasics`), which `--arith-new-prop`, an expert
//! option, replaces by default. `boundsInfo` served the SOI simplex's
//! callback. `flattenAndSort`, `debugPrintAssertions`, `debugPrintModel`,
//! `isSatLiteral` and `getSatValue` only trace, and
//! `entireStateIsConsistent` and `unenqueuedVariablesAreConsistent` are
//! only checked when tracing. The statistics that only the left-out code
//! or expert options update (`d_revertsOnConflicts`, `d_satPivots`,
//! `d_unsatPivots`, `d_unknownPivots`) are registered and not kept; the
//! others of the left-out code are not registered.
//!
//! Also left out, as nothing reaches them in cvc5 (docs/cvc5-changes.md,
//! "Code that nothing reaches"): `d_cutInContext`, which nothing fills or
//! reads, and the statistics `d_currSetToSmaller` and `d_smallerSetToCurr`,
//! registered here and never updated.
//!
//! The containers of nodes have not been audited for their order of
//! destruction (docs/porting.md, "Order of destruction").

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};
use std::rc::{Rc, Weak};

use crate::base::exception::{Exception, catch, rethrow};
use crate::base::pointer::Pointer;
use crate::context::cdhashset::CDHashSet;
use crate::context::cdinsert_hashmap::CDInsertHashMap;
use crate::context::cdlist::CDList;
use crate::context::cdo::CDO;
use crate::context::cdqueue::CDQueue;
use crate::context::context::ScopedPush;
use crate::expr::node_builder::NodeBuilder;
use crate::expr::node_manager::NodeManager;
use crate::preprocessing::util::ite_utilities::ContainsTermITEVisitor;
use crate::proof::eager_proof_generator::EagerProofGenerator;
use crate::proof::lazy_proof::LazyCDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::Pf;
use crate::proof::proof_node_manager::ProofNodeManager;
use crate::proof::trust_id::TrustId;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::logic_exception::LogicException;
use crate::theory::arith::arith_proof_rcons::ArithProofRCons;
use crate::theory::arith::arith_proof_utilities::{
    ensurePredTransform, getMacroSumUbCoeff, mkArithPolyNormRel,
};
use crate::theory::arith::arith_utilities::{isRelationOperator, mkBoolNode, negateKind};
use crate::theory::arith::branch_and_bound::BranchAndBound;
use crate::theory::arith::delta_rational::{DeltaRational, DeltaRationalException};
use crate::theory::arith::linear::arith_static_learner::ArithStaticLearner;
use crate::theory::arith::linear::arithvar::{ARITHVAR_SENTINEL, ArithVar};
use crate::theory::arith::linear::bound_counts::BoundInfoMap;
use crate::theory::arith::linear::callbacks::{
    BasicVarModelUpdateCallBack, DeltaComputeCallback, RaiseConflict, RaiseEqualityEngineConflict,
    SetupLiteralCallBack,
};
use crate::theory::arith::linear::congruence_manager::ArithCongruenceManager;
use crate::theory::arith::linear::constraint::{Constraint, ConstraintDatabase, ConstraintType};
use crate::theory::arith::linear::constraint_forward::{
    ConstraintCP, ConstraintCPVec, ConstraintP, NullConstraint, RationalVector,
};
use crate::theory::arith::linear::dio_solver::DioSolver;
use crate::theory::arith::linear::dual_simplex::DualSimplexDecisionProcedure;
use crate::theory::arith::linear::error_set::ErrorSet;
use crate::theory::arith::linear::infer_bounds::{ArithEntailmentCheckParameters, inferbounds};
use crate::theory::arith::linear::linear_equality::{LinearEqualityModule, UpdateTrackingCallback};
use crate::theory::arith::linear::linear_solver::LinearSolver;
use crate::theory::arith::linear::matrix::RowIndex;
use crate::theory::arith::linear::normal_form::{
    Comparison, Constant, Monomial, Polynomial, VarList, Variable,
};
use crate::theory::arith::linear::partial_model::ArithVariables;
use crate::theory::arith::linear::simplex::SimplexDecisionProcedure;
use crate::theory::arith::linear::tableau::Tableau;
use crate::theory::arith::rewriter::rewrite_atom as rewriter;
use crate::theory::inference_id::InferenceId;
use crate::theory::theory::{Effort, Theory};
use crate::theory::theory_state::TheoryState;
use crate::theory::trust_substitutions::TrustSubstitutionMap;
use crate::theory::uf::equality_engine::EqualityEngine;
use crate::theory::valuation::{EqualityStatus, Valuation};
use crate::theory::{THEORY_ARITH, TheoryId};
use crate::util::dense_map::DenseSet;
use crate::util::integer::Integer;
use crate::util::random::Random;
use crate::util::rational::Rational;
use crate::util::resource_manager::Resource;
use crate::util::result::Status;
use crate::util::statistics_registry::StatisticsRegistry;
use crate::util::statistics_stats::{AverageStat, CodeTimer, IntStat, TimerStat};
use crate::{
    AlwaysAssert, Assert, AssertEqual, Kind, Node, ProofRule, TNode, Unhandled, Unimplemented,
    Unreachable,
};
use crate::{exception_class, throw};

/// A set of nodes.
type NodeSet = HashSet<Node>;

/// Thrown by getDeltaValue for a term that has no model value.
#[derive(Clone, Debug)]
pub struct ModelException {
    pub(crate) base: Exception,
}

exception_class!(ModelException: Exception, base);

impl ModelException {
    pub fn new(n: &TNode, msg: &str) -> ModelException {
        ModelException {
            base: Exception::new(format!(
                "Cannot construct a model for {} as \n{msg}",
                n.toString()
            )),
        }
    }
}

/// These fields are designed to be accessible to TheoryArith methods.
struct Statistics {
    d_statAssertUpperConflicts: IntStat,
    d_statAssertLowerConflicts: IntStat,
    d_statUserVariables: IntStat,
    d_statAuxiliaryVariables: IntStat,
    d_statDisequalitySplits: IntStat,
    d_statDisequalityConflicts: IntStat,
    d_simplifyTimer: TimerStat,
    d_staticLearningTimer: TimerStat,

    d_presolveTime: TimerStat,

    d_newPropTime: TimerStat,

    d_externalBranchAndBounds: IntStat,

    d_initialTableauSize: IntStat,

    d_restartTimer: TimerStat,

    d_boundComputationTime: TimerStat,

    d_unknownChecks: IntStat,
    d_maxUnknownsInARow: IntStat,
    d_avgUnknownsInARow: AverageStat,

    d_commitsOnConflicts: IntStat,
    d_nontrivialSatChecks: IntStat,

    d_solveRealRelaxTimer: TimerStat,
}

impl Statistics {
    fn new(reg: &StatisticsRegistry, name: &str) -> Statistics {
        let int = |s: &str| reg.registerInt(&format!("{name}{s}"), None);
        let timer = |s: &str| reg.registerTimer(&format!("{name}{s}"), None);
        let statistics = Statistics {
            d_statAssertUpperConflicts: int("AssertUpperConflicts"),
            d_statAssertLowerConflicts: int("AssertLowerConflicts"),
            d_statUserVariables: int("UserVariables"),
            d_statAuxiliaryVariables: int("AuxiliaryVariables"),
            d_statDisequalitySplits: int("DisequalitySplits"),
            d_statDisequalityConflicts: int("DisequalityConflicts"),
            d_simplifyTimer: timer("simplifyTimer"),
            d_staticLearningTimer: timer("staticLearningTimer"),
            d_presolveTime: timer("presolveTime"),
            d_newPropTime: timer("newPropTimer"),
            d_externalBranchAndBounds: int("externalBranchAndBounds"),
            d_initialTableauSize: int("initialTableauSize"),
            d_restartTimer: {
                // eikon: d_currSetToSmaller and d_smallerSetToCurr, which
                // nothing updates, are registered and not kept.
                int("currSetToSmaller");
                int("smallerSetToCurr");
                timer("restartTimer")
            },
            d_boundComputationTime: timer("bound::time"),
            d_unknownChecks: int("status::unknowns"),
            d_maxUnknownsInARow: int("status::maxUnknownsInARow"),
            d_avgUnknownsInARow: reg
                .registerAverage(&format!("{name}status::avgUnknownsInARow"), None),
            d_commitsOnConflicts: {
                // eikon: registered and not kept, as only
                // --revert-arith-models-on-unsat, an expert option, updates
                // it.
                int("status::revertsOnConflicts");
                int("status::commitsOnConflicts")
            },
            d_nontrivialSatChecks: int("status::nontrivialSatChecks"),
            d_solveRealRelaxTimer: timer("z::solveRealRelax::timer"),
        };
        // eikon: registered and not kept, as only --arith-collect-pivots,
        // an expert option, fills them.
        reg.registerHistogram::<u32>(&format!("{name}pivots::sat"), None);
        reg.registerHistogram::<u32>(&format!("{name}pivots::unsat"), None);
        reg.registerHistogram::<u32>(&format!("{name}pivots::unknown"), None);
        statistics
    }
}

/// Implementation of QF_LRA.
/// Based upon:
/// http://research.microsoft.com/en-us/um/people/leonardo/cav06.pdf
pub struct TheoryArithPrivate {
    base: EnvObj,

    d_containing: Weak<LinearSolver>,

    /// Whether we encountered non-linear arithmetic at any time during
    /// solving.
    d_foundNl: Cell<bool>,

    /// eikon: owned here, as in cvc5, and followed by the
    /// LinearEqualityModule, which alone reads it.
    #[allow(dead_code)]
    d_rowTracking: Rc<RefCell<BoundInfoMap>>,

    /// Branch and bound utility
    d_bab: Weak<BranchAndBound>,
    /// To be used only for ppStaticLearn (where the solver is not active)
    d_state: Weak<dyn TheoryState>,
    /// The valuation
    d_valuation: Valuation,
    /// The proof node manager, if proofs are enabled for the theory
    d_pnm: Option<Rc<ProofNodeManager>>,
    /// The proof generator, for proofs of lemmas.
    d_pfGen: Option<Rc<EagerProofGenerator>>,
    /// Proof for solved equalities from ppAssert.
    d_ppAssertPf: Option<Rc<LazyCDProof>>,

    /// The constraint database associated with the theory.
    /// This must be declared before ArithPartialModel.
    d_constraintDatabase: Rc<ConstraintDatabase>,

    /// This is the result of the last full check.
    d_qflraStatus: Cell<Status>,
    d_unknownsInARow: Cell<i32>,

    /// Track whether some work has been done since the last cut.
    d_hasDoneWorkSinceCut: Cell<bool>,

    /// Static learner.
    d_learner: Rc<ArithStaticLearner>,

    /// The set of atoms that are currently in setup
    d_setupNodes: RefCell<NodeSet>,

    /// A superset of all of the assertions that currently are not the
    /// literal for their constraint do not match constraint literals.
    /// Not just the witnesses.
    d_assertionsThatDoNotMatchTheirLiterals: CDInsertHashMap<Node, ConstraintP>,

    /// Used for round robin branching.
    d_nextIntegerCheckVar: Cell<ArithVar>,

    /// Queue of Integer variables that are known to be equal to a constant.
    d_constantIntegerVariables: CDQueue<ArithVar>,

    /// List of all of the disequalities asserted in the current context
    /// that are not known to be satisfied.
    d_diseqQueue: CDQueue<ConstraintP>,

    /// Constraints that have yet to be processed by proagation work list.
    /// All of the elements have type of LowerBound, UpperBound, or
    /// Equality.
    ///
    /// This is empty at the beginning of every check call.
    ///
    /// If head()->getType() == LowerBound or UpperBound,
    /// then d_cPL[1] is the previous constraint in d_partialModel for the
    /// corresponding bound.
    /// If head()->getType() == Equality,
    /// then d_cPL[1] is the previous lowerBound in d_partialModel,
    /// and d_cPL[2] is the previous upperBound in d_partialModel.
    d_currentPropagationList: RefCell<VecDeque<ConstraintP>>,

    d_learnedBounds: CDQueue<ConstraintP>,

    /// The set of all registered nodes
    d_preregisteredNodes: CDHashSet<Node>,

    /// Manages information about the assignment and upper and lower bounds
    /// on variables.
    d_partialModel: Rc<ArithVariables>,

    /// The set of variables in error in the partial model.
    d_errorSet: Rc<ErrorSet>,

    /// The tableau for all of the constraints seen thus far in the system.
    d_tableau: Rc<Tableau>,

    /// Maintains the relationship between the PartialModel and the Tableau.
    d_linEq: Rc<LinearEqualityModule>,

    /// A Diophantine equation solver. Accesses the tableau and partial
    /// model (each in a read-only fashion).
    d_diosolver: DioSolver,

    /// Contains all of the conflicts found during a check.
    d_conflicts: CDList<(ConstraintCP, InferenceId)>,

    /// A conflict that is directly given as a node, not constraints.
    d_blackBoxConflict: CDO<Node>,
    /// A proof for the conflict in d_blackBoxConflict
    d_blackBoxConflictPf: CDO<Option<Pf>>,

    d_congruenceManager: Rc<ArithCongruenceManager>,
    d_cmEnabled: CDO<bool>,

    /// This is the dual simplex procedure.
    d_dualSimplex: DualSimplexDecisionProcedure,

    d_updatedBounds: RefCell<DenseSet>,
    d_candidateRows: RefCell<DenseSet>,

    d_cutCount: CDO<u32>,

    d_dioSolveResources: Cell<i32>,

    /// A buffer for farkas coefficients, used by rowImplicationCanBeApplied.
    d_farkasBuffer: RefCell<RationalVector>,

    /// Whether we have new facts in the current check.
    d_newFacts: Cell<bool>,
    /// The previous status, computed during preCheck, used for postCheck.
    d_previousStatus: Cell<Status>,

    d_statistics: Statistics,
}

impl TheoryArithPrivate {
    pub fn signal(&self, v: ArithVar) {
        self.d_errorSet.signalVariable(v);
    }

    fn var_begin(&self) -> Vec<ArithVar> {
        self.d_partialModel.var_begin().collect()
    }

    pub fn isSetup(&self, n: &Node) -> bool {
        self.d_setupNodes.borrow().contains(n)
    }

    pub fn markSetup(&self, n: &Node) {
        Assert!(!self.isSetup(n));
        self.d_setupNodes.borrow_mut().insert(n.clone());
    }

    fn isInteger(&self, x: ArithVar) -> bool {
        self.d_partialModel.isInteger(x)
    }

    fn isAuxiliaryVariable(&self, x: ArithVar) -> bool {
        self.d_partialModel.isAuxiliary(x)
    }

    fn isIntegerInput(&self, x: ArithVar) -> bool {
        self.d_partialModel.isIntegerInput(x)
            && self
                .d_preregisteredNodes
                .contains(&self.d_partialModel.asNode(x))
    }

    fn conflictQueueEmpty(&self) -> bool {
        self.d_conflicts.empty()
    }

    pub fn getNodeManager(&self) -> Rc<NodeManager> {
        self.base.nodeManager()
    }

    pub fn identify(&self) -> String {
        "TheoryArith".to_string()
    }

    fn proofsEnabled(&self) -> bool {
        self.d_pnm.is_some()
    }

    fn hasAnyUpdates(&self) -> bool {
        !self.d_updatedBounds.borrow().empty()
    }

    /// eikon: the proof node manager, when proofs are enabled.
    fn pnm(&self) -> &Rc<ProofNodeManager> {
        self.d_pnm.as_ref().expect("proofs are enabled")
    }

    /// eikon: the proof generator, which exists when proofs are enabled.
    fn pfGen(&self) -> &Rc<EagerProofGenerator> {
        self.d_pfGen.as_ref().expect("proofs are enabled")
    }

    pub fn new(
        env: &Rc<Env>,
        containing: &Weak<LinearSolver>,
        ts: &Weak<dyn TheoryState>,
        bab: &Weak<BranchAndBound>,
    ) -> Rc<TheoryArithPrivate> {
        let base = EnvObj::new(env);
        let context = base.context();
        let userContext = base.userContext();
        let sr = base.statisticsRegistry();
        let d_pnm = if env.isTheoryProofProducing() {
            env.getProofNodeManager()
        } else {
            None
        };
        let d_pfGen = env.getProofNodeManager().map(|pnm| {
            Rc::new(EagerProofGenerator::new(
                &pnm,
                Some(&userContext),
                "EagerProofGenerator",
            ))
        });
        let d_ppAssertPf = env.getProofNodeManager().map(|pnm| {
            Rc::new(LazyCDProof::new(
                &pnm,
                None,
                Some(&userContext),
                "TheoryArithPrivate::ppAssertPf",
                false,
                true,
            ))
        });
        let arithEqSolver = base.options().borrow().arith().arithEqSolver;
        Rc::new_cyclic(|this: &Weak<TheoryArithPrivate>| {
            let d_rowTracking = Rc::new(RefCell::new(BoundInfoMap::default()));
            let d_partialModel = ArithVariables::new(&context, DeltaComputeCallback::new(this));
            let d_constraintDatabase = ConstraintDatabase::new(
                env,
                &d_partialModel,
                RaiseConflict::new(this),
                d_pfGen.as_ref(),
            );
            let d_tableau = Rc::new(Tableau::new());
            let d_errorSet = ErrorSet::new(&sr, &d_partialModel);
            let d_linEq = LinearEqualityModule::new(
                &sr,
                &d_partialModel,
                &d_tableau,
                &d_rowTracking,
                BasicVarModelUpdateCallBack::new(this),
            );
            let d_congruenceManager = Rc::new(ArithCongruenceManager::new(
                env,
                &d_constraintDatabase,
                SetupLiteralCallBack::new(this),
                &d_partialModel,
                RaiseEqualityEngineConflict::new(this),
            ));
            let d_dualSimplex = DualSimplexDecisionProcedure::new(
                env,
                &d_linEq,
                &d_errorSet,
                RaiseConflict::new(this),
            );
            TheoryArithPrivate {
                d_containing: containing.clone(),
                d_foundNl: Cell::new(false),
                d_rowTracking,
                d_bab: bab.clone(),
                d_state: ts.clone(),
                d_valuation: ts.get().getValuation().clone(),
                d_pnm,
                d_pfGen,
                d_ppAssertPf,
                d_constraintDatabase,
                d_qflraStatus: Cell::new(Status::UNKNOWN),
                d_unknownsInARow: Cell::new(0),
                d_hasDoneWorkSinceCut: Cell::new(false),
                d_learner: ArithStaticLearner::new(env),
                d_setupNodes: RefCell::new(NodeSet::default()),
                d_assertionsThatDoNotMatchTheirLiterals: CDInsertHashMap::new(&context),
                d_nextIntegerCheckVar: Cell::new(0),
                d_constantIntegerVariables: CDQueue::new(&context, None, None),
                d_diseqQueue: CDQueue::new(&context, Some(false), None),
                d_currentPropagationList: RefCell::new(VecDeque::new()),
                d_learnedBounds: CDQueue::new(&context, None, None),
                d_preregisteredNodes: CDHashSet::new(&context),
                d_partialModel,
                d_errorSet,
                d_tableau,
                d_linEq,
                d_diosolver: DioSolver::new(env),
                d_conflicts: CDList::new(&context, None, None),
                d_blackBoxConflict: CDO::new(&context, Some(&Node::null())),
                d_blackBoxConflictPf: CDO::new(&context, Some(&None)),
                d_congruenceManager,
                d_cmEnabled: CDO::new(&context, Some(&!arithEqSolver)),
                d_dualSimplex,
                d_updatedBounds: RefCell::new(DenseSet::default()),
                d_candidateRows: RefCell::new(DenseSet::default()),
                d_cutCount: CDO::new(&context, Some(&0)),
                d_dioSolveResources: Cell::new(0),
                d_farkasBuffer: RefCell::new(RationalVector::new()),
                d_newFacts: Cell::new(false),
                d_previousStatus: Cell::new(Status::UNKNOWN),
                d_statistics: Statistics::new(&sr, "theory::arith::"),
                base,
            }
        })
    }

    pub fn finishInit(&self, ee: Option<&Rc<EqualityEngine>>) {
        if *self.d_cmEnabled.get() {
            Assert!(ee.is_some());
            self.d_congruenceManager.finishInit(ee.unwrap());
        }
    }

    fn isProofEnabled(&self) -> bool {
        self.d_pnm.is_some()
    }

    /// This is a conflict that is magically known to hold.
    pub fn raiseConflict(&self, a: &ConstraintCP, id: InferenceId) {
        Assert!(a.get().inConflict());
        Assert!(id != InferenceId::UNKNOWN);
        self.d_conflicts.push_back(&(a.clone(), id));
        // notify we are in conflict in this SAT context
        self.d_state.get().notifyInConflict();
    }

    /// Raise a conflict that is given as a node, with its proof.
    pub fn raiseBlackBoxConflict(&self, bb: &Node, pf: Option<Pf>) {
        if self.d_blackBoxConflict.get().isNull() {
            if self.isProofEnabled() {
                self.d_blackBoxConflictPf.set(&pf);
            }
            self.d_blackBoxConflict.set(bb);
            // notify we are in conflict in this SAT context
            self.d_state.get().notifyInConflict();
        }
    }

    /// Returns true iff a conflict has been raised. This method is public
    /// since it is needed by the ArithState class to know whether we are
    /// in conflict.
    pub fn anyConflict(&self) -> bool {
        !self.conflictQueueEmpty() || !self.d_blackBoxConflict.get().isNull()
    }

    fn revertOutOfConflict(&self) {
        self.d_partialModel.revertAssignmentChanges();
        self.clearUpdates();
        self.d_currentPropagationList.borrow_mut().clear();
    }

    fn clearUpdates(&self) {
        self.d_updatedBounds.borrow_mut().purge();
    }

    fn zeroDifferenceDetected(&self, x: ArithVar) {
        if *self.d_cmEnabled.get() {
            Assert!(self.d_congruenceManager.isWatchedVariable(x));
            Assert!(self.d_partialModel.upperBoundIsZero(x));
            Assert!(self.d_partialModel.lowerBoundIsZero(x));

            let lb = self.d_partialModel.getLowerBoundConstraint(x);
            let ub = self.d_partialModel.getUpperBoundConstraint(x);

            if lb.get().isEquality() {
                self.d_congruenceManager.watchedVariableIsZero(&lb);
            } else if ub.get().isEquality() {
                self.d_congruenceManager.watchedVariableIsZero(&ub);
            } else {
                self.d_congruenceManager
                    .watchedVariableIsZero_pair(&lb, &ub);
            }
        }
    }

    fn getDioCuttingResource(&self) -> bool {
        if self.d_dioSolveResources.get() > 0 {
            self.d_dioSolveResources
                .set(self.d_dioSolveResources.get() - 1);
            if self.d_dioSolveResources.get() == 0 {
                // eikon: --rr-turns is expert, so its value is its default.
                self.d_dioSolveResources.set(-3);
            }
            true
        } else {
            self.d_dioSolveResources
                .set(self.d_dioSolveResources.get() + 1);
            if self.d_dioSolveResources.get() >= 0 {
                // eikon: --dio-turns is expert, so its value is its default.
                self.d_dioSolveResources.set(10);
            }
            false
        }
    }

    /// procedure AssertLower( x_i >= c_i )
    fn AssertLower(&self, constraint: &ConstraintP) -> bool {
        Assert!(*constraint != NullConstraint);
        let c = constraint.get();
        Assert!(c.isLowerBound());
        Assert!(c.isTrue());
        Assert!(!c.negationHasProof());

        let x_i = c.getVariable();
        let c_i = c.getValue().clone();

        Assert!(!self.isInteger(x_i) || c_i.isIntegral());

        // TODO Relax to less than?
        if self.d_partialModel.lessThanLowerBound(x_i, &c_i) {
            return false; // sat
        }

        let cmpToUB = self.d_partialModel.cmpToUpperBound(x_i, &c_i);
        if cmpToUB > 0 {
            //  c_i < \lowerbound(x_i)
            let ubc = self.d_partialModel.getUpperBoundConstraint(x_i);
            let negation = c.getNegation();
            negation
                .get()
                .impliedByUnate(&self.base.nodeManager(), &ubc, true);

            self.raiseConflict(constraint, InferenceId::ARITH_CONF_LOWER);
            self.d_statistics.d_statAssertLowerConflicts.inc();
            return true;
        } else if cmpToUB == 0 {
            if self.isInteger(x_i) {
                self.d_constantIntegerVariables.push(&x_i);
            }
            let ub = self.d_partialModel.getUpperBoundConstraint(x_i);

            if *self.d_cmEnabled.get()
                && (!self.d_congruenceManager.isWatchedVariable(x_i) || c_i.sgn() != 0)
            {
                // if it is not a watched variable report it
                // if it is is a watched variable and c_i == 0,
                // let zeroDifferenceDetected(x_i) catch this
                self.d_congruenceManager
                    .equalsConstant_pair(constraint, &ub);
            }

            let vc = c.getValueCollection();
            if vc.hasEquality() {
                Assert!(vc.hasDisequality());
                let eq = vc.getEquality();
                let diseq = vc.getDisequality();
                // x <= b, x >= b |= x = b
                // (x > b or x < b or x = b)
                let triConflict = diseq.get().isTrue();

                if !eq.get().isTrue() {
                    eq.get().impliedByTrichotomy(constraint, &ub, triConflict);
                    eq.get().tryToPropagate();
                }
                if triConflict {
                    self.d_statistics.d_statDisequalityConflicts.inc();
                    self.raiseConflict(&eq, InferenceId::ARITH_CONF_TRICHOTOMY);
                    return true;
                }
            }
        } else {
            // l <= x <= u and l < u
            Assert!(cmpToUB < 0);
            let vc = c.getValueCollection();

            if vc.hasDisequality() {
                let diseq = vc.getDisequality();
                if diseq.get().isTrue() {
                    let ub = self
                        .d_constraintDatabase
                        .ensureConstraint(&vc, ConstraintType::UpperBound);
                    let negUb = ub.get().getNegation();

                    // l <= x, l != x |= l < x
                    // |= not (l >= x)
                    let ubInConflict = ub.get().hasProof();
                    let learnNegUb = !(negUb.get().hasProof());
                    if learnNegUb {
                        negUb
                            .get()
                            .impliedByTrichotomy(constraint, &diseq, ubInConflict);
                        negUb.get().tryToPropagate();
                    }
                    if ubInConflict {
                        self.raiseConflict(&ub, InferenceId::ARITH_CONF_TRICHOTOMY);
                        return true;
                    } else if learnNegUb {
                        self.d_learnedBounds.push(&negUb);
                    }
                }
            }
        }

        {
            let mut list = self.d_currentPropagationList.borrow_mut();
            list.push_back(constraint.clone());
            list.push_back(self.d_partialModel.getLowerBoundConstraint(x_i));
        }

        self.d_partialModel.setLowerBoundConstraint(constraint);

        if *self.d_cmEnabled.get() && self.d_congruenceManager.isWatchedVariable(x_i) {
            let sgn = c_i.sgn();
            if sgn > 0 {
                self.d_congruenceManager
                    .watchedVariableCannotBeZero(constraint);
            } else if sgn == 0 && self.d_partialModel.upperBoundIsZero(x_i) {
                self.zeroDifferenceDetected(x_i);
            }
        }

        self.d_updatedBounds.borrow_mut().softAdd(x_i);

        if !self.d_tableau.isBasic(x_i) {
            let below = *self.d_partialModel.getAssignment(x_i, None) < c_i;
            if below {
                self.d_linEq.update(x_i, &c_i);
            }
        } else {
            self.d_errorSet.signalVariable(x_i);
        }

        false // sat
    }

    /// procedure AssertUpper( x_i <= c_i)
    fn AssertUpper(&self, constraint: &ConstraintP) -> bool {
        Assert!(*constraint != NullConstraint);
        let c = constraint.get();
        Assert!(c.isUpperBound());
        Assert!(c.isTrue());
        Assert!(!c.negationHasProof());

        let x_i = c.getVariable();
        let c_i = c.getValue().clone();

        // Too strong because of rounding with integers
        // Assert(!constraint->hasLiteral() || original ==
        // constraint->getLiteral());
        Assert!(!self.isInteger(x_i) || c_i.isIntegral());

        if self.d_partialModel.greaterThanUpperBound(x_i, &c_i) {
            // \upperbound(x_i) <= c_i
            return false; // sat
        }

        // cmpToLb =  \lowerbound(x_i).cmp(c_i)
        let cmpToLB = self.d_partialModel.cmpToLowerBound(x_i, &c_i);
        if cmpToLB < 0 {
            //  \upperbound(x_i) < \lowerbound(x_i)
            // l_i <= x_i and c_i < l_i |= c_i < x_i
            // or ... |= not (x_i <= c_i)
            let lbc = self.d_partialModel.getLowerBoundConstraint(x_i);
            let negConstraint = c.getNegation();
            negConstraint
                .get()
                .impliedByUnate(&self.base.nodeManager(), &lbc, true);
            self.raiseConflict(constraint, InferenceId::ARITH_CONF_UPPER);
            self.d_statistics.d_statAssertUpperConflicts.inc();
            return true;
        } else if cmpToLB == 0 {
            // \lowerBound(x_i) == \upperbound(x_i)
            if self.isInteger(x_i) {
                self.d_constantIntegerVariables.push(&x_i);
            }

            let vc = c.getValueCollection();
            let lb = self.d_partialModel.getLowerBoundConstraint(x_i);
            if *self.d_cmEnabled.get()
                && (!self.d_congruenceManager.isWatchedVariable(x_i) || c_i.sgn() != 0)
            {
                // if it is not a watched variable report it
                // if it is is a watched variable and c_i == 0,
                // let zeroDifferenceDetected(x_i) catch this
                self.d_congruenceManager
                    .equalsConstant_pair(&lb, constraint);
            }

            if vc.hasDisequality() {
                Assert!(vc.hasDisequality());
                let eq = vc.getEquality();
                let diseq = vc.getDisequality();
                // x <= b, x >= b |= x = b
                // (x > b or x < b or x = b)
                let triConflict = diseq.get().isTrue();
                if !eq.get().isTrue() {
                    eq.get().impliedByTrichotomy(constraint, &lb, triConflict);
                    eq.get().tryToPropagate();
                }
                if triConflict {
                    self.d_statistics.d_statDisequalityConflicts.inc();
                    self.raiseConflict(&eq, InferenceId::ARITH_CONF_TRICHOTOMY);
                    return true;
                }
            }
        } else if cmpToLB > 0 {
            // l <= x <= u and l < u
            Assert!(cmpToLB > 0);
            let vc = c.getValueCollection();

            if vc.hasDisequality() {
                let diseq = vc.getDisequality();
                if diseq.get().isTrue() {
                    let lb = self
                        .d_constraintDatabase
                        .ensureConstraint(&vc, ConstraintType::LowerBound);
                    let negLb = lb.get().getNegation();

                    // x <= u, u != x |= u < x
                    // |= not (u >= x)
                    let lbInConflict = lb.get().hasProof();
                    let learnNegLb = !(negLb.get().hasProof());
                    if learnNegLb {
                        negLb
                            .get()
                            .impliedByTrichotomy(constraint, &diseq, lbInConflict);
                        negLb.get().tryToPropagate();
                    }
                    if lbInConflict {
                        self.raiseConflict(&lb, InferenceId::ARITH_CONF_TRICHOTOMY);
                        return true;
                    } else if learnNegLb {
                        self.d_learnedBounds.push(&negLb);
                    }
                }
            }
        }

        {
            let mut list = self.d_currentPropagationList.borrow_mut();
            list.push_back(constraint.clone());
            list.push_back(self.d_partialModel.getUpperBoundConstraint(x_i));
        }

        // It is fine if this is NullConstraint
        self.d_partialModel.setUpperBoundConstraint(constraint);

        if *self.d_cmEnabled.get() && self.d_congruenceManager.isWatchedVariable(x_i) {
            let sgn = c_i.sgn();
            if sgn < 0 {
                self.d_congruenceManager
                    .watchedVariableCannotBeZero(constraint);
            } else if sgn == 0 && self.d_partialModel.lowerBoundIsZero(x_i) {
                self.zeroDifferenceDetected(x_i);
            }
        }

        self.d_updatedBounds.borrow_mut().softAdd(x_i);

        if !self.d_tableau.isBasic(x_i) {
            let above = *self.d_partialModel.getAssignment(x_i, None) > c_i;
            if above {
                self.d_linEq.update(x_i, &c_i);
            }
        } else {
            self.d_errorSet.signalVariable(x_i);
        }

        false // sat
    }

    /// procedure AssertEquality( x_i == c_i )
    fn AssertEquality(&self, constraint: &ConstraintP) -> bool {
        Assert!(*constraint != NullConstraint);
        let c = constraint.get();
        Assert!(c.isEquality());
        Assert!(c.isTrue());
        Assert!(!c.negationHasProof());

        let x_i = c.getVariable();
        let c_i = c.getValue().clone();

        // Should be fine in integers
        Assert!(!self.isInteger(x_i) || c_i.isIntegral());

        let cmpToLB = self.d_partialModel.cmpToLowerBound(x_i, &c_i);
        let cmpToUB = self.d_partialModel.cmpToUpperBound(x_i, &c_i);

        // u_i <= c_i <= l_i
        // This can happen if both c_i <= x_i and x_i <= c_i are in the system.
        if cmpToUB >= 0 && cmpToLB <= 0 {
            return false; // sat
        }

        if cmpToUB > 0 || cmpToLB < 0 {
            let cb = if cmpToUB > 0 {
                self.d_partialModel.getUpperBoundConstraint(x_i)
            } else {
                self.d_partialModel.getLowerBoundConstraint(x_i)
            };
            let diseq = c.getNegation();
            Assert!(!diseq.get().isTrue());
            diseq
                .get()
                .impliedByUnate(&self.base.nodeManager(), &cb, true);
            self.raiseConflict(constraint, InferenceId::ARITH_CONF_EQ);
            return true;
        }

        Assert!(cmpToUB <= 0);
        Assert!(cmpToLB >= 0);
        Assert!(cmpToUB < 0 || cmpToLB > 0);

        if self.isInteger(x_i) {
            self.d_constantIntegerVariables.push(&x_i);
        }

        // Don't bother to check whether x_i != c_i is in d_diseq
        // The a and (not a) should never be on the fact queue
        {
            let mut list = self.d_currentPropagationList.borrow_mut();
            list.push_back(constraint.clone());
            list.push_back(self.d_partialModel.getLowerBoundConstraint(x_i));
            list.push_back(self.d_partialModel.getUpperBoundConstraint(x_i));
        }

        self.d_partialModel.setUpperBoundConstraint(constraint);
        self.d_partialModel.setLowerBoundConstraint(constraint);

        if *self.d_cmEnabled.get() {
            if self.d_congruenceManager.isWatchedVariable(x_i) {
                let sgn = c_i.sgn();
                if sgn == 0 {
                    self.zeroDifferenceDetected(x_i);
                } else {
                    self.d_congruenceManager
                        .watchedVariableCannotBeZero(constraint);
                    self.d_congruenceManager.equalsConstant(constraint);
                }
            } else {
                self.d_congruenceManager.equalsConstant(constraint);
            }
        }

        self.d_updatedBounds.borrow_mut().softAdd(x_i);

        if !self.d_tableau.isBasic(x_i) {
            let differs = *self.d_partialModel.getAssignment(x_i, None) != c_i;
            if differs {
                self.d_linEq.update(x_i, &c_i);
            }
        } else {
            self.d_errorSet.signalVariable(x_i);
        }

        false
    }

    /// procedure AssertDisequality( x_i != c_i )
    fn AssertDisequality(&self, constraint: &ConstraintP) -> bool {
        Assert!(*constraint != NullConstraint);
        let c = constraint.get();
        Assert!(c.isDisequality());
        Assert!(c.isTrue());
        Assert!(!c.negationHasProof());

        let x_i = c.getVariable();
        let c_i = c.getValue().clone();

        // Should be fine in integers
        Assert!(!self.isInteger(x_i) || c_i.isIntegral());

        if *self.d_cmEnabled.get() && self.d_congruenceManager.isWatchedVariable(x_i) {
            let sgn = c_i.sgn();
            if sgn == 0 {
                self.d_congruenceManager
                    .watchedVariableCannotBeZero(constraint);
            }
        }

        let vc = c.getValueCollection();
        if vc.hasLowerBound() && vc.hasUpperBound() {
            let lb = vc.getLowerBound();
            let ub = vc.getUpperBound();
            if lb.get().isTrue() && ub.get().isTrue() {
                let eq = c.getNegation();
                eq.get().impliedByTrichotomy(&lb, &ub, true);
                self.raiseConflict(constraint, InferenceId::ARITH_CONF_TRICHOTOMY);
                // in conflict
                self.d_statistics.d_statDisequalityConflicts.inc();
                return true;
            }
        }
        if vc.hasLowerBound() {
            let lb = vc.getLowerBound();
            if lb.get().isTrue() {
                let ub = self
                    .d_constraintDatabase
                    .ensureConstraint(&vc, ConstraintType::UpperBound);
                Assert!(!ub.get().isTrue());
                let negUb = ub.get().getNegation();
                if !negUb.get().isTrue() {
                    negUb.get().impliedByTrichotomy(constraint, &lb, false);
                    negUb.get().tryToPropagate();
                    self.d_learnedBounds.push(&negUb);
                }
            }
        }
        if vc.hasUpperBound() {
            let ub = vc.getUpperBound();
            if ub.get().isTrue() {
                let lb = self
                    .d_constraintDatabase
                    .ensureConstraint(&vc, ConstraintType::LowerBound);
                Assert!(!lb.get().isTrue());

                let negLb = lb.get().getNegation();
                if !negLb.get().isTrue() {
                    negLb.get().impliedByTrichotomy(constraint, &ub, false);
                    negLb.get().tryToPropagate();

                    self.d_learnedBounds.push(&negLb);
                }
            }
        }

        let split = c.isSplit();

        if !split && c_i == *self.d_partialModel.getAssignment(x_i, None) {
            self.outputTrustedLemma(&c.split(), InferenceId::ARITH_SPLIT_DEQ);
            return false;
        } else if self.d_partialModel.strictlyLessThanLowerBound(x_i, &c_i)
            || self.d_partialModel.strictlyGreaterThanUpperBound(x_i, &c_i)
        {
            // eikon: cvc5 traces each of these two cases.
        } else if !split {
            self.d_diseqQueue.push(constraint);
            self.d_partialModel.invalidateDelta();
        }
        false
    }

    /// Called when n is notified as being a shared term with TheoryArith.
    pub fn notifySharedTerm(&self, n: &TNode) {
        if n.isConst() {
            self.d_partialModel.invalidateDelta();
        }
        if !n.isConst() && !self.isSetup(&Node::from(n)) {
            let poly = Polynomial::parsePolynomial(n);
            for m in poly.iter() {
                if !m.isConstant() && !self.isSetup(m.getVarList().getNode()) {
                    self.setupVariableList(m.getVarList());
                }
            }
        }
    }

    /// Get the candidate model value of var, or null if it has none.
    pub fn getCandidateModelValue(&self, term: &TNode) -> Node {
        let result = catch(|| {
            let drv = self.getDeltaValue(term);
            let delta = self.d_partialModel.getDelta().clone();
            let qmodel = drv.substituteDelta(&delta);
            NodeManager::mkConstRealOrInt_type(&term.getType(None), &qmodel)
        });
        match result {
            Ok(n) => n,
            Err(t) if t.is::<DeltaRationalException>() || t.is::<ModelException>() => Node::null(),
            Err(t) => rethrow(t),
        }
    }

    /// Does preprocessing of the input formula, used by TheoryArith's
    /// ppAssert.
    pub fn ppAssert(&self, tin: &TrustNode, outSubstitutions: &TrustSubstitutionMap) -> bool {
        let _codeTimer = CodeTimer::new(&self.d_statistics.d_simplifyTimer, None);
        let in_ = tin.getNode();

        // Solve equalities
        let mut minVar = Node::null();
        if in_.getKind() == Kind::EQUAL
            && <dyn Theory>::theoryOf(&in_[0].getType(None), None) == THEORY_ARITH
        {
            // Equalities are not normalized by the rewriter, see
            // rewriter::normalizeEquality. We compute the normal form here,
            // which is required for solving for a variable below. Note that
            // the substitution we infer is justified by tin, which proves the
            // original equality.
            let inn =
                rewriter::normalizeEquality(&self.base.nodeManager(), &TNode::from(&in_), None);
            if inn.getKind() != Kind::EQUAL {
                // normalized to a Boolean constant, no substitution
                return false;
            }
            let cmp = Comparison::parseNormalForm(&TNode::from(&inn));

            let left = cmp.getLeft();

            let m = left.getHead();
            if m.getVarList().singleton() {
                let vl = m.getVarList();
                let var = vl.getNode().clone();
                // if vl.isIntegral then m.getConstant().isOne()
                if var.isVar() && (!vl.isIntegral() || m.getConstant().isOne()) {
                    minVar = var;
                }
            }

            // Solve for variable
            if !minVar.isNull() {
                let right = cmp.getRight();
                let mut elim = right.getNode().clone();
                // ax + p = c -> (ax + p) -ax - c = -ax
                // x = (p - ax - c) * -1/a
                // Add the substitution if not recursive
                Assert!(elim == self.base.rewrite(&TNode::from(&elim)));

                if elim.getType(None).isInteger() && !minVar.getType(None).isInteger() {
                    elim = self.base.nodeManager().mkNode(Kind::TO_REAL, &elim);
                } else if minVar.getType(None).isInteger()
                    && !elim.getType(None).isInteger()
                    && elim.isConst()
                    && elim.getConst::<Rational>().isIntegral()
                {
                    // The normal form of an equality between real terms is an
                    // equality between real terms as well, e.g. the normal
                    // form of (= (to_real x) 0.0) is itself. Since
                    // Comparison::getLeft strips the cast, we may have solved
                    // for an integer variable, in which case we convert the
                    // solved form to an integer constant here.
                    let r = elim.getConst::<Rational>().clone();
                    elim = self.base.nodeManager().mkConstInt(&r);
                }

                // eikon: --pp-assert-max-sub-size is expert, so its value is its
                // default.
                if right.size() > 2 {
                    // eikon: cvc5 traces that the right hand side contains
                    // too many terms.
                } else if self
                    .d_valuation
                    .isLegalElimination(&TNode::from(&minVar), &TNode::from(&elim))
                {
                    // cannot eliminate integers here unless we know the
                    // resulting substitution is integral
                    AssertEqual!(elim.getType(None), minVar.getType(None));
                    outSubstitutions.addSubstitutionSolved(
                        &TNode::from(&minVar),
                        &TNode::from(&elim),
                        &self.mkSolvedEq(&minVar, &elim, tin),
                    );
                    return true;
                }
            }
        }

        // If a relation, remember the bound
        match in_.getKind() {
            Kind::LEQ | Kind::LT | Kind::GEQ | Kind::GT if in_[0].isVar() => {
                self.d_learner.addBound(&TNode::from(&in_));
            }
            _ => {
                // Do nothing
            }
        }

        false
    }

    /// Make the trust node for the solved form x = t of the equality proven
    /// by tin.
    pub fn mkSolvedEq(&self, x: &Node, t: &Node, tin: &TrustNode) -> TrustNode {
        let eq = x.eqNode(&TNode::from(t));
        let in_ = tin.getNode();
        if eq == in_ || !self.proofsEnabled() || tin.getGenerator().is_none() {
            // no proof required, or no proof to base the solved form on
            return tin.clone();
        }
        // Note that eq is *not* the rewritten form of in, since the rewriter
        // does not normalize equalities, see rewriter::normalizeEquality.
        // Hence we cannot rely on TrustSubstitutionMap::addSubstitutionSolved
        // to relate the two by rewriting, which would introduce a trust step
        // (SUBS_EQ). Instead we prove eq from in by polynomial normalization
        // here.
        let pf = mkArithPolyNormRel(self.pnm(), &in_, &eq);
        Assert!(pf.is_some(), "{in_:?} and {eq:?} are not poly norm");
        let Some(pf) = pf else {
            return tin.clone();
        };
        let ppAssertPf = self.d_ppAssertPf.as_ref().expect("proofs are enabled");
        // the proof of in is provided lazily by the generator of tin
        ppAssertPf.addLazyStep(
            &in_,
            &tin.getGenerator().unwrap(),
            false,
            "LazyCDProof::addLazyStep",
            false,
        );
        ppAssertPf.addProof(&pf, CDPOverwrite::ASSUME_ONLY, false);
        ppAssertPf.addStep(
            &eq,
            ProofRule::EQ_RESOLVE,
            &[in_.clone(), in_.eqNode(&TNode::from(&eq))],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        let pg: Rc<dyn ProofGenerator> = ppAssertPf.clone();
        TrustNode::mkTrustLemma(&eq, Some(&pg))
    }

    pub fn ppStaticLearn(&self, n: &TNode, learned: &mut Vec<TrustNode>) {
        let _codeTimer = CodeTimer::new(&self.d_statistics.d_staticLearningTimer, None);
        self.d_learner.staticLearning(n, learned);
    }

    /// This function sets up the variable x.
    fn setupVariable(&self, x: &Variable) {
        let n = x.getNode().clone();

        Assert!(!self.isSetup(&n));

        self.d_statistics.d_statUserVariables.inc();
        self.requestArithVar(&TNode::from(&n), false, false);
        // ArithVar varN = requestArithVar(n,false);
        // setupInitialValue(varN);

        self.markSetup(&n);
    }

    /// This function sets up the variable list vl.
    fn setupVariableList(&self, vl: &VarList) {
        Assert!(!vl.empty());

        let vlNode = vl.getNode().clone();
        Assert!(!self.isSetup(&vlNode));
        Assert!(!self.d_partialModel.hasArithVar(&TNode::from(&vlNode)));

        for var in vl.iter() {
            if !self.isSetup(var.getNode()) {
                self.setupVariable(&var);
            }
        }

        if !vl.singleton() {
            // vl is the product of at least 2 variables
            // vl : (* v1 v2 ...)
            if self.base.logicInfo().isLinear() {
                throw!(LogicException::new(
                    "A non-linear fact was asserted to arithmetic in a linear logic."
                ));
            }
            self.d_foundNl.set(true);

            self.d_statistics.d_statUserVariables.inc();
            self.requestArithVar(&TNode::from(&vlNode), false, false);
            // ArithVar av = requestArithVar(vlNode, false);
            // setupInitialValue(av);

            self.markSetup(&vlNode);
        }
        // eikon: cvc5 also sets d_foundNl for a transcendental function
        // (EXPONENTIAL, SINE, COSINE, TANGENT), which safe mode excludes.

        // Note:
        // Only call markSetup if the VarList is not a singleton.
        // See the comment in setupPolynomail for more.
    }

    /// This function sets up the polynomial poly.
    fn setupPolynomial(&self, poly: &Polynomial) {
        Assert!(!poly.containsConstant());
        let polyNode = poly.getNode().clone();

        Assert!(!self.isSetup(&polyNode));
        Assert!(!self.d_partialModel.hasArithVar(&TNode::from(&polyNode)));

        for mono in poly.iter() {
            let vl = mono.getVarList();
            if !self.isSetup(vl.getNode()) {
                self.setupVariableList(vl);
            }
        }

        if polyNode.getKind() == Kind::ADD {
            let mut variables: Vec<ArithVar> = Vec::new();
            let mut coefficients: Vec<Rational> = Vec::new();
            self.asVectors(poly, &mut coefficients, &mut variables);

            let varSlack = self.requestArithVar(&TNode::from(&polyNode), true, false);
            self.d_tableau.addRow(varSlack, &coefficients, &variables);
            self.setupBasicValue(varSlack);
            self.d_linEq
                .trackRowIndex(self.d_tableau.basicToRowIndex(varSlack));

            // Add differences to the difference manager
            let monos: Vec<Monomial> = poly.iter().collect();
            if monos.len() == 2 {
                let first = &monos[0];
                let second = &monos[1];
                if first.getConstant().isOne() && *second.getConstant().getValue() == -1 {
                    let vl0 = first.getVarList();
                    let vl1 = second.getVarList();
                    if vl0.singleton() && vl1.singleton() {
                        self.d_congruenceManager.addWatchedPair(
                            varSlack,
                            &TNode::from(vl0.getNode()),
                            &TNode::from(vl1.getNode()),
                        );
                    }
                }
            }

            self.d_statistics.d_statAuxiliaryVariables.inc();
            self.markSetup(&polyNode);
        }

        // Note:
        // It is worth documenting that polyNode should only be marked as
        // being setup by this function if it has kind ADD.
        // Other kinds will be marked as being setup by lower levels of setup
        // specifically setupVariableList.
    }

    /// This function sets up the atom.
    pub fn setupAtom(&self, atom: &TNode) {
        Assert!(isRelationOperator(atom.getKind()), "{atom:?}");
        Assert!(!self.isSetup(&Node::from(atom)));
        Assert!(!self.d_constraintDatabase.hasLiteral(atom));

        // Equalities are not normalized by the rewriter, since normalizing
        // an equality does not preserve its terms, which is incompatible
        // with theory combination, see rewriter::normalizeEquality. We thus
        // compute the normal form here, which determines the constraint that
        // atom corresponds to. Note we normalize all equalities here, and not
        // only those for which Comparison::isNormalAtom is false, since the
        // latter is not a sufficient criterion. For example
        // (= x (* (- 6) x)) is structurally a normal atom, although its
        // normal form is (= x 0).
        let mut natom = Node::from(atom);
        if atom.getKind() == Kind::EQUAL {
            natom = rewriter::normalizeEquality(&self.base.nodeManager(), atom, None);
            // Note the normal form is not a Boolean constant, since atom is
            // in rewritten form, which evaluates equalities between constant
            // sides.
            Assert!(natom.getKind() == Kind::EQUAL);
            // Note that we do *not* set up the normal form of atom here.
            // Doing so would introduce a second literal for the constraint of
            // atom, which the SAT solver would then have to relate to atom
            // via the lemma below. It suffices to make atom itself the
            // literal of its constraint, in which case propagations and
            // explanations are stated in terms of atom.
        }
        Assert!(Comparison::isNormalAtom(&TNode::from(&natom)), "{natom:?}");
        let cmp = Comparison::parseNormalForm(&TNode::from(&natom));
        let nvp = cmp.normalizedVariablePart();
        Assert!(!nvp.isZero());

        if !self.isSetup(nvp.getNode()) {
            self.setupPolynomial(&nvp);
        }

        let c = self
            .d_constraintDatabase
            .addLiteral(atom, &TNode::from(&natom));
        // It is possible that two distinct atoms correspond to the same
        // constraint, which is the case when atom is not in normal form and
        // another atom with the same normal form was already set up. In this
        // rare case, the atoms are distinct literals for the SAT solver,
        // which would otherwise have to discover their equivalence lazily
        // via conflicts. We instead send a lemma stating that they are
        // equivalent. Note that if atom is the first literal of its
        // constraint, no lemma is required, since the linear solver states
        // its propagations and explanations in terms of the literal of a
        // constraint.
        let lit = c.get().getLiteral();
        // Note we mark the atom as setup before sending the lemma below,
        // since sending a lemma may lead to this atom being preregistered
        // again.
        self.markSetup(&Node::from(atom));
        if lit != *atom {
            Assert!(lit.getKind() == Kind::EQUAL && atom.getKind() == Kind::EQUAL);
            let lem = lit.eqNode(atom);
            let mut tlem = TrustNode::null();
            if self.proofsEnabled() {
                // The two atoms are equivalent up to polynomial
                // normalization.
                let pf = mkArithPolyNormRel(self.pnm(), &lit, &Node::from(atom));
                Assert!(pf.is_some(), "{lit:?} and {atom:?} are not poly norm");
                if let Some(pf) = pf {
                    tlem = self.pfGen().mkTrustNode(&lem, Some(&pf), false);
                }
            }
            if tlem.isNull() {
                tlem = TrustNode::mkTrustLemma(&lem, None);
            }
            self.outputTrustedLemma(&tlem, InferenceId::ARITH_EQUIV_ATOM);
        }
    }

    /// Does non-context dependent setup for a node connected to a theory.
    pub fn preRegisterTerm(&self, n: &TNode) {
        self.d_preregisteredNodes.insert(&Node::from(n));

        let result = catch(|| {
            if isRelationOperator(n.getKind()) {
                if !self.isSetup(&Node::from(n)) {
                    self.setupAtom(n);
                }
                let c = self.d_constraintDatabase.lookup(n);
                Assert!(c != NullConstraint);

                // Note that the constraint may already be preregistered,
                // since multiple atoms may correspond to the same
                // constraint, see setupAtom.
                if !c.get().canBePropagated() {
                    c.get().setPreregistered();
                }
            }
        });
        match result {
            Ok(()) => {}
            Err(t) if t.is::<LogicException>() => {
                let le = t.get::<LogicException>().unwrap();
                throw!(LogicException::new(format!(
                    "{}\nThe fact in question: {}\n",
                    le.base.getMessage(),
                    n.toString()
                )));
            }
            Err(t) => rethrow(t),
        }
    }

    /// Request a new arithmetic variable for x.
    ///
    /// eikon: `internal` is true only for the temporary variables of the FC
    /// and SOI procedures and the replay of the approximate simplex, which
    /// are not ported.
    pub fn requestArithVar(&self, x: &TNode, aux: bool, internal: bool) -> ArithVar {
        // TODO : The VarList trick is good enough?
        let xk = x.getKind();
        Assert!(self.isLeaf(x) || VarList::isMember(x) || xk == Kind::ADD || internal);
        // eikon: cvc5 also refuses IAND and the transcendental functions,
        // which safe mode excludes.
        if self.base.logicInfo().isLinear() && Variable::isDivMember(x) {
            throw!(LogicException::new(format!(
                "A non-linear fact was asserted to arithmetic in a linear logic: {}",
                x.toString()
            )));
        }
        Assert!(!self.d_partialModel.hasArithVar(x));
        Assert!(x.getType(None).isRealOrInt()); // real or integer

        let max = self.d_partialModel.getNumberOfVariables();
        let varX = self.d_partialModel.allocate(&Node::from(x), Some(aux));

        let reclaim = max >= self.d_partialModel.getNumberOfVariables();

        if !reclaim {
            self.d_dualSimplex.increaseMax();

            self.d_tableau.base.increaseSize();
        }
        self.d_constraintDatabase.addVariable(varX);

        Assert!(!self.d_partialModel.hasUpperBound(varX));
        Assert!(!self.d_partialModel.hasLowerBound(varX));

        varX
    }

    fn asVectors(&self, p: &Polynomial, coeffs: &mut Vec<Rational>, variables: &mut Vec<ArithVar>) {
        for mono in p.iter() {
            let constant = mono.getConstant();
            let variable = mono.getVarList();

            let n = TNode::from(variable.getNode());

            // TODO: This VarList::isMember(n) can be stronger
            Assert!(self.isLeaf(&n) || VarList::isMember(&n));
            Assert!(self.theoryOf(&n) != THEORY_ARITH || self.d_partialModel.hasArithVar(&n));

            Assert!(self.d_partialModel.hasArithVar(&n));
            let av = self.d_partialModel.asArithVar(&n);

            coeffs.push(constant.getValue().clone());
            variables.push(av);
        }
    }

    /// Requirements:
    /// For basic variables the row must have been added to the tableau.
    fn setupBasicValue(&self, x: ArithVar) {
        Assert!(self.d_tableau.isBasic(x));
        // If the variable is basic, assertions may have already happened and
        // updates may have occured before setting this variable up.

        // This can go away if the tableau creation is done at preregister
        // time instead of register
        let safeAssignment = self.d_linEq.computeRowValue(x, true);
        let assignment = self.d_linEq.computeRowValue(x, false);
        self.d_partialModel
            .setAssignment_safe(x, &safeAssignment, &assignment);
    }

    fn mkIntegerEqualityFromAssignment(&self, v: ArithVar) -> Comparison {
        let nm = self.base.nodeManager();
        let beta = self.d_partialModel.getAssignment(v, None).clone();

        Assert!(beta.isIntegral());
        let betaAsPolynomial = Polynomial::mkPolynomial(&Constant::mkConstant_rat(
            &nm,
            &Rational::from(&beta.floor()),
        ));

        let var = self.d_partialModel.asNode(v);
        let varAsPolynomial = Polynomial::parsePolynomial(&TNode::from(&var));
        Comparison::mkComparison(&nm, Kind::EQUAL, &varAsPolynomial, &betaAsPolynomial)
    }

    /// Sets up a speculative push, adds the equalities of the integer
    /// variables at their bounds to the DIO solver, and asks it for a cut.
    fn dioCutting(&self) -> TrustNode {
        let _speculativePush = ScopedPush::new(&self.base.context());
        // DO NOT TOUCH THE OUTPUTSTREAM

        for v in self.var_begin() {
            if self.isInteger(v)
                && (self.d_partialModel.cmpAssignmentUpperBound(v) == 0
                    || self.d_partialModel.cmpAssignmentLowerBound(v) == 0)
                && !self.d_partialModel.boundsAreEqual(v)
            {
                // If the bounds are equal this is already in the dioSolver
                // Add v = dr as a speculation.
                let eq = self.mkIntegerEqualityFromAssignment(v);
                Assert!(!eq.isBoolean());
                self.d_diosolver.pushInputConstraint(&eq, eq.getNode());
                // It does not matter what the explanation of eq is.
                // It cannot be used in a conflict
            }
        }

        let plane = self.d_diosolver.processEquationsForCut();
        if plane.isZero() {
            return TrustNode::null();
        }
        let nm = self.base.nodeManager();
        let p = plane.getPolynomial();
        let c = Polynomial::mkPolynomial(
            &(&plane.getConstant() * &Constant::mkConstant_rat(&nm, &Rational::from(-1))),
        );
        let gcd = p.gcd();
        Assert!(p.isIntegral());
        Assert!(c.isIntegral());
        Assert!(gcd > 1);
        Assert!(!gcd.divides(&c.asConstant().getNumerator()));
        let leq = Comparison::mkComparison(&nm, Kind::LEQ, &p, &c);
        let geq = Comparison::mkComparison(&nm, Kind::GEQ, &p, &c);
        let lemma = nm.mkNode(Kind::OR, (leq.getNode(), geq.getNode()));
        let rewrittenLemma = self.base.rewrite(&TNode::from(&lemma));
        if self.proofsEnabled() {
            let pnm = self.pnm();
            let gt = nm.mkNode(Kind::GT, (p.getNode(), c.getNode()));
            let lt = nm.mkNode(Kind::LT, (p.getNode(), c.getNode()));

            let pfNotLeq = pnm.mkAssume(&leq.getNode().negate());
            let pfGt = ensurePredTransform(pnm, &pfNotLeq, &gt).expect("a proof of the cut");
            let pfNotGeq = pnm.mkAssume(&geq.getNode().negate());
            let pfLt = ensurePredTransform(pnm, &pfNotGeq, &lt).expect("a proof of the cut");
            let args: Vec<Pf> = vec![pfGt, pfLt];
            let coeffs: Vec<Node> = vec![
                nm.mkConstReal(&Rational::from(-1)),
                nm.mkConstReal(&Rational::from(1)),
            ];
            let coeffsUse = getMacroSumUbCoeff(&nm, &args, &coeffs);
            let pfSum = pnm
                .mkNode(
                    ProofRule::MACRO_ARITH_SCALE_SUM_UB,
                    &args,
                    &coeffsUse,
                    &Node::null(),
                )
                .expect("a proof of the cut");
            let falsen = nm.mkConst(&false);
            let pfBot = ensurePredTransform(pnm, &pfSum, &falsen).expect("a proof of the cut");
            let mut assumptions: Vec<Node> = vec![leq.getNode().negate(), geq.getNode().negate()];
            let pfNotAndNot = pnm
                .mkScope(&pfBot, &mut assumptions, true, false, &Node::null())
                .expect("a proof of the cut");
            let pfOr = pnm
                .mkNode(ProofRule::NOT_AND, &[pfNotAndNot], &[], &Node::null())
                .expect("a proof of the cut");
            let pfRewritten =
                ensurePredTransform(pnm, &pfOr, &rewrittenLemma).expect("a proof of the cut");
            self.pfGen()
                .mkTrustNode(&rewrittenLemma, Some(&pfRewritten), false)
        } else {
            TrustNode::mkTrustLemma(&rewrittenLemma, None)
        }
    }

    /// Returns a conflict from the DIO solver over the integer variables
    /// that are known to equal a constant, or null.
    fn callDioSolver(&self) -> Node {
        let nm = self.base.nodeManager();
        while !self.d_constantIntegerVariables.empty() {
            let v = *self.d_constantIntegerVariables.front();
            self.d_constantIntegerVariables.pop();

            Assert!(self.isInteger(v));
            Assert!(self.d_partialModel.boundsAreEqual(v));

            let lb = self.d_partialModel.getLowerBoundConstraint(v);
            let ub = self.d_partialModel.getUpperBoundConstraint(v);

            let orig = if lb.get().isEquality() {
                Constraint::externalExplainByAssertions_vec(&nm, &vec![lb])
            } else if ub.get().isEquality() {
                Constraint::externalExplainByAssertions_vec(&nm, &vec![ub])
            } else {
                Constraint::externalExplainByAssertions_pair(&nm, &ub, &lb)
            };

            Assert!(self.d_partialModel.assignmentIsConsistent(v));

            let eq = self.mkIntegerEqualityFromAssignment(v);

            if eq.isBoolean() {
                // This can only be a conflict
                Assert!(!*eq.getNode().getConst::<bool>());

                // This should be handled by the normal form earlier in the
                // case of equality
                Assert!(orig.getKind() != Kind::EQUAL);
                return orig;
            } else {
                self.d_diosolver.pushInputConstraint(&eq, &orig);
            }
        }

        self.d_diosolver.processEquationsForConflict()
    }

    /// Returns the constraint of the fact assertion, which it asserts to the
    /// theory, or NullConstraint if there is nothing more to do with it.
    fn constraintFromFactQueue(&self, assertion: &TNode) -> ConstraintP {
        let simpleKind = Comparison::comparisonKind(assertion);
        let mut constraint = self.d_constraintDatabase.lookup(assertion);
        if constraint == NullConstraint {
            Assert!(simpleKind == Kind::EQUAL || simpleKind == Kind::DISTINCT);
            let isDistinct = simpleKind == Kind::DISTINCT;
            let eq = if simpleKind == Kind::DISTINCT {
                Node::from(&assertion[0])
            } else {
                Node::from(assertion)
            };
            Assert!(!self.isSetup(&eq));
            // Note that the rewritten form of an equality is a Boolean
            // constant whenever it is equivalent to one, even though the
            // rewriter does not otherwise normalize equalities, see
            // rewriter::normalizeEquality. Hence it suffices to consider the
            // rewritten form here; setupAtom below computes the normal form
            // that determines the constraint.
            let reEq = self.base.rewrite(&TNode::from(&eq));
            if reEq.getKind() == Kind::CONST_BOOLEAN {
                if *reEq.getConst::<bool>() == isDistinct {
                    // if is (not true), or false
                    Assert!(
                        (*reEq.getConst::<bool>() && isDistinct)
                            || (!*reEq.getConst::<bool>() && !isDistinct)
                    );
                    if self.proofsEnabled() {
                        let pnm = self.pnm();
                        let assume = pnm.mkAssume(&Node::from(assertion));
                        let mut assumptions: Vec<Node> = vec![Node::from(assertion)];
                        let fn_ = self.base.nodeManager().mkConst(&false);
                        let pfb = ensurePredTransform(pnm, &assume, &fn_);
                        let pf = pfb.and_then(|pfb| {
                            pnm.mkScope(&pfb, &mut assumptions, true, false, &Node::null())
                        });
                        self.raiseBlackBoxConflict(&Node::from(assertion), pf);
                    } else {
                        self.raiseBlackBoxConflict(&Node::from(assertion), None);
                    }
                }
                return NullConstraint;
            }
            Assert!(reEq.getKind() != Kind::CONST_BOOLEAN);
            if !self.isSetup(&reEq) {
                self.setupAtom(&TNode::from(&reEq));
            }
            let reAssertion = if isDistinct { reEq.notNode() } else { reEq };
            constraint = self.d_constraintDatabase.lookup(&TNode::from(&reAssertion));

            if *assertion != reAssertion {
                Assert!(constraint != NullConstraint);
                self.d_assertionsThatDoNotMatchTheirLiterals
                    .insert(&Node::from(assertion), &constraint);
            }
        }

        Assert!(constraint != NullConstraint);
        let c = constraint.get();

        if c.assertedToTheTheory() {
            // Do nothing
            return NullConstraint;
        }
        Assert!(!c.assertedToTheTheory());
        let inConflict = c.negationHasProof();
        c.setAssertedToTheTheory(assertion, inConflict);

        if !c.hasProof() {
            c.setAssumption(inConflict);
        }

        if inConflict {
            let negation = c.getNegation();
            self.raiseConflict(&negation, InferenceId::ARITH_CONF_FACT_QUEUE);
            NullConstraint
        } else {
            constraint
        }
    }

    /// Asserts the constraint to the bounds of its variable, tightening a
    /// strict bound of an integer variable first. Returns true if this
    /// raised a conflict.
    fn assertionCases(&self, constraint: &ConstraintP) -> bool {
        let c = constraint.get();
        Assert!(c.hasProof());
        Assert!(!c.negationHasProof());

        let x_i = c.getVariable();

        match c.getType() {
            ConstraintType::UpperBound => {
                if self.isInteger(x_i) && c.isStrictUpperBound() {
                    let floorConstraint = c.getFloor();
                    if !floorConstraint.get().isTrue() {
                        let inConflict = floorConstraint.get().negationHasProof();
                        floorConstraint
                            .get()
                            .impliedByIntTighten(constraint, inConflict);
                        floorConstraint.get().tryToPropagate();
                        if inConflict {
                            self.raiseConflict(&floorConstraint, InferenceId::ARITH_TIGHTEN_FLOOR);
                            return true;
                        }
                    }
                    self.AssertUpper(&floorConstraint)
                } else {
                    self.AssertUpper(constraint)
                }
            }
            ConstraintType::LowerBound => {
                if self.isInteger(x_i) && c.isStrictLowerBound() {
                    let ceilingConstraint = c.getCeiling();
                    if !ceilingConstraint.get().isTrue() {
                        let inConflict = ceilingConstraint.get().negationHasProof();
                        ceilingConstraint
                            .get()
                            .impliedByIntTighten(constraint, inConflict);
                        ceilingConstraint.get().tryToPropagate();
                        if inConflict {
                            self.raiseConflict(&ceilingConstraint, InferenceId::ARITH_TIGHTEN_CEIL);
                            return true;
                        }
                    }
                    self.AssertLower(&ceilingConstraint)
                } else {
                    self.AssertLower(constraint)
                }
            }
            ConstraintType::Equality => self.AssertEquality(constraint),
            ConstraintType::Disequality => self.AssertDisequality(constraint),
        }
    }

    /// Looks for through the variables starting at d_nextIntegerCheckVar
    /// for the first integer variable that is between its upper and lower
    /// bounds that has a non-integer assignment.
    ///
    /// If assumeBounds is true, skip the check that the variable is in
    /// bounds.
    ///
    /// If there is no such variable, returns ARITHVAR_SENTINEL;
    fn nextIntegerViolation(&self, assumeBounds: bool) -> ArithVar {
        let numVars = self.d_partialModel.getNumberOfVariables();
        let mut v = self.d_nextIntegerCheckVar.get();
        if numVars > 0 && v < numVars && self.d_preregisteredNodes.size() < numVars as usize {
            // d_nextIntegerCheckVar is the first variable in round-robin
            // order, which we check first, since it is often still the
            // violating variable
            if self.isIntegerInput(v)
                && !self.d_partialModel.integralAssignment(v)
                && (assumeBounds || self.d_partialModel.assignmentIsConsistent(v))
            {
                return v;
            }
            // Only variables whose node is preregistered in the current
            // context are integer inputs, see isIntegerInput. We consider them
            // via the set of preregistered nodes if it is smaller than the set
            // of all variables, which is typically the case in incremental
            // mode, since variables of previous queries are kept. Among the
            // violating variables, we return the first one in round-robin
            // order starting at d_nextIntegerCheckVar, as the scan over all
            // variables below does.
            let mut best = ARITHVAR_SENTINEL;
            let mut bestDist = numVars;
            for n in self.d_preregisteredNodes.key_begin().iter() {
                let n = TNode::from(n);
                if !self.d_partialModel.hasArithVar(&n) {
                    continue;
                }
                let x = self.d_partialModel.asArithVar(&n);
                if self.d_partialModel.isIntegerInput(x)
                    && !self.d_partialModel.integralAssignment(x)
                    && (assumeBounds || self.d_partialModel.assignmentIsConsistent(x))
                {
                    let dist = if x >= v { x - v } else { x + numVars - v };
                    if dist < bestDist {
                        best = x;
                        bestDist = dist;
                    }
                }
            }
            return best;
        }
        if numVars > 0 {
            let rrEnd = self.d_nextIntegerCheckVar.get();
            loop {
                if self.isIntegerInput(v)
                    && !self.d_partialModel.integralAssignment(v)
                    && (assumeBounds || self.d_partialModel.assignmentIsConsistent(v))
                {
                    return v;
                }
                v = if 1 + v == numVars { 0 } else { 1 + v };
                if v == rrEnd {
                    break;
                }
            }
        }
        ARITHVAR_SENTINEL
    }

    /// Checks the set of integer variables I to see if each variable
    /// in I has an integer assignment.
    fn hasIntegerModel(&self) -> bool {
        let next = self.nextIntegerViolation(true);
        if next != ARITHVAR_SENTINEL {
            self.d_nextIntegerCheckVar.set(next);
            false
        } else {
            true
        }
    }

    /// Outputs conflicts to the output channel.
    fn outputConflicts(&self) {
        Assert!(self.anyConflict());
        if !self.conflictQueueEmpty() {
            Assert!(!self.d_conflicts.empty());
            for i in 0..self.d_conflicts.size() {
                let (confConstraint, id) = self.d_conflicts.index(i).clone();
                Assert!(confConstraint.get().inConflict());

                let trustedConflict = confConstraint.get().externalExplainConflict();
                let conflict = trustedConflict.getNode();

                if self.isProofEnabled() {
                    self.outputTrustedConflict(&trustedConflict, id);
                } else {
                    self.outputConflict(&TNode::from(&conflict), id);
                }
            }
        }
        if !self.d_blackBoxConflict.get().isNull() {
            let bb = self.d_blackBoxConflict.get().clone();
            let confPf = self.d_blackBoxConflictPf.get().clone();
            match confPf {
                Some(confPf) if self.isProofEnabled() => {
                    self.outputTrustedConflict(
                        &self.pfGen().mkTrustNode(&bb, Some(&confPf), true),
                        InferenceId::ARITH_BLACK_BOX,
                    );
                }
                _ => {
                    self.outputConflict(&TNode::from(&bb), InferenceId::ARITH_BLACK_BOX);
                }
            }
        }
    }

    fn isLeaf(&self, x: &TNode) -> bool {
        x.getNumChildren() == 0
            || <dyn Theory>::theoryOf_node(
                x,
                Some(self.base.options().borrow().theory().theoryOfMode),
                None,
            ) != THEORY_ARITH
    }

    fn theoryOf(&self, x: &TNode) -> TheoryId {
        <dyn Theory>::theoryOf_node(x, None, None)
    }

    fn outputTrustedLemma(&self, lemma: &TrustNode, id: InferenceId) -> bool {
        self.d_containing.get().outputTrustedLemma(lemma, id)
    }

    fn outputLemma(&self, lem: &TNode, id: InferenceId) -> bool {
        let tlem = TrustNode::mkTrustLemma(&Node::from(lem), None);
        self.outputTrustedLemma(&tlem, id)
    }

    fn outputTrustedConflict(&self, conf: &TrustNode, id: InferenceId) {
        self.d_containing.get().outputTrustedConflict(conf, id);
    }

    fn outputConflict(&self, lit: &TNode, id: InferenceId) {
        let tlit = TrustNode::mkTrustConflict(&Node::from(lit), None);
        self.outputTrustedConflict(&tlit, id);
    }

    fn outputPropagate(&self, lit: &TNode) {
        // call the propagate lit method of the
        self.d_containing.get().outputPropagate(lit);
    }

    fn outputRestart(&self) {
        let nm = self.base.nodeManager();
        let restartVar = NodeManager::mkDummySkolem("restartVar", &nm.booleanType(), None);
        self.outputLemma(&TNode::from(&restartVar), InferenceId::ARITH_DEMAND_RESTART);
    }

    /// Select the simplex procedure: in safe mode, the dual simplex (see
    /// the header).
    fn selectSimplex(&self, pass1: bool) -> &DualSimplexDecisionProcedure {
        Assert!(pass1);
        &self.d_dualSimplex
    }

    /// Solves the relaxation with the simplex procedure if its status is
    /// still unknown. Returns true if this emitted a lemma.
    fn solveRelaxationOrPanic(&self, effortLevel: Effort) -> bool {
        // if at this point the linear relaxation is still unknown,
        //  attempt to branch an integer variable as a last ditch effort on
        //  full check
        if self.d_qflraStatus.get() == Status::UNKNOWN {
            self.d_qflraStatus
                .set(self.selectSimplex(true).findModel(false));
        }

        // eikon: cvc5 then branches on an integer variable if the status is
        // still unknown at full effort. It never is: at full effort,
        // solveRealRelaxation asked the dual simplex for an exact result,
        // which is SAT or UNSAT (see the header).
        Assert!(
            !(<dyn Theory>::fullEffort(effortLevel) && self.d_qflraStatus.get() == Status::UNKNOWN)
        );
        false
    }

    /// Solves the relaxation, which sets d_qflraStatus. Returns true if
    /// this emitted a conflict or a split.
    fn solveRealRelaxation(&self, effortLevel: Effort) -> bool {
        let _codeTimer0 = CodeTimer::new(&self.d_statistics.d_solveRealRelaxTimer, None);
        Assert!(self.d_qflraStatus.get() != Status::SAT);

        self.d_partialModel.stopQueueingBoundCounts();
        let utcb = UpdateTrackingCallback::new(&Rc::downgrade(&self.d_linEq));
        self.d_partialModel.processBoundsQueue(&utcb);
        self.d_linEq.startTrackingBoundCounts();

        // eikon: --restrict-pivots is expert, and true.
        let noPivotLimit = <dyn Theory>::fullEffort(effortLevel);

        let simplex = self.selectSimplex(true);

        // eikon: cvc5 also uses the approximate simplex with --use-approx,
        // an expert option (see the header).
        let noPivotLimitPass1 = noPivotLimit;
        self.d_qflraStatus.set(simplex.findModel(noPivotLimitPass1));

        let emmittedConflictOrSplit = self.solveRelaxationOrPanic(effortLevel);

        // TODO Save zeroes with no conflicts
        self.d_linEq.stopTrackingBoundCounts();
        self.d_partialModel.startQueueingBoundCounts();

        emmittedConflictOrSplit
    }

    //--------------------------------- standard check
    /// Pre-check, called before the fact queue of the theory is processed.
    pub fn preCheck(&self, newFacts: bool) -> bool {
        Assert!(self.d_currentPropagationList.borrow().is_empty());
        self.d_newFacts.set(newFacts);
        // If d_previousStatus == SAT, then reverts on conflicts are safe
        // Otherwise, they are not and must be committed.
        self.d_previousStatus.set(self.d_qflraStatus.get());
        if self.d_newFacts.get() {
            self.d_qflraStatus.set(Status::UNKNOWN);
            self.d_hasDoneWorkSinceCut.set(true);
        }
        false
    }

    /// Pre-notify fact.
    pub fn preNotifyFact(&self, fact: &TNode) {
        let curr = self.constraintFromFactQueue(fact);
        if curr != NullConstraint {
            let res = self.assertionCases(&curr);
            Assert!(!res || self.anyConflict());
        }
    }

    /// Post-check, called after the fact queue of the theory is processed.
    /// Returns true if a conflict or lemma was emitted.
    pub fn postCheck(&self, effortLevel: Effort) -> bool {
        if !self.anyConflict() {
            while !self.d_learnedBounds.empty() {
                // we may attempt some constraints twice.  this is okay!
                let curr = self.d_learnedBounds.front().clone();
                self.d_learnedBounds.pop();

                let res = self.assertionCases(&curr);
                Assert!(!res || self.anyConflict());

                if self.anyConflict() {
                    break;
                }
            }
        }

        if self.anyConflict() {
            self.d_qflraStatus.set(Status::UNSAT);
            // eikon: cvc5 reverts the model instead with
            // --revert-arith-models-on-unsat, an expert option.
            self.d_statistics.d_commitsOnConflicts.inc();
            self.d_partialModel.commitAssignmentChanges();
            self.revertOutOfConflict();
            self.outputConflicts();
            return true;
        }

        let mut emmittedConflictOrSplit = false;
        Assert!(self.d_conflicts.empty());

        let useSimplex = self.d_qflraStatus.get() != Status::SAT;
        if useSimplex {
            emmittedConflictOrSplit = self.solveRealRelaxation(effortLevel);
        }

        // eikon: cvc5 then solves for an integer model with the approximate
        // simplex, which attemptSolveInteger allows only with --use-approx
        // (see the header).

        // eikon: the pivot histograms are filled only with
        // --arith-collect-pivots, an expert option.
        match self.d_qflraStatus.get() {
            Status::SAT => {
                if self.d_newFacts.get() {
                    self.d_statistics.d_nontrivialSatChecks.inc();
                }

                self.d_partialModel.commitAssignmentChanges();
                self.d_unknownsInARow.set(0);
            }
            Status::UNKNOWN => {
                self.d_unknownsInARow.set(self.d_unknownsInARow.get() + 1);
                self.d_statistics.d_unknownChecks.inc();
                Assert!(!<dyn Theory>::fullEffort(effortLevel));
                self.d_partialModel.commitAssignmentChanges();
                self.d_statistics
                    .d_maxUnknownsInARow
                    .maxAssign(self.d_unknownsInARow.get() as i64);
            }
            Status::UNSAT => {
                self.d_unknownsInARow.set(0);

                self.d_statistics.d_commitsOnConflicts.inc();

                self.d_partialModel.commitAssignmentChanges();
                self.revertOutOfConflict();

                self.outputConflicts();
                emmittedConflictOrSplit = true;
            }
            _ => Unimplemented!(),
        }

        self.d_statistics
            .d_avgUnknownsInARow
            .add(self.d_unknownsInARow.get() as f64);

        let nPivots = self.d_dualSimplex.getPivots();
        for _ in 0..nPivots {
            self.d_containing
                .get()
                .spendResource(Resource::ArithPivotStep);
        }

        // This should be fine if sat or unknown
        // eikon: cvc5 also requires --arith-prop to be unate or both, an
        // expert option whose default is both.
        if !emmittedConflictOrSplit {
            let _codeTimer0 = CodeTimer::new(&self.d_statistics.d_newPropTime, None);
            Assert!(self.d_qflraStatus.get() != Status::UNSAT);

            while !self.d_currentPropagationList.borrow().is_empty() && !self.anyConflict() {
                let pop = || {
                    self.d_currentPropagationList
                        .borrow_mut()
                        .pop_front()
                        .expect("a constraint to propagate")
                };
                let curr = pop();

                let t = curr.get().getType();
                Assert!(
                    t != ConstraintType::Disequality,
                    "Disequalities are not allowed in d_currentPropagation"
                );

                match t {
                    ConstraintType::LowerBound => {
                        let prev = pop();
                        self.d_constraintDatabase.unatePropLowerBound(&curr, &prev);
                    }
                    ConstraintType::UpperBound => {
                        let prev = pop();
                        self.d_constraintDatabase.unatePropUpperBound(&curr, &prev);
                    }
                    ConstraintType::Equality => {
                        let prevLB = pop();
                        let prevUB = pop();
                        self.d_constraintDatabase
                            .unatePropEquality(&curr, &prevLB, &prevUB);
                    }
                    ConstraintType::Disequality => Unhandled!("{t:?}"),
                }
            }

            if self.anyConflict() {
                self.revertOutOfConflict();
                self.d_qflraStatus.set(Status::UNSAT);
                self.outputConflicts();
                emmittedConflictOrSplit = true;
            }
        } else {
            let _codeTimer1 = CodeTimer::new(&self.d_statistics.d_newPropTime, None);
            self.d_currentPropagationList.borrow_mut().clear();
        }
        Assert!(self.d_currentPropagationList.borrow().is_empty());

        if !emmittedConflictOrSplit && <dyn Theory>::fullEffort(effortLevel) {
            emmittedConflictOrSplit = self.splitDisequalities();
        }

        if !emmittedConflictOrSplit
            && <dyn Theory>::fullEffort(effortLevel)
            && !self.hasIntegerModel()
        {
            // eikon: --dio-solver is expert, and true.
            if !emmittedConflictOrSplit {
                let possibleConflict = self.callDioSolver();
                if possibleConflict != Node::null() {
                    self.revertOutOfConflict();
                    // TODO (project #37): justify (proofs in the DIO solver)
                    let mut pf: Option<Pf> = None;
                    if self.isProofEnabled() {
                        let npc = possibleConflict.notNode();
                        let arc = ArithProofRCons::new(&self.base.env(), TrustId::ARITH_DIO_LEMMA);
                        pf = arc.getProofFor(&npc);
                    }
                    self.raiseBlackBoxConflict(&possibleConflict, pf);
                    self.outputConflicts();
                    emmittedConflictOrSplit = true;
                }
            }

            if !emmittedConflictOrSplit
                && self.d_hasDoneWorkSinceCut.get()
                && self.getDioCuttingResource()
            {
                let possibleLemma = self.dioCutting();
                if !possibleLemma.isNull() {
                    self.d_hasDoneWorkSinceCut.set(false);
                    let cutCount = *self.d_cutCount.get();
                    self.d_cutCount.set(&(cutCount + 1));
                    if self.outputTrustedLemma(&possibleLemma, InferenceId::ARITH_DIO_CUT) {
                        emmittedConflictOrSplit = true;
                    }
                }
            }

            if !emmittedConflictOrSplit {
                // This loop tries the lemmas returned by roundRobinBranch
                // until either one of them is successfully sent on the output
                // channel, or until the next lemma suggested by this method
                // has already been tried in this call. We cache the lemmas
                // tried using the set lemmas below. We know this loop
                // terminates since there are only finitely many lemmas
                // returned by roundRobinBranch.
                let mut lemmas: HashSet<Node> = HashSet::new();
                loop {
                    let mut tryNew = false;
                    let possibleLemmas = self.roundRobinBranch();
                    // this is non-empty since we know !hasIntegerModel()
                    Assert!(!possibleLemmas.is_empty());
                    self.d_statistics.d_externalBranchAndBounds.inc();
                    let cutCount = *self.d_cutCount.get();
                    self.d_cutCount.set(&(cutCount + 1));
                    for possibleLemma in &possibleLemmas {
                        let lem = possibleLemma.getProven();
                        if lemmas.contains(&lem) {
                            continue;
                        }
                        lemmas.insert(lem);
                        tryNew = true;
                        if self.outputTrustedLemma(possibleLemma, InferenceId::ARITH_BB_LEMMA) {
                            emmittedConflictOrSplit = true;
                        }
                    }
                    if !emmittedConflictOrSplit {
                        // increment the next variable we are looking at
                        let numVars = self.d_partialModel.getNumberOfVariables();
                        Assert!(numVars > 0);
                        self.d_nextIntegerCheckVar
                            .set(self.d_nextIntegerCheckVar.get() + 1);
                        if self.d_nextIntegerCheckVar.get() == numVars {
                            self.d_nextIntegerCheckVar.set(0);
                        }
                    }
                    if !(!emmittedConflictOrSplit && tryNew) {
                        break;
                    }
                }
            }

            // eikon: --maxCutsInContext is expert, so its value is its default.
            if 65535 <= *self.d_cutCount.get() {
                // eikon: cvc5 first outputs the DIO solver's decomposition
                // lemmas, which it makes only with --dio-decomps, an expert
                // option (dio_solver.rs).
                self.outputRestart();
            }
        } // if !emmittedConflictOrSplit && fullEffort(effortLevel) &&
        // !hasIntegerModel()

        emmittedConflictOrSplit
    }

    /// Found non-linear? This returns true if this solver ever encountered
    /// any non-linear terms that were unhandled.
    pub fn foundNonlinear(&self) -> bool {
        self.d_foundNl.get()
    }

    /// Returns the lemmas that branch on the value of the integer variable
    /// x.
    fn branchIntegerVariable(&self, x: ArithVar) -> Vec<TrustNode> {
        let r = {
            let d = self.d_partialModel.getAssignment(x, None);
            Assert!(!d.isIntegral());
            let r = d.getNoninfinitesimalPart().clone();
            let i = d.getInfinitesimalPart();
            Assert!(!(r.getDenominator() == 1 && i.getNumerator() == 0));
            r
        };
        let var = self.d_partialModel.asNode(x);
        let lems = self
            .d_bab
            .get()
            .branchIntegerVariable(&TNode::from(&var), &r);
        Assert!(!lems.is_empty());
        lems
    }

    /// Returns the branches on the next integer variable with a
    /// non-integral assignment, if any.
    fn roundRobinBranch(&self) -> Vec<TrustNode> {
        if self.hasIntegerModel() {
            Vec::new()
        } else {
            let v = self.d_nextIntegerCheckVar.get();

            Assert!(self.isInteger(v));
            Assert!(!self.isAuxiliaryVariable(v));
            self.branchIntegerVariable(v)
        }
    }

    /// Splits the disequalities in d_diseqQueue that are violated using
    /// lemmas on demand. returns true if any lemmas were added.
    fn splitDisequalities(&self) -> bool {
        let mut splitSomething = false;

        let mut save: Vec<ConstraintP> = Vec::new();

        while !self.d_diseqQueue.empty() {
            let front = self.d_diseqQueue.front().clone();
            self.d_diseqQueue.pop();

            let f = front.get();
            if !f.isSplit() {
                let lhsVar = f.getVariable();

                let rhsValue = f.getValue().clone();
                let equal = *self.d_partialModel.getAssignment(lhsVar, None) == rhsValue;
                if equal {
                    let lemma = f.split();
                    self.d_statistics.d_statDisequalitySplits.inc();

                    self.outputTrustedLemma(&lemma, InferenceId::ARITH_SPLIT_DEQ);
                    splitSomething = true;
                } else if self
                    .d_partialModel
                    .strictlyLessThanLowerBound(lhsVar, &rhsValue)
                    || self
                        .d_partialModel
                        .strictlyGreaterThanUpperBound(lhsVar, &rhsValue)
                {
                    // eikon: cvc5 traces each of these two cases.
                } else {
                    save.push(front.clone());
                }
            }
        }
        for c in &save {
            self.d_diseqQueue.push(c);
        }
        splitSomething
    }

    /// Explain propagated literal n.
    pub fn explain(&self, n: &TNode) -> TrustNode {
        let mut c = self.d_constraintDatabase.lookup(n);
        let mut exp = TrustNode::null();
        // explanations that involve the congruence manager are handled in
        // the main theory class.
        Assert!(!self.d_congruenceManager.canExplain(n));
        if c != NullConstraint {
            Assert!(!c.get().isAssumption());
            exp = c.get().externalExplainForPropagation(n);
        } else if self
            .d_assertionsThatDoNotMatchTheirLiterals
            .contains(&Node::from(n))
        {
            c = self
                .d_assertionsThatDoNotMatchTheirLiterals
                .index(&Node::from(n))
                .clone();
            if !c.get().isAssumption() {
                exp = c.get().externalExplainForPropagation(n);
            }
        } else {
            Assert!(*self.d_cmEnabled.get());
            Assert!(self.d_congruenceManager.canExplain(n));
            exp = self.d_congruenceManager.explain(n);
        }
        exp
    }

    pub fn propagate(&self) {
        // This uses model values for safety. Disable for now.
        // eikon: cvc5 also requires --arith-prop to be bound inference or
        // both, whose default is both, and uses the old propagation without
        // --arith-new-prop, which is on by default; both are expert options.
        if self.d_qflraStatus.get() == Status::SAT && self.hasAnyUpdates() {
            self.propagateCandidatesNew();
        } else {
            self.clearUpdates();
        }

        while self.d_constraintDatabase.hasMorePropagations() {
            let c = self.d_constraintDatabase.nextPropagation();

            Assert!(
                !c.get().negationHasProof(),
                "A constraint has been propagated on the constraint propagation queue, but the negation has been set to true.  Contact Tim now!"
            );

            if !c.get().assertedToTheTheory() {
                let literal = c.get().getLiteral();

                self.outputPropagate(&TNode::from(&literal));
            }
        }

        while self.d_congruenceManager.hasMorePropagations() {
            let toProp = self.d_congruenceManager.getNextPropagation();

            // Currently if the flag is set this came from an equality detected
            // by the equality engine in the the difference manager.
            let normalized = self.base.rewrite(&TNode::from(&toProp));

            let constraint = self.d_constraintDatabase.lookup(&TNode::from(&normalized));
            if constraint == NullConstraint {
                self.outputPropagate(&TNode::from(&toProp));
            } else if constraint.get().negationHasProof() {
                // The congruence manager can prove: antecedents => toProp,
                // ergo. antecedents ^ ~toProp is a conflict.
                let nm = self.base.nodeManager();
                let exp = self.d_congruenceManager.explain(&TNode::from(&toProp));
                let notNormalized = normalized.negate();
                let mut ants: Vec<Node> = Vec::new();
                for a in &exp.getNode() {
                    ants.push(Node::from(a));
                }
                ants.push(notNormalized.clone());
                let lp = nm.mkAnd(&ants);
                if self.proofsEnabled() {
                    let pnm = self.pnm();
                    // Assume all of antecedents and ~toProp (rewritten)
                    let pfAntList: Vec<Pf> = ants.iter().map(|a| pnm.mkAssume(a)).collect();
                    let pfAnt = if pfAntList.len() > 1 {
                        pnm.mkNode(ProofRule::AND_INTRO, &pfAntList, &[], &Node::null())
                            .expect("a proof of the antecedents")
                    } else {
                        pfAntList[0].clone()
                    };
                    // Use modus ponens to get toProp (un rewritten)
                    let pfExp = exp
                        .getGenerator()
                        .and_then(|g| g.getProofFor(&exp.getProven()))
                        .expect("a proof of the explanation");
                    let pfConc = pnm
                        .mkNode(ProofRule::MODUS_PONENS, &[pfAnt, pfExp], &[], &Node::null())
                        .expect("a proof of the propagation");
                    // prove toProp (rewritten)
                    let pfConcRewritten = ensurePredTransform(pnm, &pfConc, &normalized)
                        .expect("a proof of the propagation");
                    let pfNotNormalized = pnm.mkAssume(&notNormalized);
                    // prove bottom from toProp and ~toProp
                    let pfBot = if normalized.getKind() == Kind::NOT {
                        pnm.mkNode(
                            ProofRule::CONTRA,
                            &[pfNotNormalized, pfConcRewritten],
                            &[],
                            &Node::null(),
                        )
                    } else {
                        pnm.mkNode(
                            ProofRule::CONTRA,
                            &[pfConcRewritten, pfNotNormalized],
                            &[],
                            &Node::null(),
                        )
                    }
                    .expect("a proof of the conflict");
                    // close scope
                    let pfNotAnd = pnm.mkScope(&pfBot, &mut ants, true, false, &Node::null());
                    self.raiseBlackBoxConflict(&lp, pfNotAnd);
                } else {
                    self.raiseBlackBoxConflict(&lp, None);
                }
                self.outputConflicts();
                return;
            } else {
                self.outputPropagate(&TNode::from(&toProp));
            }
        }
    }

    /// Returns the value of term in the model, with delta, or throws a
    /// ModelException or a DeltaRationalException.
    fn getDeltaValue(&self, term: &TNode) -> DeltaRational {
        AlwaysAssert!(self.d_qflraStatus.get() != Status::UNKNOWN);

        if self.d_partialModel.hasArithVar(term) {
            let var = self.d_partialModel.asArithVar(term);
            return self.d_partialModel.getAssignment(var, None).clone();
        }

        let kind = term.getKind();
        match kind {
            Kind::CONST_RATIONAL | Kind::CONST_INTEGER => {
                DeltaRational::from(term.getConst::<Rational>().clone())
            }

            Kind::ADD => {
                // 2+ args
                let mut value = DeltaRational::from(Rational::from(0));
                for i in term {
                    value = &value + &self.getDeltaValue(i);
                }
                value
            }

            Kind::NONLINEAR_MULT | Kind::MULT => {
                // 2+ args
                Assert!(!self.isSetup(&Node::from(term)));
                let mut value = DeltaRational::from(Rational::from(1));
                for i in term {
                    value = &value * &self.getDeltaValue(i);
                }
                value
            }
            Kind::SUB => {
                // 2 args
                &self.getDeltaValue(&term[0]) - &self.getDeltaValue(&term[1])
            }
            Kind::NEG => {
                // 1 arg
                -&self.getDeltaValue(&term[0])
            }

            Kind::DIVISION => {
                // 2 args
                Assert!(!self.isSetup(&Node::from(term)));
                &self.getDeltaValue(&term[0]) / &self.getDeltaValue(&term[1])
            }
            Kind::DIVISION_TOTAL | Kind::INTS_DIVISION_TOTAL | Kind::INTS_MODULUS_TOTAL => {
                // 2 args
                Assert!(!self.isSetup(&Node::from(term)));
                let denominator = self.getDeltaValue(&term[1]);
                if denominator.isZero() {
                    return DeltaRational::new(&Rational::from(0), &Rational::from(0));
                }
                let numerator = self.getDeltaValue(&term[0]);
                if kind == Kind::DIVISION_TOTAL {
                    &numerator / &denominator
                } else if kind == Kind::INTS_DIVISION_TOTAL {
                    DeltaRational::from(Rational::from(
                        &numerator.euclidianDivideQuotient(&denominator),
                    ))
                } else {
                    Assert!(kind == Kind::INTS_MODULUS_TOTAL);
                    DeltaRational::from(Rational::from(
                        &numerator.euclidianDivideRemainder(&denominator),
                    ))
                }
            }

            _ => throw!(ModelException::new(term, "No model assignment.")),
        }
    }

    /// Returns a delta that keeps the order of the relevant values.
    pub fn deltaValueForTotalOrder(&self) -> Rational {
        let mut min = Rational::from(2);
        let mut relevantDeltaValues: BTreeSet<DeltaRational> = BTreeSet::new();
        let diseqs: Vec<ConstraintP> = self.d_diseqQueue.begin().map(|c| c.clone()).collect();
        for curr in &diseqs {
            let rhsValue = curr.get().getValue().clone();
            relevantDeltaValues.insert(rhsValue);
        }

        let state = self.d_state.get();
        let shared: Vec<Node> = state
            .shared_terms_begin()
            .map(|t| Node::from(&*t))
            .collect();
        for sharedCurr in &shared {
            let sharedCurr = if sharedCurr.getKind() == Kind::TO_REAL {
                Node::from(&sharedCurr[0])
            } else {
                sharedCurr.clone()
            };

            // ModelException is fatal as this point. Don't catch!
            // DeltaRationalException is fatal as this point. Don't catch!
            let val = self.getDeltaValue(&TNode::from(&sharedCurr));
            relevantDeltaValues.insert(val);
        }

        // If all relevant values have a zero infinitesimal part, every value
        // of delta preserves the order, see DeltaRational::seperatingDelta,
        // and the result is min / 2 = 1. We check this first since it is much
        // cheaper than sorting the values of all variables. This is the
        // common case for integer problems, and it matters in incremental
        // mode, where the variables of previous queries are kept.
        let mut allStandard = true;
        for dr in &relevantDeltaValues {
            if !dr.infinitesimalIsZero() {
                allStandard = false;
                break;
            }
        }
        // the partial model tracks whether a variable has a non-standard
        // assignment or bound, so that we do not have to check all variables
        // here
        allStandard = allStandard && !self.d_partialModel.hasNonStandardValues();
        #[cfg(feature = "assertions")]
        if allStandard {
            for v in self.var_begin() {
                Assert!(
                    self.d_partialModel
                        .getAssignment(v, None)
                        .infinitesimalIsZero()
                );
                Assert!(
                    !self.d_partialModel.hasLowerBound(v)
                        || self.d_partialModel.getLowerBound(v).infinitesimalIsZero()
                );
                Assert!(
                    !self.d_partialModel.hasUpperBound(v)
                        || self.d_partialModel.getUpperBound(v).infinitesimalIsZero()
                );
            }
        }
        if allStandard {
            Assert!(min == Rational::from(2));
            return &min / &Rational::from(2);
        }

        for v in self.var_begin() {
            let value = self.d_partialModel.getAssignment(v, None).clone();
            relevantDeltaValues.insert(value);
            if self.d_partialModel.hasLowerBound(v) {
                let lb = self.d_partialModel.getLowerBound(v);
                relevantDeltaValues.insert(lb);
            }
            if self.d_partialModel.hasUpperBound(v) {
                let ub = self.d_partialModel.getUpperBound(v);
                relevantDeltaValues.insert(ub);
            }
        }

        if relevantDeltaValues.len() >= 2 {
            let mut iter = relevantDeltaValues.iter();
            let mut prev = iter.next().unwrap();
            for curr in iter {
                Assert!(prev < curr);

                DeltaRational::seperatingDelta(&mut min, prev, curr);
                prev = curr;
            }
        }

        Assert!(min.sgn() > 0);
        &min / &Rational::from(2)
    }

    /// Collect model values. This is the main method for extracting
    /// information about how to construct the model. This method relies on
    /// the caller for processing the map, which is done so that other
    /// modules (e.g. the non-linear extension) can modify arithModel before
    /// it is sent to the model.
    ///
    /// @param termSet The set of relevant terms
    /// @param arithModel Mapping from terms (of int/real type) to their
    /// values. The caller should assert equalities to the model for each
    /// entry in this map.
    /// @param arithModelIllTyped Mapping from terms (of int type) to real
    /// values. This is used for catching cases where this solver mistakenly
    /// set an integer variable to a real.
    pub fn collectModelValues(
        &self,
        termSet: &BTreeSet<Node>,
        arithModel: &mut BTreeMap<Node, Node>,
        arithModelIllTyped: &mut BTreeMap<Node, Node>,
    ) {
        AlwaysAssert!(self.d_qflraStatus.get() == Status::SAT);

        // Delta lasts at least the duration of the function call
        let delta = self.d_partialModel.getDelta().clone();
        let state = self.d_state.get();
        let shared: HashSet<Node> = state
            .shared_terms_begin()
            .map(|t| Node::from(&*t))
            .collect();

        // TODO:
        // This is not very good for user push/pop....
        // Revisit when implementing push/pop
        // We consider the terms of termSet that have a variable, rather than
        // all variables, since in incremental mode the variables of previous
        // queries are kept, and most variables are not in termSet.
        for term in termSet {
            if !self.d_partialModel.hasArithVar(&TNode::from(term)) {
                continue;
            }
            let v = self.d_partialModel.asArithVar(&TNode::from(term));

            if !self.isAuxiliaryVariable(v) {
                Assert!(self.d_partialModel.asNode(v) == *term);
                let term = term.clone();
                if self.theoryOf(&TNode::from(&term)) == THEORY_ARITH || shared.contains(&term) {
                    let qmodel = self
                        .d_partialModel
                        .getAssignment(v, None)
                        .substituteDelta(&delta);

                    let qNode;
                    if !qmodel.isIntegral() {
                        // Note that the linear solver may generate
                        // non-integer values for integer variables in rare
                        // cases. We construct real in this case; this will
                        // be corrected in TheoryArith::sanityCheckIntegerModel.
                        qNode = self.base.nodeManager().mkConstReal(&qmodel);
                        if term.getType(None).isInteger() {
                            // in this case, we add to the ill-typed map
                            // instead of the main map
                            arithModelIllTyped.insert(term, qNode);
                            continue;
                        }
                    } else {
                        qNode = NodeManager::mkConstRealOrInt_type(&term.getType(None), &qmodel);
                    }
                    // Add to the map
                    arithModel.insert(term, qNode);
                }
            }
        }

        // Iterate over equivalence classes in LinearEqualityModule
        // const eq::EqualityEngine& ee = d_congruenceManager.getEqualityEngine();
        // m->assertEqualityEngine(&ee);
    }

    /// Notify restart.
    pub fn notifyRestart(&self) {
        let _codeTimer = CodeTimer::new(&self.d_statistics.d_restartTimer, None);
        // eikon: cvc5 also resets two counters that only the approximate
        // simplex reads (see the header).
    }

    /// Presolve.
    pub fn presolve(&self) {
        let _codeTimer = CodeTimer::new(&self.d_statistics.d_presolveTime, None);

        self.d_statistics
            .d_initialTableauSize
            .set(self.d_tableau.base.size() as i64);

        let mut lemmas: Vec<TrustNode> = Vec::new();
        if !self.base.options().borrow().base().incrementalSolving {
            // eikon: cvc5 chooses the unate lemmas with --unate-lemmas, an
            // expert option whose default is all of them.
            self.d_constraintDatabase
                .outputUnateInequalityLemmas(&mut lemmas);
            self.d_constraintDatabase
                .outputUnateEqualityLemmas(&mut lemmas);
        }

        for lem in &lemmas {
            self.outputTrustedLemma(lem, InferenceId::ARITH_UNATE);
        }
    }

    pub fn getEqualityStatus(&self, a: &TNode, b: &TNode) -> EqualityStatus {
        if self.d_qflraStatus.get() == Status::UNKNOWN {
            return EqualityStatus::EQUALITY_UNKNOWN;
        }
        match catch(|| self.getDeltaValue(a) == self.getDeltaValue(b)) {
            Ok(true) => EqualityStatus::EQUALITY_TRUE_IN_MODEL,
            Ok(false) => EqualityStatus::EQUALITY_FALSE_IN_MODEL,
            Err(t) if t.is::<DeltaRationalException>() || t.is::<ModelException>() => {
                EqualityStatus::EQUALITY_UNKNOWN
            }
            Err(t) => rethrow(t),
        }
    }

    fn propagateCandidatesNew(&self) {
        // Four criteria must be met for progagation on a variable to happen
        // using a row: 0: A new bound has to have been added to the row. 1:
        // The hasBoundsCount for the row must be "full" or be full minus one
        // variable
        //    (This is O(1) to check, but requires book keeping.)
        // 2: The current assignment must be strictly smaller/greater than the
        // current bound. assign(x) < upper(x) (This is O(1) to compute.) 3:
        // There is a bound that is strictly smaller/greater than the current
        // assignment. assign(x) < c for some x <= c literal (This is O(log n)
        // to compute.) 4: The implied bound on x is strictly smaller/greater
        // than the current bound. (This is O(n) to compute.)

        let _codeTimer = CodeTimer::new(&self.d_statistics.d_boundComputationTime, None);

        Assert!(self.d_qflraStatus.get() == Status::SAT);

        if self.d_updatedBounds.borrow().empty() {
            return;
        }
        self.dumpUpdatedBoundsToRows();
        Assert!(self.d_updatedBounds.borrow().empty());

        if !self.d_candidateRows.borrow().empty() {
            let utcb = UpdateTrackingCallback::new(&Rc::downgrade(&self.d_linEq));
            self.d_partialModel.processBoundsQueue(&utcb);
        }

        while !self.d_candidateRows.borrow().empty() {
            let candidate = self.d_candidateRows.borrow().back();
            self.d_candidateRows.borrow_mut().pop_back();
            self.propagateCandidateRow(candidate);
        }
    }

    fn propagateMightSucceed(&self, v: ArithVar, ub: bool) -> bool {
        let cmp = if ub {
            self.d_partialModel.cmpAssignmentUpperBound(v)
        } else {
            self.d_partialModel.cmpAssignmentLowerBound(v)
        };
        let hasSlack = if ub { cmp < 0 } else { cmp > 0 };
        if hasSlack {
            let t = if ub {
                ConstraintType::UpperBound
            } else {
                ConstraintType::LowerBound
            };
            let a = self.d_partialModel.getAssignment(v, None).clone();

            if self.isInteger(v) && !a.isIntegral() {
                return true;
            }

            let strongestPossible = self.d_constraintDatabase.getBestImpliedBound(v, t, &a);
            if strongestPossible == NullConstraint {
                false
            } else {
                let sp = strongestPossible.get();
                let assertedToTheTheory = sp.assertedToTheTheory();
                let canBePropagated = sp.canBePropagated();
                let hasProof = sp.hasProof();

                !assertedToTheTheory && canBePropagated && !hasProof
            }
        } else {
            false
        }
    }

    fn attemptSingleton(&self, ridx: RowIndex, rowUp: bool) -> bool {
        let ep = self.d_linEq.rowLacksBound(ridx, rowUp, ARITHVAR_SENTINEL);
        Assert!(ep.is_some());
        let ep = ep.expect("a row that lacks a bound");

        let v = ep.getColVar();
        let coeff = ep.getCoefficient().clone();

        // 0 = c * v + \sum rest
        // Suppose rowUp
        // - c * v = \sum rest \leq D
        // if c > 0, v \geq -D/c so !vUp
        // if c < 0, v \leq -D/c so  vUp
        // Suppose not rowUp
        // - c * v = \sum rest \geq D
        // if c > 0, v \leq -D/c so  vUp
        // if c < 0, v \geq -D/c so !vUp
        let vUp = rowUp == (coeff.sgn() < 0);

        if self.propagateMightSucceed(v, vUp) {
            let dr = self.d_linEq.computeRowBound(ridx, rowUp, v);
            let bound = &dr / &(-&coeff);
            return self.tryToPropagate(ridx, rowUp, v, vUp, &bound);
        }
        false
    }

    fn attemptFull(&self, ridx: RowIndex, rowUp: bool) -> bool {
        // eikon: the entries of the candidates, as their variable and
        // coefficient, which propagation does not change.
        let mut candidates: Vec<(ArithVar, Rational)> = Vec::new();

        let mut i = self.d_tableau.ridRowIterator(ridx);
        while !i.atEnd() {
            let (v, c) = {
                let e = i.star();
                (e.getColVar(), e.getCoefficient().clone())
            };
            let vUp = rowUp == (c.sgn() < 0);
            if self.propagateMightSucceed(v, vUp) {
                candidates.push((v, c));
            }
            i.inc();
        }
        if candidates.is_empty() {
            return false;
        }

        let slack = self.d_linEq.computeRowBound(ridx, rowUp, ARITHVAR_SENTINEL);
        let mut any = false;
        for (v, c) in &candidates {
            let v = *v;

            // See the comment for attemptSingleton()
            let activeUp = rowUp == (c.sgn() > 0);
            let vUb = rowUp == (c.sgn() < 0);

            let activeBound = if activeUp {
                self.d_partialModel.getUpperBound(v)
            } else {
                self.d_partialModel.getLowerBound(v)
            };

            let contribution = &activeBound * c;
            let impliedBound = &(&slack - &contribution) / &(-c);

            let success = self.tryToPropagate(ridx, rowUp, v, vUb, &impliedBound);
            any |= success;
        }
        any
    }

    fn tryToPropagate(
        &self,
        ridx: RowIndex,
        rowUp: bool,
        v: ArithVar,
        vUb: bool,
        bound: &DeltaRational,
    ) -> bool {
        let weaker = if vUb {
            self.d_partialModel.strictlyLessThanUpperBound(v, bound)
        } else {
            self.d_partialModel.strictlyGreaterThanLowerBound(v, bound)
        };
        if weaker {
            let t = if vUb {
                ConstraintType::UpperBound
            } else {
                ConstraintType::LowerBound
            };

            let implied = self.d_constraintDatabase.getBestImpliedBound(v, t, bound);
            if implied != NullConstraint {
                return self.rowImplicationCanBeApplied(ridx, rowUp, &implied);
            }
        }
        false
    }
}

fn flattenImplication(imp: &Node) -> Node {
    let mut nb = NodeBuilder::new(&imp.getNodeManager(), Some(Kind::OR));
    let mut included: HashSet<Node> = HashSet::new();
    let left = Node::from(&imp[0]);
    let right = Node::from(&imp[1]);

    let mut add = |n: Node, nb: &mut NodeBuilder| {
        if !included.contains(&n) {
            nb.append(&n);
            included.insert(n);
        }
    };

    if left.getKind() == Kind::AND {
        for i in &left {
            add(i.negate(), &mut nb);
        }
    } else {
        add(left.negate(), &mut nb);
    }

    if right.getKind() == Kind::OR {
        for i in &right {
            add(Node::from(i), &mut nb);
        }
    } else {
        add(right.clone(), &mut nb);
    }

    nb.constructNode()
}

impl TheoryArithPrivate {
    fn rowImplicationCanBeApplied(
        &self,
        ridx: RowIndex,
        rowUp: bool,
        implied: &ConstraintP,
    ) -> bool {
        Assert!(*implied != NullConstraint);
        let imp = implied.get();

        let assertedToTheTheory = imp.assertedToTheTheory();
        let canBePropagated = imp.canBePropagated();
        let hasProof = imp.hasProof();

        if !assertedToTheTheory && canBePropagated && !hasProof {
            let mut explain: ConstraintCPVec = ConstraintCPVec::new();
            let theoryProofProducing = self.base.env().isTheoryProofProducing();
            // eikon: d_farkasBuffer is taken out for the call, and put back.
            let mut farkasBuffer = std::mem::take(&mut *self.d_farkasBuffer.borrow_mut());
            if theoryProofProducing {
                farkasBuffer.clear();
            }

            // After invoking `propegateRow`:
            //   * coeffs[0] is for implied
            //   * coeffs[i+1] is for explain[i]
            self.d_linEq.propagateRow(
                &mut explain,
                ridx,
                rowUp,
                implied,
                if theoryProofProducing {
                    Some(&mut farkasBuffer)
                } else {
                    None
                },
            );
            let coeffs = if theoryProofProducing {
                Some(&farkasBuffer)
            } else {
                None
            };
            let nm = self.base.nodeManager();
            // eikon: --arith-prop-clauses is expert, so its value is its
            // default.
            if self.d_tableau.base.getRowLength(ridx) <= 8 {
                let implication = imp.externalImplication(&nm, &explain);
                let clause = flattenImplication(&implication);

                if self.isProofEnabled() {
                    let pnm = self.pnm();
                    // We can prove this lemma from Farkas...
                    let mut conflictPfs: Vec<Pf> = Vec::new();
                    let pfLit = imp.getNegation().get().getProofLiteral();
                    // Assume the negated getLiteral version of the implied
                    // constaint then rewrite it into proof normal form.
                    let pf = pnm.mkAssume(&imp.getLiteral().negate());
                    let pf = ensurePredTransform(pnm, &pf, &pfLit)
                        .expect("a proof of the negated literal");
                    conflictPfs.push(pf);
                    // Add the explaination proofs.
                    for constraint in &explain {
                        let mut nb = NodeBuilder::new(&nm, None);
                        conflictPfs.push(
                            constraint
                                .get()
                                .externalExplainByAssertions(&mut nb)
                                .expect("a proof of the explanation"),
                        );
                    }
                    Assert!(coeffs.is_some());
                    // Collect the farkas coefficients, as nodes.
                    let farkasCoefficients: Vec<Node> = coeffs
                        .unwrap()
                        .iter()
                        .map(|r| nm.mkConstRealOrInt(r))
                        .collect();
                    // ensure correct types
                    let farkasCoefficientsUse =
                        getMacroSumUbCoeff(&nm, &conflictPfs, &farkasCoefficients);

                    // Prove bottom.
                    let sumPf = pnm
                        .mkNode(
                            ProofRule::MACRO_ARITH_SCALE_SUM_UB,
                            &conflictPfs,
                            &farkasCoefficientsUse,
                            &Node::null(),
                        )
                        .expect("a proof of the row implication");
                    let falsen = nm.mkConst(&false);
                    let botPf = ensurePredTransform(pnm, &sumPf, &falsen)
                        .expect("a proof of the row implication");

                    // Prove the conflict
                    let mut assumptions: Vec<Node> = Vec::new();
                    for r in &clause {
                        assumptions.push(r.negate());
                    }
                    let notAndNotPf = pnm
                        .mkScope(&botPf, &mut assumptions, true, false, &Node::null())
                        .expect("a proof of the row implication");

                    // Convert it to a clause
                    let orNotNotPf = pnm
                        .mkNode(ProofRule::NOT_AND, &[notAndNotPf], &[], &Node::null())
                        .expect("a proof of the row implication");
                    let clausePf = ensurePredTransform(pnm, &orNotNotPf, &clause);

                    // Output it
                    let trustedClause = self.pfGen().mkTrustNode(&clause, clausePf.as_ref(), false);
                    self.outputTrustedLemma(&trustedClause, InferenceId::ARITH_ROW_IMPL);
                } else {
                    self.outputLemma(&TNode::from(&clause), InferenceId::ARITH_ROW_IMPL);
                }
            } else {
                Assert!(!imp.negationHasProof());
                imp.impliedByFarkas(&nm, &explain, coeffs, false);
                imp.tryToPropagate();
            }
            *self.d_farkasBuffer.borrow_mut() = farkasBuffer;
            return true;
        }

        false
    }

    fn propagateCandidateRow(&self, ridx: RowIndex) -> bool {
        let hasCount = self.d_linEq.hasBoundCount(ridx);
        let rowLength = self.d_tableau.base.getRowLength(ridx);

        let mut success = false;

        // eikon: --prop-row-length is expert, so its value is its default.
        let arithPropagateMaxLength: u64 = 16;
        if rowLength as u64 >= arithPropagateMaxLength
            && Random::getRandom()
                .pickWithProb(1.0 - arithPropagateMaxLength as f64 / rowLength as f64)
        {
            return false;
        }

        if hasCount.lowerBoundCount() == rowLength {
            success |= self.attemptFull(ridx, false);
        } else if hasCount.lowerBoundCount() + 1 == rowLength {
            success |= self.attemptSingleton(ridx, false);
        }

        if hasCount.upperBoundCount() == rowLength {
            success |= self.attemptFull(ridx, true);
        } else if hasCount.upperBoundCount() + 1 == rowLength {
            success |= self.attemptSingleton(ridx, true);
        }

        success
    }

    fn dumpUpdatedBoundsToRows(&self) {
        Assert!(self.d_candidateRows.borrow().empty());
        let updated: Vec<ArithVar> = self.d_updatedBounds.borrow().begin().copied().collect();
        for var in updated {
            if self.d_tableau.isBasic(var) {
                let ridx = self.d_tableau.basicToRowIndex(var);
                self.d_candidateRows.borrow_mut().softAdd(ridx);
            } else {
                let mut basicIter = self.d_tableau.colIterator(var);
                while !basicIter.atEnd() {
                    let ridx = basicIter.star().getRowIndex();
                    self.d_candidateRows.borrow_mut().softAdd(ridx);
                    basicIter.inc();
                }
            }
        }
        self.d_updatedBounds.borrow_mut().purge();
    }

    /// Do entailment check
    pub fn entailmentCheck(&self, lit: &TNode) -> (bool, Node) {
        let mut params = ArithEntailmentCheckParameters::new();
        params.addLookupRowSumAlgorithms();
        // eikon: cvc5 also builds an ArithEntailmentCheckSideEffects, which
        // nothing reads (infer_bounds.rs).

        // l k r
        // diff : (l - r) k 0
        let mut k = Kind::UNDEFINED_KIND;
        let mut primDir = 0;
        let mut lm = Rational::default();
        let mut rm = Rational::default();
        let mut dm = Rational::default();
        let mut lp = Node::null();
        let mut rp = Node::null();
        let mut dp = Node::null();
        let mut sep = DeltaRational::default();
        let successful = self.decomposeLiteral(
            &Node::from(lit),
            &mut k,
            &mut primDir,
            &mut lm,
            &mut lp,
            &mut rm,
            &mut rp,
            &mut dm,
            &mut dp,
            &mut sep,
        );
        if !successful {
            return (false, Node::null());
        }

        if dp.isConst() {
            let eval = self.base.rewrite(lit);
            Assert!(eval.getKind() == Kind::CONST_BOOLEAN);
            // if true, true is an acceptable explaination
            // if false, the node is uninterpreted and eval can be forgotten
            let b = *eval.getConst::<bool>();
            return (b, eval);
        }
        Assert!(dm != 0);
        Assert!(primDir == 1 || primDir == -1);

        let negPrim = -primDir;

        let secDir = if k == Kind::EQUAL || k == Kind::DISTINCT {
            negPrim
        } else {
            0
        };
        let negSecDir = if k == Kind::EQUAL || k == Kind::DISTINCT {
            primDir
        } else {
            0
        };

        // primDir*[lm*( lp )] k primDir*[ [rm*( rp )] + sep ]
        // primDir*[lm*( lp ) - rm*( rp ) ] k primDir*sep
        // primDir*[dm * dp] k primDir*sep

        let null = || (Node::null(), DeltaRational::default());
        let mut bestPrimLeft = null();
        let mut bestNegPrimRight = null();
        let mut bestPrimDiff = null();
        let mut tmp = null();
        let mut bestSecLeft = null();
        let mut bestNegSecRight = null();
        let mut bestSecDiff = null();

        for ibalg in params.begin() {
            match ibalg.getAlgorithm() {
                inferbounds::Algorithms::None => {}
                inferbounds::Algorithms::Lookup | inferbounds::Algorithms::RowSum => {
                    type EntailmentCheckFunc =
                        fn(&TheoryArithPrivate, &mut (Node, DeltaRational), i32, &TNode);

                    let ecfunc: EntailmentCheckFunc =
                        if ibalg.getAlgorithm() == inferbounds::Algorithms::Lookup {
                            TheoryArithPrivate::entailmentCheckBoundLookup
                        } else {
                            TheoryArithPrivate::entailmentCheckRowSum
                        };

                    ecfunc(self, &mut tmp, primDir * lm.sgn(), &TNode::from(&lp));
                    Self::setToMin(primDir * lm.sgn(), &mut bestPrimLeft, &tmp);

                    ecfunc(self, &mut tmp, negPrim * rm.sgn(), &TNode::from(&rp));
                    Self::setToMin(negPrim * rm.sgn(), &mut bestNegPrimRight, &tmp);

                    ecfunc(self, &mut tmp, secDir * lm.sgn(), &TNode::from(&lp));
                    Self::setToMin(secDir * lm.sgn(), &mut bestSecLeft, &tmp);

                    ecfunc(self, &mut tmp, negSecDir * rm.sgn(), &TNode::from(&rp));
                    Self::setToMin(negSecDir * rm.sgn(), &mut bestNegSecRight, &tmp);

                    ecfunc(self, &mut tmp, primDir * dm.sgn(), &TNode::from(&dp));
                    Self::setToMin(primDir * dm.sgn(), &mut bestPrimDiff, &tmp);

                    ecfunc(self, &mut tmp, secDir * dm.sgn(), &TNode::from(&dp));
                    Self::setToMin(secDir * dm.sgn(), &mut bestSecDiff, &tmp);
                }
            }

            // turn bounds on prim * left and -prim * right into bounds on
            // prim * diff
            if !bestPrimLeft.0.isNull() && !bestNegPrimRight.0.isNull() {
                //  primDir*lm* lp <= primDir*lm*L
                // -primDir*rm* rp <= -primDir*rm*R
                // primDir*lm* lp -primDir*rm* rp <=  primDir*lm*L - primDir*rm*R
                // primDir [lm* lp -rm* rp] <= primDir[lm*L - *rm*R]
                // primDir [dm * dp] <= primDir[lm*L - *rm*R]
                // primDir [dm * dp] <= primDir * dm * ([lm*L - *rm*R]/dm)
                tmp.1 = &(&(&bestPrimLeft.1 * &lm) - &(&bestNegPrimRight.1 * &rm)) / &dm;
                tmp.0 = bestPrimLeft.0.andNode(&TNode::from(&bestNegPrimRight.0));
                Self::setToMin(primDir, &mut bestPrimDiff, &tmp);
            }

            // turn bounds on sec * left and sec * right into bounds on sec *
            // diff
            if secDir != 0 && !bestSecLeft.0.isNull() && !bestNegSecRight.0.isNull() {
                //  secDir*lm* lp <= secDir*lm*L
                // -secDir*rm* rp <= -secDir*rm*R
                // secDir*lm* lp -secDir*rm* rp <=  secDir*lm*L - secDir*rm*R
                // secDir [lm* lp -rm* rp] <= secDir[lm*L - *rm*R]
                // secDir [dm * dp] <= secDir[lm*L - *rm*R]
                // secDir [dm * dp] <= secDir * dm * ([lm*L - *rm*R]/dm)
                tmp.1 = &(&(&bestSecLeft.1 * &lm) - &(&bestNegSecRight.1 * &rm)) / &dm;
                tmp.0 = bestSecLeft.0.andNode(&TNode::from(&bestNegSecRight.0));
                Self::setToMin(secDir, &mut bestSecDiff, &tmp);
            }

            match k {
                Kind::LEQ => {
                    if !bestPrimDiff.0.isNull() {
                        let d = &bestPrimDiff.1 * &dm;
                        if (primDir > 0 && d <= sep) || (primDir < 0 && d >= sep) {
                            Assert!(
                                &bestPrimDiff.1 * &(&Rational::from(primDir) * &dm)
                                    <= &sep * &Rational::from(primDir)
                            );
                            return (true, bestPrimDiff.0.clone());
                        }
                    }
                }
                Kind::EQUAL | Kind::DISTINCT => {
                    // eikon: the case of EQUAL, which falls through to the
                    // case of DISTINCT.
                    if k == Kind::EQUAL && !bestPrimDiff.0.isNull() && !bestSecDiff.0.isNull() {
                        // Is primDir [dm * dp] == primDir * sep entailed?
                        // Iff [dm * dp] == sep entailed?
                        // Iff dp == sep / dm entailed?
                        // Iff dp <= sep / dm and dp >= sep / dm entailed?

                        // primDir [dm * dp] <= primDir * dm * U
                        // secDir [dm * dp] <= secDir * dm * L

                        // Suppose primDir * dm > 0
                        // then secDir * dm < 0
                        //   dp >= (secDir * L) / secDir * dm
                        //   dp >= (primDir * L) / primDir * dm
                        //
                        //   dp <= U / dm
                        //   dp >= L / dm
                        //   dp == sep / dm entailed iff U == L == sep
                        // Suppose primDir * dm < 0
                        // then secDir * dm > 0
                        //   dp >= U / dm
                        //   dp <= L / dm
                        //   dp == sep / dm entailed iff U == L == sep
                        if bestPrimDiff.1 == bestSecDiff.1 && bestPrimDiff.1 == sep {
                            return (true, bestPrimDiff.0.andNode(&TNode::from(&bestSecDiff.0)));
                        }
                    }
                    // intentionally fall through to DISTINCT case!
                    // entailments of negations are eager exit cases for EQUAL
                    if !bestPrimDiff.0.isNull() {
                        // primDir [dm * dp] <= primDir * dm * U < primDir * sep
                        if (primDir > 0 && (&bestPrimDiff.1 * &dm < sep))
                            || (primDir < 0 && (&bestPrimDiff.1 * &dm > sep))
                        {
                            // entailment of negation
                            if k == Kind::DISTINCT {
                                return (true, bestPrimDiff.0.clone());
                            } else {
                                Assert!(k == Kind::EQUAL);
                                return (false, Node::null());
                            }
                        }
                    }
                    if !bestSecDiff.0.isNull() {
                        // If primDir [dm * dp] > primDir * sep, then this is
                        // not entailed. If primDir [dm * dp] >= primDir * dm *
                        // L > primDir * sep -primDir * dm * L < -primDir * sep
                        // secDir * dm * L < secDir * sep
                        if (secDir > 0 && (&bestSecDiff.1 * &dm < sep))
                            || (secDir < 0 && (&bestSecDiff.1 * &dm > sep))
                        {
                            if k == Kind::DISTINCT {
                                return (true, bestSecDiff.0.clone());
                            } else {
                                Assert!(k == Kind::EQUAL);
                                return (false, Node::null());
                            }
                        }
                    }
                }
                _ => Unreachable!(),
            }
        }

        (false, Node::null())
    }

    /// Decomposes the term t into m*p + c, where p is a polynomial without a
    /// constant, if it contains no term-level ITE.
    fn decomposeTerm(
        nm: &NodeManager,
        t: &Node,
        m: &mut Rational,
        p: &mut Node,
        c: &mut Rational,
    ) -> bool {
        if !Polynomial::isMember(&TNode::from(t)) {
            return false;
        }

        // TODO Speed up
        let mut ctv = ContainsTermITEVisitor::new();
        if ctv.containsTermITE(&TNode::from(t)) {
            return false;
        }

        let mut poly = Polynomial::parsePolynomial(&TNode::from(t));
        if poly.isConstant() {
            *c = poly.getHead().getConstant().getValue().clone();
            *p = nm.mkConstReal(&Rational::from(0));
            *m = Rational::from(1);
            return true;
        } else if poly.containsConstant() {
            *c = poly.getHead().getConstant().getValue().clone();
            poly = poly.getTail();
        } else {
            *c = Rational::from(0);
        }
        Assert!(!poly.isConstant());
        Assert!(!poly.containsConstant());

        let intVars = poly.allIntegralVariables();

        if intVars {
            *m = Rational::from(1);
            if !poly.isIntegral() {
                let denom = poly.denominatorLCM();
                *m = &*m / &Rational::from(&denom);
                poly = &poly * &Rational::from(&denom);
            }
            let g = poly.gcd();
            *m = &*m * &Rational::from(&g);
            poly = &poly * &Rational::new_frac(Integer::from(1), g);
            Assert!(poly.isIntegral());
        } else {
            Assert!(!intVars);
            *m = poly.getHead().getConstant().getValue().clone();
            poly = &poly * &m.inverse();
            Assert!(poly.leadingCoefficientIsAbsOne());
        }
        *p = poly.getNode().clone();
        true
    }

    fn setToMin(sgn: i32, min: &mut (Node, DeltaRational), e: &(Node, DeltaRational)) {
        // eikon: cvc5's two cases that set min to e, as one.
        if sgn != 0
            && !e.0.isNull()
            && (min.0.isNull() || (sgn > 0 && min.1 > e.1) || (sgn < 0 && min.1 < e.1))
        {
            *min = e.clone();
        }
    }

    /// Decomposes a literal into the form:
    ///   dir*[lm*( lp )] k dir*[ [rm*( rp )] + sep ]
    ///   dir*[dm* dp]  k dir *sep
    ///   dir is either 1 or -1
    #[allow(clippy::too_many_arguments)]
    fn decomposeLiteral(
        &self,
        lit: &Node,
        k: &mut Kind,
        dir: &mut i32,
        lm: &mut Rational,
        lp: &mut Node,
        rm: &mut Rational,
        rp: &mut Node,
        dm: &mut Rational,
        dp: &mut Node,
        sep: &mut DeltaRational,
    ) -> bool {
        let nm = self.base.nodeManager();
        let negated = lit.getKind() == Kind::NOT;
        let atom = if negated {
            Node::from(&lit[0])
        } else {
            lit.clone()
        };

        let left = Node::from(&atom[0]);
        let right = Node::from(&atom[1]);

        // left : lm*( lp ) + lc
        // right: rm*( rp ) + rc
        let mut lc = Rational::default();
        let mut rc = Rational::default();
        let mut success = Self::decomposeTerm(&nm, &self.base.rewrite(&left), lm, lp, &mut lc);
        if !success {
            return false;
        }
        success = Self::decomposeTerm(&nm, &self.base.rewrite(&right), rm, rp, &mut rc);
        if !success {
            return false;
        }

        let diff = self
            .base
            .rewrite(&TNode::from(&nm.mkNode(Kind::SUB, (&left, &right))));
        let mut dc = Rational::default();
        success = Self::decomposeTerm(&nm, &diff, dm, dp, &mut dc);
        // can occur in entailment tests involving ITE terms
        if !success {
            return false;
        }

        // reduce the kind of the to not include literals
        // GT, NOT LEQ
        // GEQ, NOT LT
        // LT, NOT GEQ
        // LEQ, NOT LT
        let atomKind = atom.getKind();
        let mut normKind = if negated {
            negateKind(atomKind)
        } else {
            atomKind
        };

        if normKind == Kind::GEQ || normKind == Kind::GT {
            *dir = -1;
            normKind = if normKind == Kind::GEQ {
                Kind::LEQ
            } else {
                Kind::LT
            };
        } else {
            *dir = 1;
        }

        // k in LT, LEQ, EQUAL, DISEQUAL
        // [dir*lm*( lp ) + dir*lc] k [dir*rm*( rp ) + dir*rc]
        let change = &rc - &lc;
        Assert!(change == -&dc);
        // [dir*lm*( lp )] k [dir*rm*( rp ) + dir*(rc - lc)]
        if normKind == Kind::LT {
            *sep = DeltaRational::new(&change, &Rational::from(-1));
            *k = Kind::LEQ;
        } else {
            *sep = DeltaRational::from(change);
            *k = normKind;
        }
        // k in LEQ, EQUAL, DISEQUAL
        // dir*lm*( lp ) k [dir*rm*( rp )] + dir*(sep + d * delta)
        true
    }

    /// Precondition:
    ///  tp is a polynomial not containing an ite.
    ///  either tp is constant or contains no constants.
    /// Post:
    ///   if tmp.first is not null, then
    ///     sgn * tp <= sgn * tmp.second
    fn entailmentCheckBoundLookup(&self, tmp: &mut (Node, DeltaRational), sgn: i32, tp: &TNode) {
        tmp.0 = Node::null();
        if sgn == 0 {
            return;
        }

        Assert!(Polynomial::isMember(tp));
        if tp.isConst() {
            tmp.0 = mkBoolNode(&self.base.nodeManager(), true);
            tmp.1 = DeltaRational::from(tp.getConst::<Rational>().clone());
        } else if self.d_partialModel.hasArithVar(tp) {
            Assert!(!tp.isConst());
            let v = self.d_partialModel.asArithVar(tp);
            Assert!(v != ARITHVAR_SENTINEL);
            let c = if sgn > 0 {
                self.d_partialModel.getUpperBoundConstraint(v)
            } else {
                self.d_partialModel.getLowerBoundConstraint(v)
            };
            if c != NullConstraint {
                tmp.1 = c.get().getValue().clone();
                tmp.0 =
                    Constraint::externalExplainByAssertions_vec(&self.base.nodeManager(), &vec![c]);
            }
        }
    }

    fn entailmentCheckRowSum(&self, tmp: &mut (Node, DeltaRational), sgn: i32, tp: &TNode) {
        tmp.0 = Node::null();
        if sgn == 0 {
            return;
        }
        if tp.getKind() != Kind::ADD {
            return;
        }

        Assert!(Polynomial::isMember(tp));

        tmp.1 = DeltaRational::from(Rational::from(0));
        let mut nb = NodeBuilder::new(&self.base.nodeManager(), Some(Kind::AND));

        let p = Polynomial::parsePolynomial(tp);
        for m in p.iter() {
            let x = TNode::from(m.getVarList().getNode());
            if self.d_partialModel.hasArithVar(&x) {
                let v = self.d_partialModel.asArithVar(&x);
                let coeff = m.getConstant().getValue().clone();
                let dir = sgn * coeff.sgn();
                let c = if dir > 0 {
                    self.d_partialModel.getUpperBoundConstraint(v)
                } else {
                    self.d_partialModel.getLowerBoundConstraint(v)
                };
                if c != NullConstraint {
                    tmp.1 += &(c.get().getValue() * &coeff);
                    c.get().externalExplainByAssertions(&mut nb);
                } else {
                    // failed
                    return;
                }
            } else {
                // failed
                return;
            }
        }
        // success
        tmp.0 = nb.constructNode();
    }

    /// get the congruence manager, if we are using one
    pub fn getCongruenceManager(&self) -> Option<Rc<ArithCongruenceManager>> {
        if *self.d_cmEnabled.get() {
            Some(self.d_congruenceManager.clone())
        } else {
            None
        }
    }
}
