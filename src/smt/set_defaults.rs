//! Port of src/smt/set_defaults.{h,cpp}.
//!
//! Method for setting the default options of an SMT engine.
//!
//! eikon: proofs are checked by default (docs/porting.md, "The rule for
//! `unsat`"): `setDefaultsPre` first sets `check-proofs` when the user has
//! not set it, on solvers that are not internal subsolvers.
//!
//! The rest is cvc5's, without what safe mode cannot reach
//! (docs/porting.md, "Safe mode decides the scope"):
//! - the theories safe mode disables (separation logic, bags, finite
//!   fields, floating point), but for the settings that turn them off:
//!   `hasSepHeap` and `incompatibleWithSeparationLogic`, and those theories
//!   in the tests of the logic;
//! - higher-order logic and cardinality constraints, which eikon's
//!   `LogicInfo` rejects when the logic is set;
//! - the branches of expert options that the user cannot set in safe mode
//!   and that cvc5 sets, if at all, only to their default:
//!   `checkProofSteps`, `proofLog`, `proofFormatMode` (Alethe),
//!   `freshBinders`, `globalNegate`, `bvAssertInput`, `deepRestartMode`,
//!   `lemmaInprocess`, `computePartitions`, `solveIntAsBV`, `sortInference`,
//!   `arithMLTrick`, `pbRewrites`, `doITESimp`, `arraysExp`,
//!   `arraysWeakEquivalence`, `nlRlvMode`, `sygusInference`,
//!   `fmfFunWellDefinedRelevant` (and with it `fmfFunWellDefined`),
//!   `fmfBoundLazy`, `instMaxLevel`, `mbqiEnumChoiceGrammar`, `cegqiAll`,
//!   `cbqiTConstraint`, `quantInduction` (and with it `dtStcInduction` and
//!   `intWfInduction`), `conjectureGenPerRound`, `fullSygusVerify`,
//!   `preSkolemQuantNested` set by the user, and `unconstrainedSimp` set by
//!   the user;
//! - the branches of options without proof support, which safe mode refuses
//!   from the user and which cvc5 sets, if at all, only to their default or
//!   off in safe mode: `nlCov` (and the libpoly code under it),
//!   `bitvectorToBool`, `boolToBitvector`, `solveBVAsInt`, `bvSolver` other
//!   than `bitblast-internal`, `ufSymmetryBreaker`, `cegqiBv`,
//!   `cegqiNestedQE`, `preSkolemQuant`, `learnedRewrite`, `stringLazyPreproc`
//!   and `regExpElim`; and the empty branch for MiniSat in
//!   `incompatibleWithProofs`.
//!
//! The settings that safe mode itself makes are kept as they are. A
//! `std::ostream& reason` is a `String`. A value that a macro prints is the
//! value's text in eikon (`stringify!`, or `Display`, which prints a Boolean
//! as `true` where C++ prints `1`).
//!
//! The options that SetDefaults changes are a copy of the environment's,
//! which its caller copies back (docs/porting.md, "SetDefaults changes a
//! copy of the options"): what SetDefaults reads of the environment's own
//! options (`options()`, the output tags, the verbosity) it never changes.

use std::rc::Rc;

use crate::options::base_options::OutputTag;
use crate::options::option_exception::FatalOptionException;
use crate::options::options::Options;
use crate::options::{
    BVSolver, BitblastMode, CegqiSingleInvMode, DecisionMode, EqEngineMode, FmfMbqiMode,
    InstWhenMode, MinisatSimpMode, MiniscopeQuantMode, NlExtMode, PrenexQuantMode, ProcessLoopMode,
    ProofGranularityMode, ProofMode, QuantDSplitMode, SafeMode, SatSolverMode, SimplificationMode,
    SygusFilterSolMode, SygusInvTemplMode, SygusUnifPiMode, TheoryOfMode, UnsatCoresMode,
};
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::logic_info::LogicInfo;
use crate::theory::theory_id::{
    THEORY_ARITH, THEORY_ARRAYS, THEORY_BOOL, THEORY_BV, THEORY_DATATYPES, THEORY_SETS,
    THEORY_STRINGS, THEORY_UF,
};
use crate::{Assert, stream, throw};

/// eikon: `opts.write_<domain>()`, which cvc5's macros build by pasting.
macro_rules! write_domain {
    ($opts:ident, arith) => {
        $opts.write_arith()
    };
    ($opts:ident, arrays) => {
        $opts.write_arrays()
    };
    ($opts:ident, bags) => {
        $opts.write_bags()
    };
    ($opts:ident, base) => {
        $opts.write_base()
    };
    ($opts:ident, bv) => {
        $opts.write_bv()
    };
    ($opts:ident, datatypes) => {
        $opts.write_datatypes()
    };
    ($opts:ident, decision) => {
        $opts.write_decision()
    };
    ($opts:ident, ff) => {
        $opts.write_ff()
    };
    ($opts:ident, fp) => {
        $opts.write_fp()
    };
    ($opts:ident, proof) => {
        $opts.write_proof()
    };
    ($opts:ident, prop) => {
        $opts.write_prop()
    };
    ($opts:ident, quantifiers) => {
        $opts.write_quantifiers()
    };
    ($opts:ident, sep) => {
        $opts.write_sep()
    };
    ($opts:ident, sets) => {
        $opts.write_sets()
    };
    ($opts:ident, smt) => {
        $opts.write_smt()
    };
    ($opts:ident, strings) => {
        $opts.write_strings()
    };
    ($opts:ident, theory) => {
        $opts.write_theory()
    };
    ($opts:ident, uf) => {
        $opts.write_uf()
    };
}

/// Throw an option exception if domain.optName is set by the user and not the
/// given value. Give an error message where reason is given.
/// Note this macro should be used if the value is concrete.
///
/// eikon: `optNameWasSetByUser` is given, as macro_rules cannot paste it.
macro_rules! OPTION_EXCEPTION_IF_NOT {
    ($opts:ident, $domain:ident, $optName:ident, $wasSet:ident, $value:expr, $reason:expr) => {
        if write_domain!($opts, $domain).$wasSet && write_domain!($opts, $domain).$optName != $value
        {
            throw!(FatalOptionException::new(format!(
                "Cannot use --{} due to {}.",
                crate::options::$domain::longName::$optName,
                $reason
            )));
        }
    };
}

/// Set domain.optName to value due to reason. Notify if value changes.
/// Note this macro should be used if the value is concrete.
macro_rules! SET_AND_NOTIFY {
    ($self:ident, $opts:ident, $domain:ident, $optName:ident, $value:expr, $reason:expr) => {
        if write_domain!($opts, $domain).$optName != $value {
            $self.notifyModifyOption(
                crate::options::$domain::longName::$optName,
                stringify!($value),
                $reason,
            );
            write_domain!($opts, $domain).$optName = $value;
        }
    };
}

/// Set domain.optName to value due to reason. Notify if value changes.
///
/// Note this macro should be used if the value passed to the macro is not
/// concrete (i.e., stored in a variable).
macro_rules! SET_AND_NOTIFY_VAL_SYM {
    ($self:ident, $opts:ident, $domain:ident, $optName:ident, $value:expr, $reason:expr) => {
        if write_domain!($opts, $domain).$optName != $value {
            let sstmp = format!("{}", $value);
            $self.notifyModifyOption(
                crate::options::$domain::longName::$optName,
                &sstmp,
                &$reason,
            );
            write_domain!($opts, $domain).$optName = $value;
        }
    };
}

/// Set domain.optName to value due to reason if the option was not already
/// set by the user. Notify if value changes.
/// Note this macro should be used if the value is concrete.
///
/// eikon: `optNameWasSetByUser` is given, as macro_rules cannot paste it.
macro_rules! SET_AND_NOTIFY_IF_NOT_USER {
    ($self:ident, $opts:ident, $domain:ident, $optName:ident, $wasSet:ident, $value:expr, $reason:expr) => {
        if !write_domain!($opts, $domain).$wasSet
            && write_domain!($opts, $domain).$optName != $value
        {
            $self.notifyModifyOption(
                crate::options::$domain::longName::$optName,
                stringify!($value),
                $reason,
            );
            write_domain!($opts, $domain).$optName = $value;
        }
    };
}

/// Set domain.optName to value due to reason if the option was not already
/// set by the user. Notify if value changes.
///
/// eikon: `optNameWasSetByUser` is given, as macro_rules cannot paste it.
macro_rules! SET_AND_NOTIFY_IF_NOT_USER_VAL_SYM {
    ($self:ident, $opts:ident, $domain:ident, $optName:ident, $wasSet:ident, $value:expr, $reason:expr) => {
        if !write_domain!($opts, $domain).$wasSet
            && write_domain!($opts, $domain).$optName != $value
        {
            let sstmp = format!("{}", $value);
            $self.notifyModifyOption(
                crate::options::$domain::longName::$optName,
                &sstmp,
                &$reason,
            );
            write_domain!($opts, $domain).$optName = $value;
        }
    };
}

/// Class for setting the default options of the SMT engine.
pub struct SetDefaults {
    base: EnvObj,
    /// Are we an internal subsolver?
    d_isInternalSubsolver: bool,
}

impl SetDefaults {
    pub fn new(env: &Rc<Env>, isInternalSubsolver: bool) -> Self {
        Self {
            base: EnvObj::new(env),
            d_isInternalSubsolver: isInternalSubsolver,
        }
    }

    /// The purpose of this method is to set the default options and update
    /// the logic info for an SMT engine.
    ///
    /// @param logic A reference to the logic of SolverEngine, which can be
    /// updated by this method based on the current options and the logic
    /// itself.
    /// @param opts The options to modify, typically the main options of the
    /// SolverEngine in scope.
    pub fn setDefaults(&self, logic: &mut LogicInfo, opts: &mut Options) {
        // initial changes that are independent of logic, and may impact the
        // logic
        self.setDefaultsPre(opts);
        // now, finalize the logic
        self.finalizeLogic(logic, opts);
        // further changes to options based on the logic
        self.setDefaultsPost(logic, opts);
    }

    /// Disable checking for all options, which includes checking proofs,
    /// models, unsat cores.
    pub fn disableChecking(opts: &mut Options) {
        opts.write_smt().checkUnsatCores = false;
        opts.write_smt().produceProofs = false;
        opts.write_smt().checkProofs = false;
        opts.write_smt().debugCheckModels = false;
        opts.write_smt().checkModels = false;
        opts.write_smt().modelVerify = false;
        opts.write_proof().checkProofSteps = false;
        opts.write_proof().proofLog = false;
    }

    /// Determine whether we will be solving a SyGuS problem.
    fn isSygus(&self, opts: &Options) -> bool {
        if opts.quantifiers().sygus {
            return true;
        }
        if !self.d_isInternalSubsolver
            && (opts.smt().produceAbducts || opts.smt().produceInterpolants)
        {
            // since we are trying to recast as sygus, we assume the input is
            // sygus
            return true;
        }
        false
    }

    /// Determine whether we will be using SyGuS.
    fn usesSygus(&self, opts: &Options) -> bool {
        if self.isSygus(opts) {
            return true;
        }
        if !self.d_isInternalSubsolver && opts.quantifiers().sygusInst {
            // sygus instantiation uses sygus, but it is not a sygus problem
            return true;
        }
        false
    }

    /// Does options enable an input conversion, e.g. solve-bv-as-int?
    /// If this method returns true, then reason is updated with the name of
    /// the option.
    fn usesInputConversion(&self, opts: &Options, reason: &mut String) -> bool {
        if opts.smt().solveRealAsInt {
            reason.push_str("solveRealAsInt");
            return true;
        }
        false
    }

    /// Check if incompatible with incremental mode. Notice this method may
    /// modify the options to ensure that we are compatible with incremental
    /// mode.
    ///
    /// If this method returns true, then the reason why we were incompatible
    /// with proofs is updated in reason, as well as a suggestion for how to
    /// make the options compatible with incremental mode.
    fn incompatibleWithIncremental(
        &self,
        logic: &LogicInfo,
        opts: &mut Options,
        reason: &mut String,
        suggest: &mut String,
    ) -> bool {
        if opts.smt().ackermann {
            reason.push_str("ackermann");
            return true;
        }
        if opts.smt().unconstrainedSimp {
            SET_AND_NOTIFY!(
                self,
                opts,
                smt,
                unconstrainedSimp,
                false,
                "incremental solving"
            );
        }
        if opts.bv().bitblastMode == BitblastMode::EAGER && !logic.isPure(THEORY_BV) {
            reason.push_str("eager bit-blasting in non-QF_BV logic");
            suggest.push_str(&format!(
                "Try --{}={}.",
                crate::options::bv::longName::bitblastMode,
                BitblastMode::LAZY
            ));
            return true;
        }
        if opts.quantifiers().sygusInst {
            if opts.quantifiers().sygusInstWasSetByUser {
                reason.push_str("sygus inst");
                return true;
            }
            SET_AND_NOTIFY!(
                self,
                opts,
                quantifiers,
                sygusInst,
                false,
                "incremental solving"
            );
        }
        false
    }

    /// Check if incompatible with proofs. Notice this method may modify the
    /// options to ensure that we are compatible with proofs.
    /// If this method returns true, then the reason why we were incompatible
    /// with proofs is updated in reason.
    fn incompatibleWithProofs(&self, opts: &mut Options, reason: &mut String) -> bool {
        let isFullPf = opts.smt().proofMode == ProofMode::FULL
            || opts.smt().proofMode == ProofMode::FULL_STRICT;
        if self.isSygus(opts) {
            // we don't support proofs with SyGuS. One issue is that SyGuS
            // evaluation functions are incompatible with our equality proofs.
            // Moreover, enabling proofs for sygus (sub)solvers is irrelevant,
            // since they are not given check-sat queries. Note however that we
            // allow proofs in non-full modes (e.g. unsat cores).
            if isFullPf {
                reason.push_str("sygus");
                return true;
            }
        }
        // If proofs are required and the user did not specify a specific BV
        // solver, we make sure to use the proof producing BITBLAST_INTERNAL
        // solver.
        if isFullPf {
            // this is always set by safe options, ok to silently change
            SET_AND_NOTIFY_IF_NOT_USER_VAL_SYM!(
                self,
                opts,
                bv,
                bvSolver,
                bvSolverWasSetByUser,
                BVSolver::BITBLAST_INTERNAL,
                "proofs"
            );
        }
        if opts.smt().proofMode == ProofMode::FULL_STRICT {
            // these are always disabled by safe options, ok to silently change
            // symmetry breaking does not have proof support
            SET_AND_NOTIFY!(
                self,
                opts,
                uf,
                ufSymmetryBreaker,
                false,
                "full strict proofs"
            );
            // CEGQI with deltas and infinities is not supported
            SET_AND_NOTIFY!(
                self,
                opts,
                quantifiers,
                cegqiMidpoint,
                true,
                "full strict proofs"
            );
            SET_AND_NOTIFY!(
                self,
                opts,
                quantifiers,
                cegqiUseInfInt,
                false,
                "full strict proofs"
            );
            SET_AND_NOTIFY!(
                self,
                opts,
                quantifiers,
                cegqiUseInfReal,
                false,
                "full strict proofs"
            );
            // this is an expert option, ok to silently change
            // shared selectors are not supported
            SET_AND_NOTIFY!(
                self,
                opts,
                datatypes,
                dtSharedSelectors,
                false,
                "full strict proofs"
            );
        }
        false
    }

    /// Check whether we should disable models. The reason is updated if this
    /// returns true.
    fn incompatibleWithModels(&self, opts: &Options, reason: &mut String) -> bool {
        if opts.prop().minisatSimpMode == MinisatSimpMode::ALL {
            reason.push_str("minisat-simplification");
            return true;
        }
        false
    }

    /// Check if incompatible with unsat cores. Notice this method may modify
    /// the options to ensure that we are compatible with unsat cores.
    /// If this method returns true, then the reason why we were incompatible
    /// with proofs is updated in reason.
    ///
    /// eikon: every technique that cvc5 lists here is one that safe mode
    /// never has (above), so this returns false.
    fn incompatibleWithUnsatCores(&self, _opts: &mut Options, _reason: &mut String) -> bool {
        // All techniques that are incompatible with unsat cores are listed
        // here. A preprocessing pass is incompatible with unsat cores if
        // (A) its reasoning is not local, i.e. it may replace an assertion A
        // by A' where A does not imply A', or if it adds new assertions B
        // that are not tautologies, AND
        // (B) it does not track proofs.
        false
    }

    /// Return true if we are using "safe" unsat cores, which disables all
    /// techniques that may interfere with producing correct unsat cores.
    fn safeUnsatCores(&self, opts: &Options) -> bool {
        // whether we want to force safe unsat cores, i.e., if we are in the
        // default ASSUMPTIONS mode, since other ones are experimental
        opts.smt().unsatCoresMode == UnsatCoresMode::ASSUMPTIONS
    }

    /// Check if incompatible with sygus. Notice this method may
    /// modify the options to ensure that we are compatible with sygus.
    /// The output stream reason is similar to above.
    fn incompatibleWithSygus(&self, opts: &Options, reason: &mut String) -> bool {
        // sygus should not be combined with preprocessing passes that convert
        // the input
        self.usesInputConversion(opts, reason)
    }

    /// Check if incompatible with quantified formulas. Notice this method may
    /// modify the options to ensure that we are compatible with quantified
    /// logics. The output stream reason is similar to above.
    fn incompatibleWithQuantifiers(&self, opts: &Options, reason: &mut String) -> bool {
        if opts.smt().ackermann {
            reason.push_str("ackermann");
            return true;
        }
        false
    }

    /// Set defaults pre, which sets all options prior to finalizing the
    /// logic. It is required that any options that impact the finalization
    /// of the logic (finalizeLogic) are set in this method.
    fn setDefaultsPre(&self, opts: &mut Options) {
        // eikon: proofs are checked by default (docs/porting.md, "The rule
        // for `unsat`"); `--no-check-proofs` turns them off. Internal
        // subsolvers keep the checking their creator disabled.
        if !self.d_isInternalSubsolver && !opts.smt().checkProofsWasSetByUser {
            SET_AND_NOTIFY!(self, opts, smt, checkProofs, true, "eikon default");
        }
        // safe options
        if self.base.options().borrow().base().safeMode != SafeMode::UNRESTRICTED {
            // all "experimental" theories that are enabled by default should
            // be disabled here
            SET_AND_NOTIFY!(self, opts, sep, sep, false, "safe options");
            SET_AND_NOTIFY!(self, opts, bags, bags, false, "safe options");
            SET_AND_NOTIFY!(self, opts, ff, ff, false, "safe options");
            SET_AND_NOTIFY!(self, opts, fp, fp, false, "safe options");
            // expert extensions to theories
            SET_AND_NOTIFY!(self, opts, uf, ufHoExp, false, "safe options");
            SET_AND_NOTIFY!(self, opts, uf, ufCardExp, false, "safe options");
            SET_AND_NOTIFY!(self, opts, datatypes, datatypesExp, false, "safe options");
            SET_AND_NOTIFY!(self, opts, arith, arithExp, false, "safe options");
            SET_AND_NOTIFY!(self, opts, sets, relsExp, false, "safe options");
            SET_AND_NOTIFY!(self, opts, sets, setsCardExp, false, "safe options");
            // these are disabled by default but are listed here in case they
            // are enabled by default later
            SET_AND_NOTIFY!(self, opts, fp, fpExp, false, "safe options");
            SET_AND_NOTIFY!(self, opts, arrays, arraysExp, false, "safe options");
            SET_AND_NOTIFY!(self, opts, sets, setsExp, false, "safe options");
            // disable features that have no proof support but are considered
            // regular.
            if self.base.options().borrow().base().safeMode == SafeMode::SAFE {
                // specific options that are disabled
                OPTION_EXCEPTION_IF_NOT!(
                    opts,
                    arith,
                    nlCov,
                    nlCovWasSetByUser,
                    false,
                    "safe options"
                );
                SET_AND_NOTIFY!(self, opts, arith, nlCov, false, "safe options");
                // preprocessing passes converting between Booleans and
                // bit-vectors of width one do not have proof support. Note
                // that setting these options is already disallowed in safe
                // mode since they are marked no_support proofs; bv-to-bool may
                // however be enabled internally, e.g. based on the
                // bv-sat-solver.
                SET_AND_NOTIFY!(self, opts, bv, bitvectorToBool, false, "safe options");
                SET_AND_NOTIFY!(
                    self,
                    opts,
                    bv,
                    boolToBitvector,
                    crate::options::BoolToBVMode::OFF,
                    "safe options"
                );
                // solve-bv-as-int has no proof support, and furthermore
                // enables bv-to-bool in setDefaultsPost. It is already
                // disallowed in safe mode since it is marked no_support
                // proofs; we disable it here to ensure bv-to-bool is not
                // re-enabled if solve-bv-as-int is ever enabled internally.
                SET_AND_NOTIFY!(
                    self,
                    opts,
                    smt,
                    solveBVAsInt,
                    crate::options::SolveBVAsIntMode::OFF,
                    "safe options"
                );
                // never use symmetry breaker, which does not have proofs
                SET_AND_NOTIFY!(self, opts, uf, ufSymmetryBreaker, false, "safe options");
                // proofs not yet supported on main
                SET_AND_NOTIFY!(self, opts, quantifiers, cegqiBv, false, "safe options");
                // class of rewrites in quantifiers we don't have proof support
                // for but is enabled by default
                SET_AND_NOTIFY!(
                    self,
                    opts,
                    quantifiers,
                    varEntEqElimQuant,
                    false,
                    "safe options"
                );
                // if we check proofs, we require that they are checked for
                // completeness, unless the granularity is intentionally set to
                // lower.
                if opts.smt().checkProofs
                    && !opts.proof().checkProofsCompleteWasSetByUser
                    && (!opts.proof().proofGranularityModeWasSetByUser
                        || opts.proof().proofGranularityMode >= ProofGranularityMode::DSL_REWRITE)
                {
                    SET_AND_NOTIFY!(
                        self,
                        opts,
                        proof,
                        checkProofsComplete,
                        true,
                        "safe options with check-proofs"
                    );
                }
                // bv-solver must be bitblast-internal for proofs, note this is
                // set even if proofs are not enabled so that we are
                // consistent.
                SET_AND_NOTIFY!(
                    self,
                    opts,
                    bv,
                    bvSolver,
                    BVSolver::BITBLAST_INTERNAL,
                    "safe options"
                );
            }
        }
        // implied options
        if opts.proof().checkProofsComplete {
            SET_AND_NOTIFY!(self, opts, smt, checkProofs, true, "checkProofsComplete");
        }
        if opts.smt().debugCheckModels {
            SET_AND_NOTIFY!(self, opts, smt, checkModels, true, "debugCheckModels");
        }
        if opts.smt().checkModels || opts.driver().dumpModels {
            SET_AND_NOTIFY!(self, opts, smt, produceModels, true, "check or dump models");
        }
        if opts.smt().checkModels {
            SET_AND_NOTIFY!(self, opts, smt, produceAssignments, true, "checkModels");
        }
        // unsat cores and proofs shenanigans
        if opts.driver().dumpDifficulty {
            SET_AND_NOTIFY!(self, opts, smt, produceDifficulty, true, "dumpDifficulty");
        }
        if opts.smt().checkUnsatCores
            || opts.driver().dumpUnsatCores
            || opts.driver().dumpUnsatCoresLemmas
            || opts.smt().minimalUnsatCores
            || opts.smt().unsatCoresMode != UnsatCoresMode::OFF
        {
            SET_AND_NOTIFY!(
                self,
                opts,
                smt,
                produceUnsatCores,
                true,
                "option requiring unsat cores"
            );
        }
        // Unsat assumptions are computed via the unsat core machinery, but do
        // not require producing unsat cores. If unsat cores are not produced,
        // only the assumptions of check-sat-assuming are passed as assumptions
        // to the SAT solver (see PropEngine::assertInternal).
        if (opts.smt().produceUnsatCores || opts.smt().unsatAssumptions)
            && opts.smt().unsatCoresMode == UnsatCoresMode::OFF
        {
            SET_AND_NOTIFY!(
                self,
                opts,
                smt,
                unsatCoresMode,
                UnsatCoresMode::ASSUMPTIONS,
                "enabling unsat cores"
            );
        }
        // if check-proofs, dump-proofs, dump-unsat-cores-lemmas, or
        // proof-mode=full, then proofs being fully enabled is implied
        if opts.smt().checkProofs
            || opts.driver().dumpProofs
            || opts.driver().dumpUnsatCoresLemmas
            || opts.smt().proofMode == ProofMode::FULL
            || opts.smt().proofMode == ProofMode::FULL_STRICT
        {
            let mut reasonNoProofs = String::new();
            if self.incompatibleWithProofs(opts, &mut reasonNoProofs) {
                throw!(FatalOptionException::new(format!(
                    "{reasonNoProofs} not supported with proofs or unsat cores"
                )));
            }
            SET_AND_NOTIFY!(
                self,
                opts,
                smt,
                produceProofs,
                true,
                "option requiring proofs"
            );
        }

        // this check assumes the user has requested *full* proofs
        if opts.smt().produceProofs {
            // if the user requested proofs, proof mode is (at least) full
            if opts.smt().proofMode < ProofMode::FULL {
                SET_AND_NOTIFY_IF_NOT_USER!(
                    self,
                    opts,
                    smt,
                    proofMode,
                    proofModeWasSetByUser,
                    ProofMode::FULL,
                    "enabling proofs"
                );
            }
            // Default granularity is DSL rewrite if we are intentionally using
            // proofs, otherwise it is MACRO (e.g. if produce unsat cores is
            // true)
            if !opts.proof().proofGranularityModeWasSetByUser
                && opts.proof().proofGranularityMode < ProofGranularityMode::DSL_REWRITE
            {
                SET_AND_NOTIFY!(
                    self,
                    opts,
                    proof,
                    proofGranularityMode,
                    ProofGranularityMode::DSL_REWRITE,
                    "enabling proofs"
                );
            }
            // unsat cores are available due to proofs being enabled, as long
            // as SAT proofs are available
            if opts.smt().unsatCoresMode != UnsatCoresMode::SAT_PROOF
                && opts.smt().proofMode != ProofMode::PP_ONLY
            {
                SET_AND_NOTIFY!(self, opts, smt, produceUnsatCores, true, "enabling proofs");
                // if full proofs are available, use them for unsat cores
                SET_AND_NOTIFY!(
                    self,
                    opts,
                    smt,
                    unsatCoresMode,
                    UnsatCoresMode::SAT_PROOF,
                    "enabling proofs"
                );
            }
        }
        if !opts.smt().produceProofs {
            if opts.smt().proofMode != ProofMode::OFF {
                // if (expert) user set proof mode to something other than off,
                // enable proofs
                SET_AND_NOTIFY!(self, opts, smt, produceProofs, true, "proof mode");
            }
            // if proofs weren't enabled by user, and we are producing
            // difficulty
            if opts.smt().produceDifficulty {
                SET_AND_NOTIFY!(self, opts, smt, produceProofs, true, "produce difficulty");
                // ensure at least preprocessing proofs are enabled
                if opts.smt().proofMode == ProofMode::OFF {
                    SET_AND_NOTIFY_VAL_SYM!(
                        self,
                        opts,
                        smt,
                        proofMode,
                        ProofMode::PP_ONLY,
                        "produce difficulty"
                    );
                }
            }
            // if proofs weren't enabled by user, and we are producing unsat
            // cores
            if opts.smt().unsatCoresMode != UnsatCoresMode::OFF {
                SET_AND_NOTIFY!(self, opts, smt, produceProofs, true, "unsat cores");
                if opts.smt().unsatCoresMode == UnsatCoresMode::SAT_PROOF {
                    // if requested to be based on proofs, we produce
                    // (preprocessing +) SAT proofs
                    SET_AND_NOTIFY_VAL_SYM!(
                        self,
                        opts,
                        smt,
                        proofMode,
                        ProofMode::SAT,
                        "unsat cores SAT proof"
                    );
                } else if opts.smt().proofMode == ProofMode::OFF {
                    // otherwise, we always produce preprocessing proofs
                    SET_AND_NOTIFY_VAL_SYM!(
                        self,
                        opts,
                        smt,
                        proofMode,
                        ProofMode::PP_ONLY,
                        "unsat cores"
                    );
                }
            }
        }
        // upgrade to full strict if safe options
        if opts.smt().produceProofs
            && self.base.options().borrow().base().safeMode == SafeMode::SAFE
            && opts.smt().proofMode == ProofMode::FULL
        {
            SET_AND_NOTIFY_IF_NOT_USER!(
                self,
                opts,
                smt,
                proofMode,
                proofModeWasSetByUser,
                ProofMode::FULL_STRICT,
                "safe options"
            );
        }

        // if unsat cores and unsat assumptions are disabled, then unsat cores
        // mode should be OFF. Similarly for proof mode.
        Assert!(
            (opts.smt().produceUnsatCores || opts.smt().unsatAssumptions)
                == (opts.smt().unsatCoresMode != UnsatCoresMode::OFF)
        );
        Assert!(opts.smt().produceProofs == (opts.smt().proofMode != ProofMode::OFF));

        // if we require disabling options due to proofs, disable them now
        if opts.smt().produceProofs {
            let mut reasonNoProofs = String::new();
            if self.incompatibleWithProofs(opts, &mut reasonNoProofs) {
                throw!(FatalOptionException::new(format!(
                    "{reasonNoProofs} not supported with proofs or unsat cores"
                )));
            }
        }
        if self.d_isInternalSubsolver {
            // these options must be disabled on internal subsolvers, as they
            // are used by the user to rephrase the input.
            //
            // Internal subsolvers do not eliminate subtypes from their
            // assertions (see SolverEngine::eliminateSubtypesForProof), hence
            // they must not eliminate subtypes from their proofs either, or
            // else the assumptions of their proofs would not match their
            // assertions.
            if opts.smt().produceProofs {
                SET_AND_NOTIFY!(
                    self,
                    opts,
                    proof,
                    proofElimSubtypes,
                    false,
                    "internal subsolver"
                );
            }
        }
    }

    /// Finalize the logic based on the options.
    fn finalizeLogic(&self, logic: &mut LogicInfo, opts: &mut Options) {
        if opts.base().incrementalSolving && !opts.prop().satSolverWasSetByUser {
            // use minisat by default if incremental is enabled, due to
            // performance
            SET_AND_NOTIFY_VAL_SYM!(
                self,
                opts,
                prop,
                satSolver,
                SatSolverMode::MINISAT,
                "incremental"
            );
        }
        if opts.quantifiers().sygusInstWasSetByUser {
            if opts.quantifiers().sygusInst && self.isSygus(opts) {
                throw!(FatalOptionException::new(
                    "SyGuS instantiation quantifiers module cannot be enabled for SyGuS inputs."
                ));
            }
        } else if !self.isSygus(opts)
            && logic.isQuantified()
            && (logic.isPure(THEORY_ARITH) && !logic.isLinear() && logic.areIntegersUsed())
            && !opts.base().incrementalSolving
        {
            SET_AND_NOTIFY!(self, opts, quantifiers, sygusInst, true, "logic");
        }

        if opts.bv().bitblastMode == BitblastMode::EAGER {
            if opts.smt().produceModels
                && (logic.isTheoryEnabled(THEORY_ARRAYS) || logic.isTheoryEnabled(THEORY_UF))
            {
                if opts.bv().bitblastModeWasSetByUser || opts.smt().produceModelsWasSetByUser {
                    throw!(FatalOptionException::new(format!(
                        "Eager bit-blasting currently does not support model generation for \
                         the combination of bit-vectors with arrays or uinterpreted functions. \
                         Try --{}={}.",
                        crate::options::bv::longName::bitblastMode,
                        BitblastMode::LAZY
                    )));
                }
                SET_AND_NOTIFY!(
                    self,
                    opts,
                    bv,
                    bitblastMode,
                    BitblastMode::LAZY,
                    "model generation"
                );
            } else if !opts.base().incrementalSolving {
                // if not incremental, we rely on ackermann to eliminate other
                // theories.
                SET_AND_NOTIFY!(self, opts, smt, ackermann, true, "bit-blast eager");
            } else if logic.isQuantified() || !logic.isPure(THEORY_BV) {
                // requested bitblast=eager in incremental mode, must be QF_BV
                // only.
                throw!(FatalOptionException::new(
                    "Eager bit-blasting is only support in incremental mode if the logic is \
                     quantifier-free bit-vectors"
                ));
            }
        }

        // set options about ackermannization
        if opts.smt().ackermann
            && opts.smt().produceModels
            && (logic.isTheoryEnabled(THEORY_ARRAYS) || logic.isTheoryEnabled(THEORY_UF))
        {
            if opts.smt().produceModelsWasSetByUser {
                throw!(FatalOptionException::new(
                    "Ackermannization currently does not support model generation."
                ));
            }
            SET_AND_NOTIFY!(self, opts, smt, ackermann, false, "model generation");
            // we are not relying on ackermann to eliminate theories in this
            // case
            Assert!(opts.bv().bitblastMode != BitblastMode::EAGER);
        }

        if opts.smt().ackermann && logic.isTheoryEnabled(THEORY_UF) {
            *logic = logic.getUnlockedCopy();
            logic.disableTheory(THEORY_UF);
            logic.lock();
        }

        // Set default options associated with strings-exp, which is enabled
        // by default if the logic includes strings. Note that enabling
        // stringExp enables quantifiers in the logic, and enables the bounded
        // integer quantifiers module for processing *only* bounded quantifiers
        // generated by the strings theory. It should not have an impact
        // otherwise.
        if logic.isTheoryEnabled(THEORY_STRINGS)
            && !self.base.options().borrow().strings().stringExpWasSetByUser
        {
            SET_AND_NOTIFY!(
                self,
                opts,
                strings,
                stringExp,
                true,
                "logic including strings"
            );
        }
        // If strings-exp is enabled, we require quantifiers. We also enable
        // them if we are using eager string preprocessing or aggressive
        // regular expression elimination, which may introduce quantified
        // formulas at preprocess time.
        if opts.strings().stringExp && !logic.isQuantified() {
            // We require quantifiers since extended functions reduce using
            // them.
            *logic = logic.getUnlockedCopy();
            logic.enableQuantifiers();
            logic.lock();
            // Note we allow E-matching by default to support combinations of
            // sequences and quantifiers. We also do not enable fmfBound here,
            // which would enable bounded integer instantiation for *all*
            // quantifiers. Instead, the bounded integers module will always
            // process internally generated quantifiers (those marked with
            // InternalQuantAttribute).
        }

        // We now know whether the input uses sygus. Update the logic to
        // incorporate the theories we need internally for handling sygus
        // problems.
        if self.usesSygus(opts) {
            *logic = logic.getUnlockedCopy();
            logic.enableSygus();
            logic.lock();
        }

        // widen the logic
        self.widenLogic(logic, opts);

        // check if we have any options that are not supported with quantified
        // logics
        if logic.isQuantified() {
            let mut reasonNoQuant = String::new();
            if self.incompatibleWithQuantifiers(opts, &mut reasonNoQuant) {
                throw!(FatalOptionException::new(format!(
                    "{reasonNoQuant} not supported in quantified logics."
                )));
            }
        }
    }

    /// Widen logic to theories that are required, since some theories imply
    /// the use of other theories to handle certain operators, e.g. UF to
    /// handle partial functions.
    fn widenLogic(&self, logic: &mut LogicInfo, _opts: &Options) {
        let mut needsUf = false;
        // strings require LIA, UF; widen the logic
        if logic.isTheoryEnabled(THEORY_STRINGS) {
            let mut log = logic.getUnlockedCopy();
            // Strings requires arith for length constraints, and also UF
            needsUf = true;
            if !logic.isTheoryEnabled(THEORY_ARITH) || logic.isDifferenceLogic() {
                let verbose = self.base.verbose(1);
                stream!(
                    &mut *verbose.borrow_mut(),
                    "Enabling linear integer arithmetic because strings are enabled\n"
                );
                log.enableTheory(THEORY_ARITH);
                log.enableIntegers();
                log.arithOnlyLinear();
            } else if !logic.areIntegersUsed() {
                let verbose = self.base.verbose(1);
                stream!(
                    &mut *verbose.borrow_mut(),
                    "Enabling integer arithmetic because strings are enabled\n"
                );
                log.enableIntegers();
            }
            *logic = log;
            logic.lock();
        }
        if (needsUf
            // Arrays, datatypes and sets permit Boolean terms and thus require UF
            || logic.isTheoryEnabled(THEORY_ARRAYS)
            || logic.isTheoryEnabled(THEORY_DATATYPES)
            || logic.isTheoryEnabled(THEORY_SETS)
            // Non-linear arithmetic requires UF to deal with division/mod
            // because their expansion introduces UFs for the division/mod-by-zero
            // case.
            || (logic.isTheoryEnabled(THEORY_ARITH) && !logic.isLinear())
            // If arithmetic and bv are enabled, it is possible to use bv2nat
            // and int2bv, which require the UF theory.
            || (logic.isTheoryEnabled(THEORY_ARITH) && logic.isTheoryEnabled(THEORY_BV)))
            && !logic.isTheoryEnabled(THEORY_UF)
        {
            let mut log = logic.getUnlockedCopy();
            if !needsUf {
                let verbose = self.base.verbose(1);
                stream!(
                    &mut *verbose.borrow_mut(),
                    "Enabling UF because ",
                    &logic.getLogicString(),
                    " requires it.\n"
                );
            }
            log.enableTheory(THEORY_UF);
            *logic = log;
            logic.lock();
        }
    }

    /// Set defaults post, which sets all options after finalizing the logic.
    fn setDefaultsPost(&self, logic: &LogicInfo, opts: &mut Options) {
        SET_AND_NOTIFY!(self, opts, smt, produceAssertions, true, "always enabled");

        // Disable options incompatible with incremental solving, or output an
        // error if enabled explicitly.
        if opts.base().incrementalSolving {
            let mut reasonNoInc = String::new();
            let mut suggestNoInc = String::new();
            if self.incompatibleWithIncremental(logic, opts, &mut reasonNoInc, &mut suggestNoInc) {
                throw!(FatalOptionException::new(format!(
                    "{reasonNoInc} not supported with incremental solving. {suggestNoInc}"
                )));
            }
        }

        // Disable options incompatible with unsat cores or output an error if
        // enabled explicitly
        if opts.smt().unsatCoresMode != UnsatCoresMode::OFF {
            // check if the options are not compatible with unsat cores
            let mut reasonNoUc = String::new();
            if self.incompatibleWithUnsatCores(opts, &mut reasonNoUc) {
                throw!(FatalOptionException::new(format!(
                    "{reasonNoUc} not supported with unsat cores"
                )));
            }
        } else {
            // Turn on unconstrained simplification for QF_AUFBV
            if !opts.smt().unconstrainedSimpWasSetByUser && !opts.base().incrementalSolving {
                // It is also currently incompatible with arithmetic, force the
                // option off.
                let uncSimp = !opts.base().incrementalSolving
                    && !logic.isQuantified()
                    && !opts.smt().produceModels
                    && !opts.smt().produceAssignments
                    && !opts.smt().checkModels
                    && logic.isTheoryEnabled(THEORY_ARRAYS)
                    && logic.isTheoryEnabled(THEORY_BV)
                    && !logic.isTheoryEnabled(THEORY_ARITH);
                SET_AND_NOTIFY_VAL_SYM!(
                    self,
                    opts,
                    smt,
                    unconstrainedSimp,
                    uncSimp,
                    "logic and options"
                );
            }

            // by default, nonclausal simplification is off for QF_SAT
            if !opts.smt().simplificationModeWasSetByUser {
                let qf_sat = logic.isPure(THEORY_BOOL) && !logic.isQuantified();
                // simplification=none works better for SMT LIB benchmarks with
                // quantifiers, not others
                if qf_sat {
                    SET_AND_NOTIFY_VAL_SYM!(
                        self,
                        opts,
                        smt,
                        simplificationMode,
                        SimplificationMode::NONE,
                        "logic"
                    );
                } else {
                    SET_AND_NOTIFY_VAL_SYM!(
                        self,
                        opts,
                        smt,
                        simplificationMode,
                        SimplificationMode::BATCH,
                        "logic"
                    );
                }
            }
        }

        // cases where we need produce models
        if opts.smt().produceAssignments || self.usesSygus(opts) {
            SET_AND_NOTIFY!(
                self,
                opts,
                smt,
                produceModels,
                true,
                "produce assignments or sygus"
            );
        }

        // Set the options for the theoryOf
        if !opts.theory().theoryOfModeWasSetByUser
            && logic.isSharingEnabled()
            && !logic.isTheoryEnabled(THEORY_BV)
            && !logic.isTheoryEnabled(THEORY_STRINGS)
            && !logic.isTheoryEnabled(THEORY_SETS)
            && !(logic.isTheoryEnabled(THEORY_ARITH) && !logic.isLinear() && !logic.isQuantified())
        {
            SET_AND_NOTIFY_VAL_SYM!(
                self,
                opts,
                theory,
                theoryOfMode,
                TheoryOfMode::THEORY_OF_TERM_BASED,
                "logic"
            );
        }

        // If in arrays, set the UF handler to arrays
        if logic.isTheoryEnabled(THEORY_ARRAYS)
            && !opts.quantifiers().finiteModelFind
            && (!logic.isQuantified()
                || (logic.isQuantified() && !logic.isTheoryEnabled(THEORY_UF)))
        {
            self.base.env().setUninterpretedSortOwner(THEORY_ARRAYS);
        } else {
            self.base.env().setUninterpretedSortOwner(THEORY_UF);
        }

        if !opts.smt().simplifyWithCareEnabledWasSetByUser {
            let qf_aufbv = !logic.isQuantified()
                && logic.isTheoryEnabled(THEORY_ARRAYS)
                && logic.isTheoryEnabled(THEORY_UF)
                && logic.isTheoryEnabled(THEORY_BV);
            SET_AND_NOTIFY_VAL_SYM!(self, opts, smt, simplifyWithCareEnabled, qf_aufbv, "logic");
        }
        // Turn off array eager index splitting for QF_AUFLIA
        if !opts.arrays().arraysEagerIndexSplittingWasSetByUser
            && !logic.isQuantified()
            && logic.isTheoryEnabled(THEORY_ARRAYS)
            && logic.isTheoryEnabled(THEORY_UF)
            && logic.isTheoryEnabled(THEORY_ARITH)
        {
            SET_AND_NOTIFY!(
                self,
                opts,
                arrays,
                arraysEagerIndexSplitting,
                false,
                "logic"
            );
        }
        // Turn on multiple-pass non-clausal simplification for QF_AUFBV
        if !opts.smt().repeatSimpWasSetByUser {
            let repeatSimp = !logic.isQuantified()
                && (logic.isTheoryEnabled(THEORY_ARRAYS)
                    && logic.isTheoryEnabled(THEORY_UF)
                    && logic.isTheoryEnabled(THEORY_BV))
                && !self.safeUnsatCores(opts);
            SET_AND_NOTIFY_VAL_SYM!(self, opts, smt, repeatSimp, repeatSimp, "logic");
        }

        // Turn on arith rewrite equalities only for pure arithmetic
        if !opts.arith().arithRewriteEqWasSetByUser {
            let arithRewriteEq =
                logic.isPure(THEORY_ARITH) && logic.isLinear() && !logic.isQuantified();
            SET_AND_NOTIFY_VAL_SYM!(self, opts, arith, arithRewriteEq, arithRewriteEq, "logic");
        }
        if !opts.arith().arithHeuristicPivotsWasSetByUser {
            let mut heuristicPivots: i64 = 5;
            if logic.isPure(THEORY_ARITH) && !logic.isQuantified() {
                if logic.isDifferenceLogic() {
                    heuristicPivots = -1;
                } else if !logic.areIntegersUsed() {
                    heuristicPivots = 0;
                }
            }
            SET_AND_NOTIFY_VAL_SYM!(
                self,
                opts,
                arith,
                arithHeuristicPivots,
                heuristicPivots,
                "logic"
            );
        }
        if !opts.arith().arithPivotThresholdWasSetByUser {
            let mut pivotThreshold: u64 = 2;
            if logic.isPure(THEORY_ARITH) && !logic.isQuantified() && logic.isDifferenceLogic() {
                pivotThreshold = 16;
            }
            SET_AND_NOTIFY_VAL_SYM!(
                self,
                opts,
                arith,
                arithPivotThreshold,
                pivotThreshold,
                "logic"
            );
        }
        if !opts.arith().arithStandardCheckVarOrderPivotsWasSetByUser {
            let mut varOrderPivots: i64 = -1;
            if logic.isPure(THEORY_ARITH) && !logic.isQuantified() {
                varOrderPivots = 200;
            }
            SET_AND_NOTIFY_VAL_SYM!(
                self,
                opts,
                arith,
                arithStandardCheckVarOrderPivots,
                varOrderPivots,
                "logic"
            );
        }
        if logic.isPure(THEORY_ARITH) && !logic.areRealsUsed() {
            SET_AND_NOTIFY!(
                self,
                opts,
                arith,
                nlExtTangentPlanesInterleave,
                true,
                "pure integer logic"
            );
        }
        if !opts.arith().nlRlvAssertBoundsWasSetByUser {
            let val = !logic.isQuantified();
            // use bound inference to determine when bounds are irrelevant only
            // when the logic is quantifier-free
            SET_AND_NOTIFY_VAL_SYM!(
                self,
                opts,
                arith,
                nlRlvAssertBounds,
                val,
                "non-quantified logic"
            );
        }

        // set the default decision mode
        self.setDefaultDecisionMode(logic, opts);

        // set up of central equality engine
        if opts.theory().eeMode == EqEngineMode::CENTRAL {
            // use the arithmetic equality solver by default
            SET_AND_NOTIFY_IF_NOT_USER!(
                self,
                opts,
                arith,
                arithEqSolver,
                arithEqSolverWasSetByUser,
                true,
                "central equality engine"
            );
        }

        // set all defaults in the quantifiers theory, which includes sygus
        self.setDefaultsQuantifiers(logic, opts);

        // Shared selectors are generally not good to combine with standard
        // quantifier techniques e.g. E-matching.
        // We only enable them if SyGuS is enabled.
        if self.isSygus(opts) {
            SET_AND_NOTIFY_IF_NOT_USER!(
                self,
                opts,
                datatypes,
                dtSharedSelectors,
                dtSharedSelectorsWasSetByUser,
                true,
                "SyGuS"
            );
        }

        if opts.prop().minisatSimpMode == MinisatSimpMode::ALL {
            // cannot use minisat variable elimination for logics where a
            // theory solver introduces new literals into the search, or for
            // parametric theories which may introduce Boolean term variables.
            // This includes quantifiers (quantifier instantiation), and the
            // lemma schemas used in non-linear and sets. We also can't use it
            // if models are enabled.
            if logic.isTheoryEnabled(THEORY_SETS)
                || logic.isTheoryEnabled(THEORY_ARRAYS)
                || logic.isTheoryEnabled(THEORY_STRINGS)
                || logic.isTheoryEnabled(THEORY_DATATYPES)
                || logic.isQuantified()
                || opts.smt().produceModels
                || opts.smt().produceAssignments
                || opts.smt().checkModels
                || (logic.isTheoryEnabled(THEORY_ARITH) && !logic.isLinear())
            {
                SET_AND_NOTIFY_IF_NOT_USER_VAL_SYM!(
                    self,
                    opts,
                    prop,
                    minisatSimpMode,
                    minisatSimpModeWasSetByUser,
                    MinisatSimpMode::CLAUSE_ELIM,
                    "non-basic logic"
                );
            }
        }

        // For now, these array theory optimizations do not support
        // model-building
        if opts.smt().produceModels || opts.smt().produceAssignments || opts.smt().checkModels {
            SET_AND_NOTIFY!(self, opts, arrays, arraysOptimizeLinear, false, "models");
        }

        if opts.strings().stringFMF {
            SET_AND_NOTIFY_IF_NOT_USER_VAL_SYM!(
                self,
                opts,
                strings,
                stringProcessLoopMode,
                stringProcessLoopModeWasSetByUser,
                ProcessLoopMode::SIMPLE,
                "strings-fmf"
            );
        }

        // !!! All options that require disabling models go here
        let mut reasonNoModel = String::new();
        if self.incompatibleWithModels(opts, &mut reasonNoModel) {
            let sOptNoModel = reasonNoModel;
            if opts.smt().produceModels {
                if opts.smt().produceModelsWasSetByUser {
                    throw!(FatalOptionException::new(format!(
                        "Cannot use {sOptNoModel} with model generation."
                    )));
                }
                SET_AND_NOTIFY!(self, opts, smt, produceModels, false, &sOptNoModel);
            }
            if opts.smt().produceAssignments {
                if opts.smt().produceAssignmentsWasSetByUser {
                    throw!(FatalOptionException::new(format!(
                        "Cannot use {sOptNoModel} with model generation (produce-assignments)."
                    )));
                }
                SET_AND_NOTIFY!(self, opts, smt, produceAssignments, false, &sOptNoModel);
            }
            if opts.smt().checkModels {
                if opts.smt().checkModelsWasSetByUser {
                    throw!(FatalOptionException::new(format!(
                        "Cannot use {sOptNoModel} with model generation (check-models)."
                    )));
                }
                SET_AND_NOTIFY!(self, opts, smt, checkModels, false, &sOptNoModel);
            }
            if opts.smt().modelVerify {
                // Note we do not throw an exception if this was set by the
                // user, since this option is a best effort attempt at
                // strengthening unknown responses, which we simply disable
                // here.
                SET_AND_NOTIFY!(self, opts, smt, modelVerify, false, &sOptNoModel);
            }
        }

        if opts.bv().bitblastMode == BitblastMode::EAGER
            && !logic.isPure(THEORY_BV)
            && logic.getLogicString() != "QF_UFBV"
        {
            throw!(FatalOptionException::new(
                "Eager bit-blasting does not currently support theory combination with any \
                 theory other than UF. "
            ));
        }

        if logic.isTheoryEnabled(THEORY_ARITH) && logic.areTranscendentalsUsed() {
            SET_AND_NOTIFY_IF_NOT_USER_VAL_SYM!(
                self,
                opts,
                arith,
                nlExt,
                nlExtWasSetByUser,
                NlExtMode::FULL,
                "logic with transcendentals"
            );
        }
        if self.base.isOutputOn(OutputTag::NORMALIZE) {
            SET_AND_NOTIFY!(self, opts, base, preprocessOnly, true, "normalize output");
        }
        if logic.isQuantified() {
            SET_AND_NOTIFY_IF_NOT_USER!(
                self,
                opts,
                arith,
                nlExtInitialSignLemmas,
                nlExtInitialSignLemmasWasSetByUser,
                false,
                "Preemptive lemmas for incremental linearization are disabled when the \
                 logic has quantifiers"
            );
        }
    }

    /// Set defaults related to quantifiers.
    fn setDefaultsQuantifiers(&self, logic: &LogicInfo, opts: &mut Options) {
        if opts.quantifiers().fullSaturateQuant {
            SET_AND_NOTIFY!(
                self,
                opts,
                quantifiers,
                enumInst,
                true,
                "full-saturate-quant"
            );
        }
        // enable MBQI if --mbqi-enum is provided
        if opts.quantifiers().mbqiEnum {
            SET_AND_NOTIFY_IF_NOT_USER!(
                self,
                opts,
                quantifiers,
                mbqi,
                mbqiWasSetByUser,
                true,
                "mbqiEnum"
            );
        }
        if opts.quantifiers().mbqi {
            // MBQI is an alternative to CEGQI/SyQI
            SET_AND_NOTIFY_IF_NOT_USER!(
                self,
                opts,
                quantifiers,
                cegqi,
                cegqiWasSetByUser,
                false,
                "mbqi"
            );
            SET_AND_NOTIFY_IF_NOT_USER!(
                self,
                opts,
                quantifiers,
                sygusInst,
                sygusInstWasSetByUser,
                false,
                "mbqi"
            );
        }

        // now have determined whether fmfBound is on/off
        // apply fmfBound options
        if opts.quantifiers().fmfBound {
            // if bounded integers are set, use no MBQI by default
            SET_AND_NOTIFY_IF_NOT_USER_VAL_SYM!(
                self,
                opts,
                quantifiers,
                fmfMbqiMode,
                fmfMbqiModeWasSetByUser,
                FmfMbqiMode::NONE,
                "fmfBound"
            );
            SET_AND_NOTIFY_IF_NOT_USER_VAL_SYM!(
                self,
                opts,
                quantifiers,
                prenexQuant,
                prenexQuantWasSetByUser,
                PrenexQuantMode::NONE,
                "fmfBound"
            );
        }

        // now, have determined whether finite model find is on/off
        // apply finite model finding options
        if opts.quantifiers().finiteModelFind {
            // apply conservative quantifiers splitting
            SET_AND_NOTIFY_IF_NOT_USER_VAL_SYM!(
                self,
                opts,
                quantifiers,
                quantDynamicSplit,
                quantDynamicSplitWasSetByUser,
                QuantDSplitMode::DEFAULT,
                "finiteModelFind"
            );
            // do not use E-matching by default. For E-matching + FMF, the user
            // should specify --finite-model-find --e-matching.
            SET_AND_NOTIFY_IF_NOT_USER!(
                self,
                opts,
                quantifiers,
                eMatching,
                eMatchingWasSetByUser,
                false,
                "finiteModelFind"
            );
            // instantiate only on last call
            if opts.quantifiers().eMatching {
                SET_AND_NOTIFY_IF_NOT_USER_VAL_SYM!(
                    self,
                    opts,
                    quantifiers,
                    instWhenMode,
                    instWhenModeWasSetByUser,
                    InstWhenMode::LAST_CALL,
                    "finiteModelFind"
                );
            }
        }

        // apply sygus options
        // if we are attempting to rewrite everything to SyGuS, use sygus()
        if self.isSygus(opts) {
            let mut reasonNoSygus = String::new();
            if self.incompatibleWithSygus(opts, &mut reasonNoSygus) {
                throw!(FatalOptionException::new(format!(
                    "{reasonNoSygus} not supported in sygus."
                )));
            }
            // now, set defaults based on sygus
            self.setDefaultsSygus(opts);
        }
        // counterexample-guided instantiation for non-sygus
        // enable if any possible quantifiers with arithmetic, datatypes or
        // bitvectors
        if logic.isQuantified()
            && (logic.isTheoryEnabled(THEORY_ARITH)
                || logic.isTheoryEnabled(THEORY_DATATYPES)
                || logic.isTheoryEnabled(THEORY_BV))
        {
            SET_AND_NOTIFY_IF_NOT_USER!(
                self,
                opts,
                quantifiers,
                cegqi,
                cegqiWasSetByUser,
                true,
                "logic"
            );
            // check whether we should apply full cbqi
            if logic.isPure(THEORY_BV) {
                SET_AND_NOTIFY_IF_NOT_USER!(
                    self,
                    opts,
                    quantifiers,
                    cegqiFullEffort,
                    cegqiFullEffortWasSetByUser,
                    true,
                    "pure BV logic"
                );
            }
        }
        if opts.quantifiers().cegqi && (logic.isPure(THEORY_ARITH) || logic.isPure(THEORY_BV)) {
            SET_AND_NOTIFY_IF_NOT_USER!(
                self,
                opts,
                quantifiers,
                conflictBasedInst,
                conflictBasedInstWasSetByUser,
                false,
                "cegqi pure logic"
            );
            SET_AND_NOTIFY_IF_NOT_USER!(
                self,
                opts,
                quantifiers,
                instNoEntail,
                instNoEntailWasSetByUser,
                false,
                "cegqi pure logic"
            );
            // only instantiation should happen at last call when model is
            // avaiable
            SET_AND_NOTIFY_IF_NOT_USER_VAL_SYM!(
                self,
                opts,
                quantifiers,
                instWhenMode,
                instWhenModeWasSetByUser,
                InstWhenMode::LAST_CALL,
                "cegqi pure logic"
            );
        }
        // implied options...
        if opts.quantifiers().cbqiModeWasSetByUser {
            SET_AND_NOTIFY!(
                self,
                opts,
                quantifiers,
                conflictBasedInst,
                true,
                "cbqi option"
            );
        }
        if !logic.isTheoryEnabled(THEORY_DATATYPES) {
            SET_AND_NOTIFY_VAL_SYM!(
                self,
                opts,
                quantifiers,
                quantDynamicSplit,
                QuantDSplitMode::NONE,
                "non-datatypes logic"
            );
        }
    }

    /// Set defaults related to SyGuS, called when we are solving a SyGuS
    /// problem.
    fn setDefaultsSygus(&self, opts: &mut Options) {
        SET_AND_NOTIFY!(self, opts, quantifiers, sygus, true, "enabling sygus");
        // must use Ferrante/Rackoff for real arithmetic
        SET_AND_NOTIFY!(self, opts, quantifiers, cegqiMidpoint, true, "sygus");
        // must disable cegqi-bv since it may introduce witness terms, which
        // cannot appear in synthesis solutions
        SET_AND_NOTIFY_IF_NOT_USER!(
            self,
            opts,
            quantifiers,
            cegqiBv,
            cegqiBvWasSetByUser,
            false,
            "sygus"
        );
        if opts.quantifiers().sygusRepairConst {
            SET_AND_NOTIFY_IF_NOT_USER!(
                self,
                opts,
                quantifiers,
                cegqi,
                cegqiWasSetByUser,
                true,
                "sygusRepairConst"
            );
        }
        // counterexample-guided instantiation for sygus
        SET_AND_NOTIFY_IF_NOT_USER_VAL_SYM!(
            self,
            opts,
            quantifiers,
            cegqiSingleInvMode,
            cegqiSingleInvModeWasSetByUser,
            CegqiSingleInvMode::USE,
            "sygus"
        );
        SET_AND_NOTIFY_IF_NOT_USER!(
            self,
            opts,
            quantifiers,
            conflictBasedInst,
            conflictBasedInstWasSetByUser,
            false,
            "sygus"
        );
        SET_AND_NOTIFY_IF_NOT_USER!(
            self,
            opts,
            quantifiers,
            instNoEntail,
            instNoEntailWasSetByUser,
            false,
            "sygus"
        );
        // should use full effort cbqi for single invocation and repair const
        SET_AND_NOTIFY_IF_NOT_USER!(
            self,
            opts,
            quantifiers,
            cegqiFullEffort,
            cegqiFullEffortWasSetByUser,
            true,
            "sygus"
        );
        // Whether we must use "basic" sygus algorithms. A non-basic sygus
        // algorithm is one that is specialized for returning a single
        // solution. Non-basic sygus algorithms currently include the PBE
        // solver, UNIF+PI, static template inference for invariant synthesis,
        // and single invocation techniques.
        let mut reqBasicSygus = false;
        if opts.smt().produceAbducts {
            // if doing abduction, we should filter strong solutions
            SET_AND_NOTIFY_IF_NOT_USER_VAL_SYM!(
                self,
                opts,
                quantifiers,
                sygusFilterSolMode,
                sygusFilterSolModeWasSetByUser,
                SygusFilterSolMode::STRONG,
                "produceAbducts"
            );
            // we must use basic sygus algorithms, since e.g. we require
            // checking a sygus side condition for consistency with axioms.
            reqBasicSygus = true;
        }
        if opts.quantifiers().sygusStream || opts.base().incrementalSolving {
            // Streaming and incremental mode are incompatible with techniques
            // that focus the search towards finding a single solution.
            reqBasicSygus = true;
        }
        // Now, disable options for non-basic sygus algorithms, if necessary.
        if reqBasicSygus {
            SET_AND_NOTIFY_IF_NOT_USER!(
                self,
                opts,
                quantifiers,
                sygusUnifPbe,
                sygusUnifPbeWasSetByUser,
                false,
                "basic sygus"
            );
            SET_AND_NOTIFY_IF_NOT_USER_VAL_SYM!(
                self,
                opts,
                quantifiers,
                sygusUnifPi,
                sygusUnifPiWasSetByUser,
                SygusUnifPiMode::NONE,
                "basic sygus"
            );
            SET_AND_NOTIFY_IF_NOT_USER_VAL_SYM!(
                self,
                opts,
                quantifiers,
                sygusInvTemplMode,
                sygusInvTemplModeWasSetByUser,
                SygusInvTemplMode::NONE,
                "basic sygus"
            );
            SET_AND_NOTIFY_IF_NOT_USER_VAL_SYM!(
                self,
                opts,
                quantifiers,
                cegqiSingleInvMode,
                cegqiSingleInvModeWasSetByUser,
                CegqiSingleInvMode::NONE,
                "basic sygus"
            );
        }
        // do not miniscope
        SET_AND_NOTIFY_IF_NOT_USER_VAL_SYM!(
            self,
            opts,
            quantifiers,
            miniscopeQuant,
            miniscopeQuantWasSetByUser,
            MiniscopeQuantMode::OFF,
            "sygus"
        );
        // do not do macros
        SET_AND_NOTIFY_IF_NOT_USER!(
            self,
            opts,
            quantifiers,
            macrosQuant,
            macrosQuantWasSetByUser,
            false,
            "sygus"
        );
    }

    /// Set default decision mode
    fn setDefaultDecisionMode(&self, logic: &LogicInfo, opts: &mut Options) {
        // Set decision mode based on logic (if not set by user)
        if opts.decision().decisionModeWasSetByUser {
            return;
        }
        let mut decMode =
            // anything that uses sygus uses internal
            if self.usesSygus(opts) {
                DecisionMode::INTERNAL
            } else if logic.hasEverything() {
                // ALL or its supersets
                DecisionMode::JUSTIFICATION
            } else if
            // QF_AUFBV or QF_ABV or QF_UFBV
            (!logic.isQuantified()
                && (logic.isTheoryEnabled(THEORY_ARRAYS) || logic.isTheoryEnabled(THEORY_UF))
                && logic.isTheoryEnabled(THEORY_BV))
                // QF_AUFLIA (and may be ends up enabling QF_AUFLRA?)
                || (!logic.isQuantified()
                    && logic.isTheoryEnabled(THEORY_ARRAYS)
                    && logic.isTheoryEnabled(THEORY_UF)
                    && logic.isTheoryEnabled(THEORY_ARITH))
                // QF_LRA
                || (!logic.isQuantified()
                    && logic.isPure(THEORY_ARITH)
                    && logic.isLinear()
                    && !logic.isDifferenceLogic()
                    && !logic.areIntegersUsed())
                // Quantifiers
                || logic.isQuantified()
                // Strings
                || logic.isTheoryEnabled(THEORY_STRINGS)
            {
                DecisionMode::JUSTIFICATION
            } else {
                DecisionMode::INTERNAL
            };

        let stoponly =
            // ALL or its supersets
            if logic.hasEverything() || logic.isTheoryEnabled(THEORY_STRINGS) {
                false
            } else {
                // QF_AUFLIA
                (!logic.isQuantified()
                    && logic.isTheoryEnabled(THEORY_ARRAYS)
                    && logic.isTheoryEnabled(THEORY_UF)
                    && logic.isTheoryEnabled(THEORY_ARITH))
                    // QF_LRA
                    || (!logic.isQuantified()
                        && logic.isPure(THEORY_ARITH)
                        && logic.isLinear()
                        && !logic.isDifferenceLogic()
                        && !logic.areIntegersUsed())
            };

        if stoponly {
            if decMode == DecisionMode::JUSTIFICATION {
                decMode = DecisionMode::STOPONLY;
            } else {
                Assert!(decMode == DecisionMode::INTERNAL);
            }
        }
        SET_AND_NOTIFY_VAL_SYM!(self, opts, decision, decisionMode, decMode, "logic");
    }

    /// Notify that we are modifying option x to val due to reason.
    fn notifyModifyOption(&self, x: &str, val: &str, reason: &str) {
        let verbose = self.base.verbose(1);
        stream!(
            &mut *verbose.borrow_mut(),
            "SetDefaults: setting ",
            x,
            " to ",
            val
        );
        if !reason.is_empty() {
            stream!(&mut *verbose.borrow_mut(), " due to ", reason);
        }
        stream!(&mut *verbose.borrow_mut(), "\n");
        // don't print -o options-auto for internal subsolvers
        if !self.d_isInternalSubsolver && self.base.isOutputOn(OutputTag::OPTIONS_AUTO) {
            let out = self.base.output(OutputTag::OPTIONS_AUTO);
            let mut out = out.borrow_mut();
            stream!(&mut *out, "(options-auto", " ", x, " ", val);
            if !reason.is_empty() {
                stream!(&mut *out, " :reason \"", reason, "\"");
            }
            stream!(&mut *out, ")\n");
        }
    }
}
