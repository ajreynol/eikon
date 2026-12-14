//! Port of src/theory/smt_engine_subsolver.{h,cpp}.
//!
//! Utilities for initializing subsolvers (copies of SolverEngine) during
//! solving.
//!
//! eikon: `SubsolverSetupInfo` holds copies of the options and the logic,
//! where cvc5's holds references to them (docs/porting.md, "Where Rust
//! forces a difference"), and the parent's resource manager as a `Weak`. A
//! `std::unique_ptr<SolverEngine>&` that the functions reset is an
//! `&mut Option<Rc<SolverEngine>>`. Overloads take a suffix:
//! `initializeSubsolver_env`, `checkWithSubsolver_smte`,
//! `checkWithSubsolver_vars` and `getUnsatCoreFromSubsolver_all`; trailing
//! default parameters are `Option`s. Left out, as safe mode excludes
//! separation logic (docs/porting.md, "Safe mode decides the scope"): the
//! heap types of the setup info, and the declaration of the heap in a new
//! subsolver.

use std::rc::{Rc, Weak};

use crate::expr::node::Node;
use crate::options::options::Options;
use crate::smt::env::Env;
use crate::smt::solver_engine::SolverEngine;
use crate::theory::logic_info::LogicInfo;
use crate::util::hash::HashSet;
use crate::util::resource_manager::ResourceManager;
use crate::util::result::{Result, Status};
use crate::{Assert, Kind, NodeManager, UnknownExplanation};

/// This struct packages the information that is necessary to setup a
/// subsolver.
pub struct SubsolverSetupInfo {
    /// The options of the subsolver
    pub d_opts: Options,
    /// The logic info of the subsolver
    pub d_logicInfo: LogicInfo,
    /// The resource manager of the parent solver, if any. Termination
    /// requests of the parent solver also terminate the subsolver.
    pub d_parentRm: Option<Weak<ResourceManager>>,
}

impl SubsolverSetupInfo {
    /// Construct the info from explicit arguments
    pub fn new(
        opts: &Options,
        logicInfo: &LogicInfo,
        parentRm: Option<&Rc<ResourceManager>>,
    ) -> Self {
        let mut d_opts = Options::default();
        d_opts.copyValues(opts);
        Self {
            d_opts,
            d_logicInfo: logicInfo.clone(),
            d_parentRm: parentRm.map(Rc::downgrade),
        }
    }

    /// Construct the info from Env
    pub fn new_env(env: &Env) -> Self {
        Self::new(
            &env.getOptions().borrow(),
            &env.getLogicInfo(),
            Some(&env.getResourceManager()),
        )
    }

    /// Construct from env, but with options replaced
    pub fn new_env_opts(env: &Env, opts: &Options) -> Self {
        Self::new(opts, &env.getLogicInfo(), Some(&env.getResourceManager()))
    }
}

/// optimization: try to rewrite to constant
fn quickCheck(query: &Node) -> Result {
    if query.isConst() {
        if !*query.getConst::<bool>() {
            return Result::new(Status::UNSAT, None);
        } else {
            return Result::new(Status::SAT, None);
        }
    }
    Result::new_unknown(
        Status::UNKNOWN,
        UnknownExplanation::REQUIRES_FULL_CHECK,
        None,
    )
}

/// This function initializes the smt engine smte to check the satisfiability
/// of a subformula, which is typically done as a subsolver.
///
/// @param nm The node manager
/// @param smte The smt engine pointer to initialize
/// @param info The setup info, which determines the options and the logic
/// of the subsolver
/// @param needsTimeout Whether we would like to set a timeout
/// @param timeout The timeout (in milliseconds)
pub fn initializeSubsolver(
    nm: &NodeManager,
    smte: &mut Option<Rc<SolverEngine>>,
    info: &SubsolverSetupInfo,
    needsTimeout: Option<bool>,
    timeout: Option<u64>,
) {
    let needsTimeout = needsTimeout.unwrap_or(false);
    let timeout = timeout.unwrap_or(0);
    *smte = Some(SolverEngine::new(nm, Some(&info.d_opts)));
    let smte = smte.as_ref().expect("made above");
    smte.setIsInternalSubsolver();
    smte.setLogic(&info.d_logicInfo);
    // termination requests of the parent solver also apply to the subsolver
    smte.getResourceManager().setParent(info.d_parentRm.clone());
    // set the options
    if needsTimeout {
        smte.setTimeLimit(timeout);
    }
}

/// Version that uses the options and logic info of the given environment.
pub fn initializeSubsolver_env(
    smte: &mut Option<Rc<SolverEngine>>,
    env: &Env,
    needsTimeout: Option<bool>,
    timeout: Option<u64>,
) {
    let ssi = SubsolverSetupInfo::new_env(env);
    initializeSubsolver(&env.getNodeManager(), smte, &ssi, needsTimeout, timeout);
}

/// This returns the result of checking the satisfiability of formula query
/// using the subsolver smte, initialized as above.
///
/// If necessary, smte is initialized to the SMT engine that checked its
/// satisfiability.
pub fn checkWithSubsolver_smte(
    smte: &mut Option<Rc<SolverEngine>>,
    query: &Node,
    info: &SubsolverSetupInfo,
    needsTimeout: Option<bool>,
    timeout: Option<u64>,
) -> Result {
    Assert!(query.getType(None).isBoolean());
    let r = quickCheck(query);
    if !r.isUnknown() {
        return r;
    }
    initializeSubsolver(&query.getNodeManager(), smte, info, needsTimeout, timeout);
    let smte = smte.as_ref().expect("made by initializeSubsolver");
    smte.assertFormula(query);
    smte.checkSat()
}

/// This returns the result of checking the satisfiability of formula query.
///
/// In contrast to above, this is used if the user of this method is not
/// concerned with the state of the SMT engine after the check.
///
/// @param query The query to check
/// @param info The setup info, which determines the options and the logic
/// of the subsolver
/// @param needsTimeout Whether we would like to set a timeout
/// @param timeout The timeout (in milliseconds)
pub fn checkWithSubsolver(
    query: &Node,
    info: &SubsolverSetupInfo,
    needsTimeout: Option<bool>,
    timeout: Option<u64>,
) -> Result {
    let vars: Vec<Node> = Vec::new();
    let mut modelVals: Vec<Node> = Vec::new();
    checkWithSubsolver_vars(query, &vars, &mut modelVals, info, needsTimeout, timeout)
}

/// This returns the result of checking the satisfiability of formula query.
/// Additionally, if the query is satisfiable, it adds the model values for
/// vars into modelVars.
///
/// @param query The query to check
/// @param vars The variables we are interesting in getting a model for.
/// @param modelVals A vector storing the model values of variables in vars.
/// @param info The setup info, which determines the options and the logic
/// of the subsolver
/// @param needsTimeout Whether we would like to set a timeout
/// @param timeout The timeout (in milliseconds)
pub fn checkWithSubsolver_vars(
    query: &Node,
    vars: &[Node],
    modelVals: &mut Vec<Node>,
    info: &SubsolverSetupInfo,
    needsTimeout: Option<bool>,
    timeout: Option<u64>,
) -> Result {
    Assert!(query.getType(None).isBoolean());
    Assert!(modelVals.is_empty());
    // ensure clear
    modelVals.clear();
    let mut r = quickCheck(query);
    if !r.isUnknown() {
        if r.getStatus() == Status::SAT {
            // default model
            for v in vars {
                modelVals.push(NodeManager::mkGroundTerm(&v.getType(None)));
            }
        }
        return r;
    }
    let mut smte: Option<Rc<SolverEngine>> = None;
    initializeSubsolver(
        &query.getNodeManager(),
        &mut smte,
        info,
        needsTimeout,
        timeout,
    );
    let smte = smte.expect("made by initializeSubsolver");
    smte.assertFormula(query);
    r = smte.checkSat();
    if r.getStatus() == Status::SAT || r.getStatus() == Status::UNKNOWN {
        for v in vars {
            let val = smte.getValue(v, None);
            modelVals.push(val);
        }
    }
    r
}

//--------------- utilities

/// Assert formulas to subsolver, where defs are the formulas that are
/// function definitions (which are given to the subsolver as definitions,
/// when they are ordinary), and removed are the formulas to exclude.
pub fn assertToSubsolver(
    subsolver: &SolverEngine,
    core: &[Node],
    defs: &HashSet<Node>,
    removed: &HashSet<Node>,
) {
    for f in core {
        // check if it is excluded
        if removed.contains(f) {
            continue;
        }
        // check if it is an ordinary function definition
        if defs.contains(f) && f.getKind() == Kind::EQUAL && f[0].isVar() {
            subsolver.defineFunction_lambda(&Node::from(&f[0]), &Node::from(&f[1]), None);
            continue;
        }
        subsolver.assertFormula(f);
    }
}

/// Get model from subsolver smt, the values of vars in its current model
/// are added to vals.
pub fn getModelFromSubsolver(smt: &SolverEngine, vars: &[Node], vals: &mut Vec<Node>) {
    for v in vars {
        let mv = smt.getValue(v, None);
        vals.push(mv);
    }
}

/// Get unsat core from subsolver smt, adding the formulas of its unsat
/// core that are not in queryAsserts to uasserts.
///
/// @return true if the unsat core contains a formula of queryAsserts.
pub fn getUnsatCoreFromSubsolver(
    smt: &SolverEngine,
    queryAsserts: &HashSet<Node>,
    uasserts: &mut Vec<Node>,
) -> bool {
    let uc = smt.getUnsatCore();
    let mut hasQuery = false;
    for uassert in uc.iter() {
        if queryAsserts.contains(uassert) {
            hasQuery = true;
            continue;
        }
        uasserts.push(uassert.clone());
    }
    hasQuery
}

/// Same as above, without query assertions.
pub fn getUnsatCoreFromSubsolver_all(smt: &SolverEngine, uasserts: &mut Vec<Node>) {
    let queryAsserts: HashSet<Node> = HashSet::default();
    getUnsatCoreFromSubsolver(smt, &queryAsserts, uasserts);
}
