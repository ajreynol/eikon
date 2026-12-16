//! Port of src/theory/quantifiers/expr_miner.{h,cpp}.
//!
//! expr_miner
//!
//! eikon: `ExprMiner` declares virtual methods, so it is a trait, with its
//! members in `ExprMiner_data` (docs/porting.md, "Inheritance and virtual
//! methods"). Its version of `initialize`, which the candidate rewrite
//! database calls in its own, is the function `ExprMiner_initialize`. The
//! synthesis finder that owns the miners points to the current one, so they
//! live in `Rc`s and their methods take `&self`, with their state in
//! `RefCell`s; the sampler, which the miner's owner owns, is kept by a
//! `Weak` (docs/porting.md, "Mutual references"). The `SolverEngine` that
//! `initializeChecker` makes is an `Option<Rc<SolverEngine>>`, as
//! `initializeSubsolver` makes it.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::ostream::stringstream;
use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::solver_engine::SolverEngine;
use crate::theory::quantifiers::sygus_sampler::SygusSampler;
use crate::theory::smt_engine_subsolver::{SubsolverSetupInfo, initializeSubsolver};
use crate::util::result::{Result, Status};
use crate::{Assert, stream};

/// Expression miner
///
/// This is a virtual base class for modules that "mines" certain information
/// from (enumerated) expressions. This includes:
/// - candidate rewrite rules (find-synth :rewrite)
/// - unsound rewrite rules (find-synth :rewrite_unsound)
/// - queries (find-synth :query)
pub trait ExprMiner {
    fn ExprMiner_data(&self) -> &ExprMiner_data;

    /// initialize
    ///
    /// This initializes this expression miner. The argument vars indicates
    /// the free variables of terms that will be added to this class. The
    /// argument sampler gives an (optional) pointer to a sampler, which is
    /// used to sample tuples of valuations of these variables.
    fn initialize(&self, vars: &[Node], ss: Option<&Rc<SygusSampler>>) {
        ExprMiner_initialize(self, vars, ss);
    }

    /// add term
    ///
    /// This registers term n with this expression miner, and adds expressions
    /// found (e.g. rewrites, queries) to found.
    fn addTerm(&self, n: &Node, found: &mut Vec<Node>) -> bool;

    /// convert
    fn convertToSkolem(&self, n: &Node) -> Node {
        let d = self.ExprMiner_data();
        if d.d_skolems.borrow().is_empty() {
            let vars = d.d_vars.borrow().clone();
            for v in &vars {
                let mut ss = stringstream::new();
                stream!(&mut ss, "k_", v);
                let sk = NodeManager::mkDummySkolem(&ss.str(), &v.getType(None), None);
                d.d_skolems.borrow_mut().push(sk.clone());
                d.d_fv_to_skolem.borrow_mut().insert(v.clone(), sk);
            }
        }
        n.substitute_iter(&d.d_vars.borrow(), &d.d_skolems.borrow(), None)
    }

    /// initialize checker
    ///
    /// This function initializes the smt engine smte to check the
    /// satisfiability of the argument "query", which is a formula whose free
    /// variables (of kind BOUND_VARIABLE) are a subset of d_vars.
    fn initializeChecker(
        &self,
        checker: &mut Option<Rc<SolverEngine>>,
        query: &Node,
        info: &SubsolverSetupInfo,
    ) {
        let d = self.ExprMiner_data();
        Assert!(!query.isNull());
        let (wasSetByUser, timeout) = {
            let options = d.base.options();
            let options = options.borrow();
            (
                options.quantifiers().sygusExprMinerCheckTimeoutWasSetByUser,
                options.quantifiers().sygusExprMinerCheckTimeout,
            )
        };
        initializeSubsolver(
            &d.base.nodeManager(),
            checker,
            info,
            Some(wasSetByUser),
            Some(timeout),
        );
        // Convert bound variables to skolems. This ensures the satisfiability
        // check is ground.
        let squery = self.convertToSkolem(query);
        checker
            .as_ref()
            .expect("made by initializeSubsolver")
            .assertFormula(&squery);
    }

    /// Run the satisfiability check on query and return the result
    /// (sat/unsat/unknown).
    ///
    /// In contrast to the above method, this call should be used for cases
    /// where the model for the query is not important.
    fn doCheck(&self, query: &Node, info: &SubsolverSetupInfo) -> Result {
        let d = self.ExprMiner_data();
        let queryr = d.base.rewrite(query);
        if queryr.isConst() {
            if !*queryr.getConst::<bool>() {
                return Result::new(Status::UNSAT, None);
            } else {
                return Result::new(Status::SAT, None);
            }
        }
        let mut smte: Option<Rc<SolverEngine>> = None;
        self.initializeChecker(&mut smte, query, info);
        smte.expect("made by initializeChecker").checkSat()
    }
}

/// `ExprMiner::initialize`, which the miners that override it call.
pub fn ExprMiner_initialize<M: ExprMiner + ?Sized>(
    this: &M,
    vars: &[Node],
    ss: Option<&Rc<SygusSampler>>,
) {
    let d = this.ExprMiner_data();
    *d.d_sampler.borrow_mut() = ss.map(Rc::downgrade);
    d.d_vars.borrow_mut().extend(vars.iter().cloned());
}

pub struct ExprMiner_data {
    pub(crate) base: EnvObj,
    /// the set of variables used by this class
    pub(crate) d_vars: RefCell<Vec<Node>>,
    /// The set of skolems corresponding to the above variables. These are
    /// used during initializeChecker so that query (which may contain free
    /// variables) is converted to a formula without free variables.
    pub(crate) d_skolems: RefCell<Vec<Node>>,
    /// pointer to the sygus sampler object we are using
    pub(crate) d_sampler: RefCell<Option<Weak<SygusSampler>>>,
    /// Maps to skolems for each free variable based on d_vars/d_skolems.
    pub(crate) d_fv_to_skolem: RefCell<BTreeMap<Node, Node>>,
}

impl ExprMiner_data {
    pub fn new(env: &Rc<Env>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_vars: RefCell::new(Vec::new()),
            d_skolems: RefCell::new(Vec::new()),
            d_sampler: RefCell::new(None),
            d_fv_to_skolem: RefCell::new(BTreeMap::new()),
        }
    }
}

/// Identity expression miner
pub struct ExprMinerId {
    base: ExprMiner_data,
}

impl ExprMinerId {
    pub fn new(env: &Rc<Env>) -> Self {
        Self {
            base: ExprMiner_data::new(env),
        }
    }
}

impl ExprMiner for ExprMinerId {
    fn ExprMiner_data(&self) -> &ExprMiner_data {
        &self.base
    }

    /// Returns true and adds n to found
    fn addTerm(&self, n: &Node, found: &mut Vec<Node>) -> bool {
        found.push(n.clone());
        true
    }
}
