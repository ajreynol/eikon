//! Port of src/theory/quantifiers/sygus/sygus_repair_const.{h,cpp}.
//!
//! Utility class for repairing constants in sygus solutions.
//!
//! eikon: the methods take `&self`, with what they change in `Cell`s and
//! `RefCell`s; the sygus term database is an `Rc`. The subsolver's logic
//! has no separation logic types, which safe mode excludes. The `Trace`
//! statements, and the code under `TraceIsOn`, are not ported.
//!
//! Left out: `d_unsatQueries`, a set that cvc5 fills with the queries found
//! unsatisfiable and never reads (docs/cvc5-changes.md, "Code that nothing
//! reaches"). `--cegqi-all` is expert and off, so
//! `CegInstantiator::isCbqiQuant` takes no second argument.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::Rc;

use crate::expr::dtype_cons::DTypeConstructor;
use crate::expr::kind::Kind;
use crate::expr::metakind::metakind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm as expr;
use crate::expr::skolem_manager::SkolemManager;
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::solver_engine::SolverEngine;
use crate::theory::datatypes::theory_datatypes_utils as dt_utils;
use crate::theory::logic_info::LogicInfo;
use crate::theory::quantifiers::cegqi::ceg_instantiator::CegInstantiator;
use crate::theory::quantifiers::cegqi::ceg_utils::CegHandledStatus;
use crate::theory::quantifiers::sygus::term_database_sygus::TermDbSygus;
use crate::theory::smt_engine_subsolver::{SubsolverSetupInfo, initializeSubsolver};
use crate::util::hash::{HashMap, HashSet};
use crate::util::result::Status;
use crate::{Assert, AssertEqual};

/// SygusRepairConst
///
/// This module is used to repair portions of candidate solutions. In
/// particular, given a synthesis conjecture:
///   exists f. forall x. P( f, x )
/// and a candidate solution f = \x. t[x,c] where c are constants, this
/// function checks whether there exists a term of the form \x. t[x,c'] for
/// some constants c' such that:
///   forall x. P( (\x. t[x,c']), x )  [***]
/// is satisfiable, where notice that the above formula after beta-reduction
/// may be one in pure first-order logic in a decidable theory (say linear
/// arithmetic). To check this, we invoke a separate instance of the SMT
/// engine within repairSolution(...) below, which if satisfiable gives us
/// the valuation for c'.
pub struct SygusRepairConst {
    base: EnvObj,
    /// pointer to the sygus term database of d_qe
    d_tds: Rc<TermDbSygus>,
    /// The "base instantiation" of the deep embedding form of the synthesis
    /// conjecture associated with this class, see CegConjecture::d_base_inst.
    d_base_inst: RefCell<Node>,
    /// whether any sygus type for the candidate variables of d_base_inst (the
    /// syntactic restrictions) allows all constants. If this flag is false,
    /// then all calls to repairSolution trivially fail.
    d_allow_constant_grammar: Cell<bool>,
    /// list of queries that we have tried
    d_queries: RefCell<HashSet<Node>>,
}

impl SygusRepairConst {
    pub fn new(env: &Rc<Env>, tds: &Rc<TermDbSygus>) -> Self {
        SygusRepairConst {
            base: EnvObj::new(env),
            d_tds: tds.clone(),
            d_base_inst: RefCell::new(Node::null()),
            d_allow_constant_grammar: Cell::new(false),
            d_queries: RefCell::new(HashSet::default()),
        }
    }

    /// initialize
    ///
    /// Initialize this class with the base instantiation (body) of the sygus
    /// conjecture (see SynthConjecture::d_base_inst) and its candidate
    /// variables (see SynthConjecture::d_candidates).
    pub fn initialize(&self, base_inst: &Node, candidates: &[Node]) {
        *self.d_base_inst.borrow_mut() = base_inst.clone();

        // compute whether there are "allow all constant" types in the
        // variables of q
        let mut tprocessed: BTreeMap<TypeNode, bool> = BTreeMap::new();
        for v in candidates {
            let tn = v.getType(None);
            // do the type traversal of the sygus type
            self.registerSygusType(&tn, &mut tprocessed);
        }
    }

    // recursion depth bounded by number of types in grammar (small)
    fn registerSygusType(&self, tn: &TypeNode, tprocessed: &mut BTreeMap<TypeNode, bool>) {
        if !tprocessed.contains_key(tn) {
            tprocessed.insert(tn.clone(), true);
            if !tn.isDatatype() {
                // may have recursed to a non-datatype, e.g. in the case that
                // we have "any constant" constructors
                return;
            }
            let dt = tn.getDType();
            if !dt.isSygus() {
                // may have recursed to a non-sygus-datatype
                return;
            }
            // check if this datatype allows all constants
            if dt.getSygusAllowConst() {
                self.d_allow_constant_grammar.set(true);
            }
            for i in 0..dt.getNumConstructors() {
                let dtc: Rc<DTypeConstructor> = dt.index(i);
                // recurse on all subfields
                for j in 0..dtc.getNumArgs() {
                    let tnc = self.d_tds.getArgType(&dtc, j as u32);
                    self.registerSygusType(&tnc, tprocessed);
                }
            }
        }
    }

    /// repair solution
    ///
    /// This is called with input that is a solution for the candidate
    /// variables of the synthesis conjecture, and it calls the version of
    /// this function below with the conjecture d_base_inst.
    pub fn repairSolution(
        &self,
        candidates: &[Node],
        candidate_values: &[Node],
        repair_cv: &mut Vec<Node>,
    ) -> bool {
        let base_inst = self.d_base_inst.borrow().clone();
        self.repairSolution_body(&base_inst, candidates, candidate_values, repair_cv)
    }

    /// Repair solution, as above, where sygusBody is the body of the deep
    /// embedding form of the synthesis conjecture.
    ///
    /// If this function returns true, then this function adds to repair_cv
    /// a set of values for candidates, which are guaranteed to satisfy the
    /// synthesis conjecture.
    pub fn repairSolution_body(
        &self,
        sygusBody: &Node,
        candidates: &[Node],
        candidate_values: &[Node],
        repair_cv: &mut Vec<Node>,
    ) -> bool {
        Assert!(candidates.len() == candidate_values.len());

        // if no grammar type allows constants, no repair is possible
        if !self.isActive() {
            return false;
        }
        let mut candidate_skeletons: Vec<Node> = Vec::new();
        let mut free_var_count: BTreeMap<TypeNode, usize> = BTreeMap::new();
        let mut sk_vars: Vec<Node> = Vec::new();
        for cv in candidate_values {
            let skeleton = self.getSkeleton(cv, &mut free_var_count, &mut sk_vars);
            AssertEqual!(skeleton.getType(None), cv.getType(None));
            candidate_skeletons.push(skeleton);
        }

        if sk_vars.is_empty() {
            return false;
        }

        let fo_body = self.getFoQuery(sygusBody, candidates, &candidate_skeletons);

        Assert!(!expr::hasFreeVar(&TNode::from(&fo_body)));

        if fo_body.isNull() || sk_vars.is_empty() {
            return false;
        }
        if self.d_queries.borrow().contains(&fo_body) {
            return false;
        }
        self.d_queries.borrow_mut().insert(fo_body.clone());

        if fo_body.getKind() == Kind::FORALL {
            // must be a CBQI quantifier
            let hstatus = CegInstantiator::isCbqiQuant(&fo_body);
            if hstatus < CegHandledStatus::CEG_HANDLED {
                // abort if less than fully handled
                return false;
            }
        }

        // Make the satisfiability query. We use the "ALL" logic, since the
        // subcall may e.g. introduce non-linear arithmetic in linear logics.
        let mut repcChecker: Option<Rc<SolverEngine>> = None;
        let lall = LogicInfo::fromLogicString("ALL");
        let (timeoutSet, timeout) = {
            let opts = self.base.options();
            let opts = opts.borrow();
            (
                opts.quantifiers().sygusRepairConstTimeoutWasSetByUser,
                opts.quantifiers().sygusRepairConstTimeout,
            )
        };
        let env = self.base.env();
        let ssi = SubsolverSetupInfo::new(
            &env.getOptions().borrow(),
            &lall,
            Some(&env.getResourceManager()),
        );
        // initialize the subsolver using the standard method
        initializeSubsolver(
            &self.base.nodeManager(),
            &mut repcChecker,
            &ssi,
            Some(timeoutSet),
            Some(timeout),
        );
        let repcChecker = repcChecker.expect("a subsolver");
        // renable options disabled by sygus
        repcChecker.setOption("miniscope-quant", "conj-and-fv", None);
        repcChecker.assertFormula(&fo_body);
        // check satisfiability
        let r = repcChecker.checkSat();
        if r.getStatus() == Status::UNSAT || r.isUnknown() {
            return false;
        }
        let sk_sygus_m: Vec<Node> = sk_vars
            .iter()
            .map(|v| repcChecker.getValue(v, None))
            .collect();
        // convert back to sygus
        for csk in &candidate_skeletons {
            let scsk = csk.substitute_iter(&sk_vars, &sk_sygus_m, None);
            repair_cv.push(scsk);
        }
        true
    }

    /// Return whether this module has the possibility to repair solutions.
    /// This is true if this module has been initialized, and the shared
    /// deep embedding type for the candidates has "any constant"
    /// constructors.
    pub fn isActive(&self) -> bool {
        !self.d_base_inst.borrow().isNull() && self.d_allow_constant_grammar.get()
    }

    /// must repair?
    ///
    /// This returns true if n must be repaired for it to be a valid solution.
    /// This corresponds to whether n contains a subterm that is a symbolic
    /// constructor like the "any constant" constructor.
    pub fn mustRepair(n: &Node) -> bool {
        let mut visited: HashSet<Node> = HashSet::default();
        let mut visit: Vec<Node> = vec![n.clone()];
        while let Some(cur) = visit.pop() {
            if visited.insert(cur.clone()) {
                Assert!(cur.getKind() == Kind::APPLY_CONSTRUCTOR);
                if Self::isRepairable(&cur) {
                    return true;
                }
                visit.extend(cur.begin().map(Node::from));
            }
        }
        false
    }

    /// is repairable?
    ///
    /// This returns true if n can be repaired, which is the case if n is an
    /// application of the "any constant" constructor of a sygus datatype.
    fn isRepairable(n: &Node) -> bool {
        if n.getKind() != Kind::APPLY_CONSTRUCTOR {
            return false;
        }
        let tn = n.getType(None);
        Assert!(tn.isDatatype());
        let dt = tn.getDType();
        if !dt.isSygus() {
            return false;
        }
        let op = n.getOperator();
        let cindex = dt_utils::indexOf(&op);
        // if it represents "any constant" then it is repairable
        dt.index(cindex).isSygusAnyConstant()
    }

    /// get skeleton
    ///
    /// Returns a skeleton for sygus datatype value n, where the subterms of
    /// n that are repairable are replaced by free variables. Since we are
    /// using free variables as a way of tracking the subterms that require
    /// repair, these free variables are purified (purify skolems) before
    /// being returned, and added to sk_vars.
    fn getSkeleton(
        &self,
        n: &Node,
        free_var_count: &mut BTreeMap<TypeNode, usize>,
        sk_vars: &mut Vec<Node>,
    ) -> Node {
        let nm = self.base.nodeManager();
        // get the most general candidate skeleton of n
        let mut visited: HashMap<Node, Node> = HashMap::default();
        let mut visit: Vec<Node> = vec![n.clone()];
        while let Some(cur) = visit.pop() {
            match visited.get(&cur).cloned() {
                None => {
                    if Self::isRepairable(&cur) {
                        // If the root node is repairable, there is no parent
                        // child loop to replace it. Create a fresh purify
                        // variable here.
                        let mut sk_var = Node::from(
                            &self
                                .d_tds
                                .getFreeVarInc(&cur[0].getType(None), free_var_count),
                        );
                        sk_var = SkolemManager::mkPurifySkolem(&sk_var);
                        sk_vars.push(sk_var.clone());
                        let r = nm.mkNode(cur.getKind(), vec![cur.getOperator(), sk_var]);
                        visited.insert(cur, r);
                        continue;
                    }
                    // Repairable non-root nodes are handled in the parent
                    // child loop below so each occurrence gets its own fresh
                    // purify variable, even when the any-constant constructor
                    // applications are structurally equal.
                    visited.insert(cur.clone(), Node::null());
                    visit.push(cur.clone());
                    for cn in cur.begin() {
                        let cn = Node::from(cn);
                        if !Self::isRepairable(&cn) {
                            visit.push(cn);
                        }
                    }
                }
                Some(v) if v.isNull() => {
                    let mut ret = cur.clone();
                    let mut childChanged = false;
                    let mut children: Vec<Node> = Vec::new();
                    if cur.getMetaKind() == metakind::PARAMETERIZED {
                        children.push(cur.getOperator());
                    }
                    for cn in cur.begin() {
                        let cn = Node::from(cn);
                        let child = if Self::isRepairable(&cn) {
                            let mut sk_var = Node::from(
                                &self
                                    .d_tds
                                    .getFreeVarInc(&cn[0].getType(None), free_var_count),
                            );
                            sk_var = SkolemManager::mkPurifySkolem(&sk_var);
                            sk_vars.push(sk_var.clone());
                            nm.mkNode(cn.getKind(), vec![cn.getOperator(), sk_var])
                        } else {
                            let c = visited.get(&cn).cloned();
                            Assert!(c.as_ref().is_some_and(|c| !c.isNull()));
                            c.expect("a visited child")
                        };
                        childChanged = childChanged || cn != child;
                        children.push(child);
                    }
                    if childChanged {
                        ret = nm.mkNode(cur.getKind(), &children);
                    }
                    visited.insert(cur, ret);
                }
                Some(_) => {}
            }
        }
        Assert!(visited.get(n).is_some_and(|v| !v.isNull()));
        visited[n].clone()
    }

    /// get first-order query
    ///
    /// This function returns a formula that is equivalent to the negation of
    /// the synthesis conjecture, where candidates are replaced by
    /// candidate_skeletons, whose free variables are in the set sk_vars.
    /// The returned formula is a first-order (quantified) formula in the
    /// background logic, without UF, of the form [***] above.
    fn getFoQuery(&self, body: &Node, candidates: &[Node], candidate_skeletons: &[Node]) -> Node {
        let mut body = body.substitute_iter(candidates, candidate_skeletons, None);
        body = self.d_tds.rewriteNode(&body);
        body
    }
}
