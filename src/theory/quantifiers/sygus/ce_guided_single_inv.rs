//! Port of src/theory/quantifiers/sygus/ce_guided_single_inv.{h,cpp}.
//!
//! Utility for processing single invocation synthesis conjectures.
//!
//! eikon: what its methods change is in `Cell`s and `RefCell`s, so that they
//! take `&self`; the partition utility, which cvc5 owns by a raw pointer that
//! it deletes, and the reconstruction utility are plain members. The term
//! registry, which the quantifiers theory owns, is a `Weak`. A
//! `std::unique_ptr<SolverEngine>` that `initializeSubsolver` resets is an
//! `Option<Rc<SolverEngine>>`, as in smt_engine_subsolver. The members that
//! cvc5 makes public (`d_inst`, `d_instConds`, `d_solutions`, `d_rcSolutions`,
//! `d_isSolved`) are private, as only this class reads them. The `Trace`
//! statements, and the code under `TraceIsOn`, are not ported.
//!
//! cvc5 sorts the instantiations with `std::sort`, which is not stable, by a
//! comparison that puts constant values first; eikon's sort is stable, which
//! may order instantiations with equal keys differently, and so build the
//! branches of a solution in another order (porting.md, "Low-level details").
//!
//! Left out, for options that safe mode refuses and cvc5 never sets:
//! `--cegqi-all` is expert and off, so `CegInstantiator::isCbqiQuant` takes
//! no second argument (as in eikon's port of it).

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::ostream::endl;
use crate::base::pointer::Pointer;
use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::expr::subs::Subs;
use crate::expr::type_node::TypeNode;
use crate::options::{CegqiSingleInvMode, CegqiSingleInvRconsMode};
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::logic_exception::LogicException;
use crate::smt::solver_engine::SolverEngine;
use crate::stream;
use crate::theory::quantifiers::cegqi::ceg_instantiator::CegInstantiator;
use crate::theory::quantifiers::cegqi::ceg_utils::CegHandledStatus;
use crate::theory::quantifiers::quantifiers_attributes::QuantAttributes;
use crate::theory::quantifiers::quantifiers_rewriter::QuantifiersRewriter;
use crate::theory::quantifiers::single_inv_partition::SingleInvocationPartition;
use crate::theory::quantifiers::sygus::sygus_reconstruct::SygusReconstruct;
use crate::theory::quantifiers::sygus::sygus_stats::SygusStatistics;
use crate::theory::quantifiers::sygus::sygus_utils::SygusUtils;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::quantifiers::term_util::TermUtil;
use crate::theory::smt_engine_subsolver::initializeSubsolver_env;
use crate::util::result::{Result, Status};
use crate::{Assert, Kind};

/// Single invocation techniques for synthesis.
///
/// Notice that this class is intended to be asserted as a conjecture, as
/// described in Reynolds et al CAV 2015.
pub struct CegSingleInv {
    base: EnvObj,
    // list of skolems for each argument of programs
    d_inst: RefCell<Vec<Vec<Node>>>,
    // list of skolems for each argument of programs
    d_instConds: RefCell<Vec<Node>>,
    // the solutions
    d_solutions: RefCell<Vec<Node>>,
    // the reconstructed solutions
    d_rcSolutions: RefCell<Vec<Node>>,
    // whether we have solved the conjecture
    d_isSolved: Cell<bool>,
    // single invocation inference utility
    d_sip: RefCell<SingleInvocationPartition>,
    /// solution reconstruction
    d_srcons: SygusReconstruct,
    // list of skolems for each argument of programs
    d_single_inv_arg_sk: RefCell<Vec<Node>>,
    // program to solution index
    d_prog_to_sol_index: RefCell<BTreeMap<Node, usize>>,
    // original conjecture
    d_orig_conjecture: RefCell<Node>,
    /// The simplified conjecture, after decomposition
    d_simp_quant: RefCell<Node>,
    // are we single invocation?
    d_single_invocation: Cell<bool>,
    // single invocation portion of quantified formula
    d_single_inv: RefCell<Node>,
    /// Reference to the term registry
    d_treg: Weak<TermRegistry>,
    /// the conjecture
    d_quant: RefCell<Node>,
    /// All functions
    d_funs: RefCell<Vec<Node>>,
    /// Unsolved functions
    d_unsolvedf: RefCell<Vec<Node>>,
    /// Mapping from solved functions to their solutions
    d_solvedf: Subs,
}

impl CegSingleInv {
    pub fn new(env: &Rc<Env>, tr: &Weak<TermRegistry>, s: &Rc<SygusStatistics>) -> Self {
        let tds = tr
            .get()
            .getTermDatabaseSygus()
            .expect("the sygus term database");
        CegSingleInv {
            base: EnvObj::new(env),
            d_inst: RefCell::new(Vec::new()),
            d_instConds: RefCell::new(Vec::new()),
            d_solutions: RefCell::new(Vec::new()),
            d_rcSolutions: RefCell::new(Vec::new()),
            d_isSolved: Cell::new(false),
            d_sip: RefCell::new(SingleInvocationPartition::new(env)),
            d_srcons: SygusReconstruct::new(env, &tds, s),
            d_single_inv_arg_sk: RefCell::new(Vec::new()),
            d_prog_to_sol_index: RefCell::new(BTreeMap::new()),
            d_orig_conjecture: RefCell::new(Node::null()),
            d_simp_quant: RefCell::new(Node::null()),
            d_single_invocation: Cell::new(false),
            d_single_inv: RefCell::new(Node::null()),
            d_treg: tr.clone(),
            d_quant: RefCell::new(Node::null()),
            d_funs: RefCell::new(Vec::new()),
            d_unsolvedf: RefCell::new(Vec::new()),
            d_solvedf: Subs::default(),
        }
    }

    /// Get the simplified conjecture
    pub fn getSimplifiedConjecture(&self) -> Node {
        self.d_simp_quant.borrow().clone()
    }

    /// initialize this class for synthesis conjecture q
    pub fn initialize(&self, q: &Node) {
        // can only register one quantified formula with this
        Assert!(self.d_quant.borrow().isNull());
        *self.d_quant.borrow_mut() = q.clone();
        *self.d_simp_quant.borrow_mut() = q.clone();

        // decompose the conjecture
        SygusUtils::decomposeSygusConjecture(
            q,
            &mut self.d_funs.borrow_mut(),
            &mut self.d_unsolvedf.borrow_mut(),
            &self.d_solvedf,
        );

        // infer single invocation-ness

        // get the variables
        let mut progVars: BTreeMap<Node, Vec<Node>> = BTreeMap::new();
        for sf in q[0].begin() {
            let sf = Node::from(sf);
            // get its argument list
            SygusUtils::getOrMkSygusArgumentList_vec(&sf, progVars.entry(sf.clone()).or_default());
        }
        // compute single invocation partition
        let qq = if q[1].getKind() == Kind::NOT && q[1][0].getKind() == Kind::FORALL {
            Node::from(&q[1][0][1])
        } else {
            TermUtil::simpleNegate(&q[1])
        };
        // process the single invocation-ness of the property
        let unsolvedf = self.d_unsolvedf.borrow().clone();
        if !self.d_sip.borrow_mut().init(&unsolvedf, &qq) {
            return;
        }

        // map from program to bound variables
        let mut funcs: Vec<Node> = Vec::new();
        self.d_sip.borrow().getFunctions(&mut funcs);
        for (j, f) in funcs.iter().enumerate() {
            Assert!(self.d_funs.borrow().contains(f));
            self.d_prog_to_sol_index.borrow_mut().insert(f.clone(), j);
        }

        // check if it is single invocation
        if self.d_sip.borrow().isPurelySingleInvocation() {
            // We are fully single invocation, set single invocation if we
            // haven't disabled single invocation techniques.
            if self
                .base
                .options()
                .borrow()
                .quantifiers()
                .cegqiSingleInvMode
                != CegqiSingleInvMode::NONE
            {
                self.d_single_invocation.set(true);
            }
        }
    }

    /// finish initialize, sets up final decisions about whether to use single
    /// invocation techniques.
    ///
    /// syntaxRestricted is whether the syntax for solutions for the
    /// initialized conjecture is restricted.
    pub fn finishInit(&self, syntaxRestricted: bool) {
        let (siMode, siAbort) = {
            let opts = self.base.options();
            let opts = opts.borrow();
            (
                opts.quantifiers().cegqiSingleInvMode,
                opts.quantifiers().cegqiSingleInvAbort,
            )
        };
        // do not do single invocation if grammar is restricted and
        // options::CegqiSingleInvMode::ALL is not enabled
        if siMode == CegqiSingleInvMode::USE && self.d_single_invocation.get() && syntaxRestricted {
            self.d_single_invocation.set(false);
        }

        // we now have determined whether we will do single invocation
        // techniques
        if !self.d_single_invocation.get() {
            *self.d_single_inv.borrow_mut() = Node::null();
            if siAbort {
                let msg = "Property is not handled by single invocation.\n".to_string();
                std::panic::panic_any(LogicException::new(msg));
            }
            return;
        }
        let nm = self.base.nodeManager();
        let mut single_inv = self.d_sip.borrow().getSingleInvocation();
        single_inv = TermUtil::simpleNegate(&single_inv);
        let mut func_vars: Vec<Node> = Vec::new();
        self.d_sip.borrow().getFunctionVariables(&mut func_vars);
        if !func_vars.is_empty() {
            let pbvl = nm.mkNode(Kind::BOUND_VAR_LIST, &func_vars);
            // make the single invocation conjecture
            single_inv = nm.mkNode(Kind::FORALL, vec![pbvl, single_inv]);
        }
        // now, introduce the skolems
        let mut sivars: Vec<Node> = Vec::new();
        self.d_sip
            .borrow()
            .getSingleInvocationVariables(&mut sivars);
        for v in &sivars {
            let sk = NodeManager::mkDummySkolem("a", &v.getType(None), None);
            self.d_single_inv_arg_sk.borrow_mut().push(sk);
        }
        single_inv =
            single_inv.substitute_iter(&sivars, &self.d_single_inv_arg_sk.borrow()[..], None);
        *self.d_single_inv.borrow_mut() = single_inv.clone();
        // check whether we can handle this quantified formula
        let mut status = CegHandledStatus::CEG_HANDLED;
        if single_inv.getKind() == Kind::FORALL {
            // if the conjecture is trivially solvable, set the solution
            if self.solveTrivial(&single_inv) {
                self.setSolution();
            } else {
                status = CegInstantiator::isCbqiQuant(&single_inv);
            }
        }
        if status < CegHandledStatus::CEG_HANDLED {
            self.d_single_invocation.set(false);
            *self.d_single_inv.borrow_mut() = Node::null();
        }
    }

    /// solve
    ///
    /// If single invocation techniques are being used, it solves
    /// the first order form of the negated synthesis conjecture using a fresh
    /// copy of the SMT engine. This method returns the result of that call.
    pub fn solve(&self) -> Result {
        let single_inv = self.d_single_inv.borrow().clone();
        if single_inv.isNull() {
            // not using single invocation techniques
            return Result::new(Status::UNKNOWN, None);
        }
        if self.d_isSolved.get() {
            // already solved, probably via a call to solveTrivial.
            return Result::new(Status::UNSAT, None);
        }
        let nm = self.base.nodeManager();
        // Mark the quantified formula with the quantifier elimination
        // attribute to ensure its structure is preserved in the query below.
        let mut siq = single_inv;
        let mut n_attr = Node::null();
        if siq.getKind() == Kind::FORALL {
            // get the INST_ATTRIBUTE term marking quantifier elimination
            n_attr = QuantAttributes::mkAttrQuantifierElimination(&nm);
            n_attr = nm.mkNode(Kind::INST_PATTERN_LIST, vec![n_attr]);
            siq = nm.mkNode(
                Kind::FORALL,
                vec![Node::from(&siq[0]), Node::from(&siq[1]), n_attr.clone()],
            );
        }
        // solve the single invocation conjecture using a fresh copy of SMT
        // engine
        let mut siSmt: Option<Rc<SolverEngine>> = None;
        initializeSubsolver_env(&mut siSmt, &self.base.env(), None, None);
        let siSmt = siSmt.expect("a subsolver");
        // do not use shared selectors in subsolver, since this leads to
        // solutions with non-user symbols
        // eikon: cvc5 sets the option "dt-share-sel", an internal setting in
        // eikon, to false, as setting it does.
        {
            let opts = siSmt.getOptions();
            let mut opts = opts.borrow_mut();
            opts.write_datatypes().dtSharedSelectors = false;
            opts.write_datatypes().dtSharedSelectorsWasSetByUser = true;
        }
        siSmt.assertFormula(&siq);
        let r = siSmt.checkSat();
        let res = r.getStatus();
        if res != Status::UNSAT {
            if res != Status::SAT {
                let w = self.base.warning();
                stream!(
                    &mut *w.borrow_mut(),
                    "Warning : the single invocation solver determined the SyGuS \
                     conjecture may be infeasible",
                    endl
                );
            }
            // conjecture is infeasible or unknown
            return r;
        }
        // now, get the instantiations
        let mut qs: Vec<Node> = Vec::new();
        siSmt.getInstantiatedQuantifiedFormulas(&mut qs);
        // track the instantiations, as solution construction is based on this
        self.d_inst.borrow_mut().clear();
        self.d_instConds.borrow_mut().clear();
        // look for the quantified formula with the appropriate attribute that
        // we marked above.
        let q = qs
            .iter()
            .find(|qss| qss.getNumChildren() == 3 && qss[2] == n_attr)
            .cloned()
            .unwrap_or_else(Node::null);
        // if the quantified formula was instantiated in the query
        if !q.isNull() {
            Assert!(q.getKind() == Kind::FORALL);
            siSmt.getInstantiationTermVectors(&q, &mut self.d_inst.borrow_mut());
            // We use the original synthesis conjecture siq, since q may
            // contain internal symbols e.g. termITE skolem after
            // preprocessing.
            let vars: Vec<Node> = siq[0].begin().map(Node::from).collect();
            let body = Node::from(&siq[1]);
            let insts = self.d_inst.borrow().clone();
            for inst in &insts {
                // note we do not convert to witness form here, since we could
                // be an internal subsolver
                // instantiation should have same arity since we are not
                // allowed to eliminate variables from quantifiers marked with
                // QuantElimAttribute.
                Assert!(inst.len() == vars.len());
                let mut ilem = body.substitute_iter(&vars, inst, None);
                ilem = self.base.rewrite(&ilem);
                self.d_instConds.borrow_mut().push(ilem);
            }
        }
        // set the solution
        self.setSolution();
        Result::new(res, None)
    }

    /// get solution
    ///
    /// This returns the current solution for the sol_index^th function to
    /// synthesize, where stn is the sygus datatype type of the function.
    ///
    /// The argument reconstructed is set to 1 if we successfully reconstructed
    /// the solution into the syntax of stn, 0 if we did not reconstruct, and
    /// -1 if we failed to reconstruct.
    ///
    /// If the argument rconsSygus is false, then we do not attempt to
    /// reconstruct the solution into the syntax of stn.
    pub fn getSolution(
        &self,
        sol_index: usize,
        stn: &TypeNode,
        reconstructed: &mut i8,
        rconsSygus: bool,
    ) -> Node {
        let dq = self.d_quant.borrow().clone();
        Assert!(sol_index < dq[0].getNumChildren());
        let f = Node::from(&dq[0][sol_index]);
        // maybe it is in the solved map already?
        if self.d_solvedf.contains(&f) {
            // notice that we ignore d_solutions for solved functions
            return self.d_solvedf.apply(&f);
        }

        let s = self.d_solutions.borrow()[sol_index].clone();
        let mut sol = if s.getKind() == Kind::LAMBDA {
            Node::from(&s[1])
        } else {
            s.clone()
        };
        // must substitute to be proper variables
        let dt = stn.getDType();
        let varList = dt.getSygusVarList();
        let sks = self.d_single_inv_arg_sk.borrow().clone();
        Assert!(sks.len() == varList.getNumChildren());
        let sygusVars: Vec<Node> = (0..sks.len()).map(|i| Node::from(&varList[i])).collect();
        sol = sol.substitute_iter(&sks, &sygusVars, None);
        sol = self.reconstructToSyntax(&sol, stn, reconstructed, rconsSygus);
        if !sol.isNull() && s.getKind() == Kind::LAMBDA {
            self.base
                .nodeManager()
                .mkNode(Kind::LAMBDA, vec![Node::from(&s[0]), sol])
        } else {
            sol
        }
    }

    /// reconstruct to syntax
    ///
    /// The method reconstructs a solution from s to the syntax of stn. It
    /// sets reconstructed as in getSolution above.
    pub fn reconstructToSyntax(
        &self,
        s: &Node,
        stn: &TypeNode,
        reconstructed: &mut i8,
        rconsSygus: bool,
    ) -> Node {
        // extract the lambda body
        let mut sol = s.clone();
        let dt = stn.getDType();

        let rconsMode = self
            .base
            .options()
            .borrow()
            .quantifiers()
            .cegqiSingleInvReconstruct;
        // eikon: --sygus-si-rcons-limit is expert, so its value is its
        // default.
        let rconsLimit: i64 = 10000;
        // reconstruct the solution into sygus if necessary
        *reconstructed = 0;
        if rconsMode != CegqiSingleInvRconsMode::NONE
            && !dt.getSygusAllowAll()
            && !stn.isNull()
            && rconsSygus
        {
            let mut enumLimit: i64 = -1;
            if rconsMode == CegqiSingleInvRconsMode::TRY {
                enumLimit = 0;
            } else if rconsMode == CegqiSingleInvRconsMode::ALL_LIMIT {
                enumLimit = rconsLimit;
            }
            // a negative limit converts to the largest unsigned one, as in
            // cvc5
            sol = self
                .d_srcons
                .reconstructSolution(s, stn, reconstructed, enumLimit as u64);
        } else {
            sol = self.base.extendedRewrite(&sol, None);
        }

        if *reconstructed == -1 {
            return Node::null();
        }
        sol
    }

    /// is single invocation
    pub fn isSingleInvocation(&self) -> bool {
        !self.d_single_inv.borrow().isNull()
    }

    /// preregister conjecture
    pub fn ppNotifyConjecture(&self, q: &Node) {
        *self.d_orig_conjecture.borrow_mut() = q.clone();
    }

    /// solve trivial
    ///
    /// If this method returns true, it sets d_isSolved to true and adds
    /// t1 ... tn to d_inst if it can be shown that the negated conjecture
    /// is trivially solvable, i.e. it is of the form
    ///   forall x1...xn. ~(x1 = t1 ^ ... xn = tn)
    /// where t1, ..., tn are terms that do not contain x1...xn.
    fn solveTrivial(&self, q: &Node) -> bool {
        Assert!(!self.d_isSolved.get());
        Assert!(self.d_inst.borrow().is_empty());
        Assert!(q.getKind() == Kind::FORALL);
        // If the conjecture is forall x1...xn. ~(x1 = t1 ^ ... xn = tn), it
        // is trivially solvable.
        let mut args: Vec<Node> = q[0].begin().map(Node::from).collect();
        // keep solving for variables until a fixed point is reached
        let mut vars: Vec<Node> = Vec::new();
        let mut subs: Vec<Node> = Vec::new();
        let mut body = Node::from(&q[1]);
        let mut prev = Node::null();
        let nm = self.base.nodeManager();
        while prev != body && !args.is_empty() {
            prev = body.clone();

            let mut varsTmp: Vec<Node> = Vec::new();
            let mut subsTmp: Vec<Node> = Vec::new();
            let mut litTmp: Vec<Node> = Vec::new();
            let qrew = QuantifiersRewriter::new(&nm, &self.base.options());
            qrew.getVarElim(
                &body,
                &mut args,
                &mut varsTmp,
                &mut subsTmp,
                &mut litTmp,
                None,
            );
            // if we eliminated a variable, update body and reprocess
            if !varsTmp.is_empty() {
                Assert!(varsTmp.len() == subsTmp.len());
                // remake with eliminated nodes
                body = body.substitute_iter(&varsTmp, &subsTmp, None);
                body = self.base.rewrite(&body);
                // apply to subs
                // this ensures we behave correctly if we solve x before y in
                // x = y+1 ^ y = 2.
                for s in subs.iter_mut() {
                    *s = s.substitute_iter(&varsTmp, &subsTmp, None);
                    *s = self.base.rewrite(s);
                }
                vars.extend(varsTmp);
                subs.extend(subsTmp);
            }
        }
        // if we solved all arguments
        if args.is_empty() && body.isConst() && !*body.getConst::<bool>() {
            let imap: BTreeMap<Node, Node> =
                vars.iter().cloned().zip(subs.iter().cloned()).collect();
            let mut inst: Vec<Node> = Vec::new();
            for v in q[0].begin() {
                let v = Node::from(v);
                Assert!(imap.contains_key(&v));
                inst.push(imap[&v].clone());
            }
            self.d_inst.borrow_mut().push(inst);
            self.d_instConds.borrow_mut().push(nm.mkConst(&true));
            return true;
        }
        false
    }

    /// Get solution from the instantiations stored in this class (d_inst)
    /// for the index^th function to synthesize. The vector d_inst should be
    /// ordered by the order in which the instantiations were added.
    fn getSolutionFromInst(&self, index: usize) -> Node {
        let dq = self.d_quant.borrow().clone();
        let prog = Node::from(&dq[0][index]);
        let mut s: Node;
        let sol_index = self.d_prog_to_sol_index.borrow().get(&prog).cloned();
        let inst = self.d_inst.borrow();
        // If it is unconstrained: either the variable does not appear in the
        // conjecture or the conjecture can be solved without a single
        // instantiation.
        if sol_index.is_none() || inst.is_empty() {
            let mut ptn = prog.getType(None);
            if ptn.isFunction() {
                ptn = ptn.getRangeType();
            }
            s = self
                .d_treg
                .get()
                .getTermEnumeration()
                .getEnumerateTerm(&ptn, 0);
        } else {
            let Some(sol_index) = sol_index else {
                unreachable!("tested above")
            };

            // construct the solution
            let mut indices: Vec<usize> = (0..inst.len()).collect();
            Assert!(!indices.is_empty());
            // We are constructing an ITE based on the list of instantiations.
            // We sort this list based on heuristic. Currently, we do all
            // constant values first since this leads to simpler conditions.
            // Notice that we only allow sorting if we have a single variable,
            // since the correctness of Proposition 1 of Reynolds et al CAV
            // 2015 for the case of multiple functions-to-synthesize requires
            // that the instantiations come in the same order for all
            // functions. Thus, we cannot decide on an order for instantiations
            // independently, since this may lead to incorrect solutions.
            let allowSort = dq[0].getNumChildren() == 1;
            if allowSort {
                // eikon: a stable sort (see the header).
                indices.sort_by(|&i, &j| {
                    let ci = inst[i][sol_index].isConst();
                    let cj = inst[j][sol_index].isConst();
                    cj.cmp(&ci)
                });
            }
            indices.reverse();
            s = inst[indices[0]][sol_index].clone();
            // it is an ITE chain whose conditions are the instantiations
            let nm = self.base.nodeManager();
            let instConds = self.d_instConds.borrow();
            for &uindex in indices.iter().skip(1) {
                let cond = TermUtil::simpleNegate(&instConds[uindex]);
                s = nm.mkNode(Kind::ITE, vec![cond, inst[uindex][sol_index].clone(), s]);
            }
        }
        // simplify the solution using the extended rewriter
        s = self.base.extendedRewrite(&s, None);
        // wrap into lambda, as needed
        SygusUtils::wrapSolution(&prog, &s)
    }

    /// Set the solution, based on the instantiations stored in this class.
    fn setSolution(&self) {
        // construct the solutions based on the instantiations
        self.d_solutions.borrow_mut().clear();
        self.d_rcSolutions.borrow_mut().clear();
        let finalSol = Subs::default();
        let dq = self.d_quant.borrow().clone();
        for i in 0..dq[0].getNumChildren() {
            // Note this is a dummy solution for solved functions, which are
            // given solutions in the annotation but do not appear in the
            // conjecture.
            let sol = self.getSolutionFromInst(i);
            self.d_solutions.borrow_mut().push(sol.clone());
            // haven't reconstructed to syntax yet
            self.d_rcSolutions.borrow_mut().push(Node::null());
            finalSol.add(&Node::from(&dq[0][i]), Some(&sol));
        }
        self.d_isSolved.set(true);
        if !self.d_solvedf.empty() {
            // replace the final solution into the solved functions
            finalSol.applyToRange(&self.d_solvedf);
            // rewrite the solution
            let mut subs = self.d_solvedf.d_subs.borrow_mut();
            for n in subs.iter_mut() {
                *n = self.base.rewrite(n);
            }
        }
    }
}
