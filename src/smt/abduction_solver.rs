//! Port of src/smt/abduction_solver.{h,cpp}.
//!
//! The solver for abduction queries.
//!
//! eikon: what the methods change is in `RefCell`s, so that they take
//! `&self`, as the SolverEngine's other solvers do. `sygusGrammarUseDisj` is
//! an expert option, which safe mode never lets the user set, so the
//! subsolver always turns it off (cvc5 does so unless the user set it). The
//! `Trace` statements are not ported.
//!
//! cvc5 refuses SyGuS with proofs ("sygus not supported with proofs or unsat
//! cores"), and abduction solves a SyGuS conjecture: it runs only under
//! `--no-check-proofs`.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

use crate::base::modal_exception::{ModalException, RecoverableModalException};
use crate::base::ostream::{endl, stringstream};
use crate::expr::node::{Node, TNode};
use crate::expr::type_node::TypeNode;
use crate::options::options::Options;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::set_defaults::SetDefaults;
use crate::smt::solver_engine::SolverEngine;
use crate::smt::sygus_solver::SygusSolver;
use crate::theory::quantifiers::quantifiers_attributes::SygusVarToTermAttribute;
use crate::theory::quantifiers::sygus::sygus_abduct::SygusAbduct;
use crate::theory::quantifiers::sygus::sygus_utils::SygusUtils;
use crate::theory::smt_engine_subsolver::{SubsolverSetupInfo, initializeSubsolver};
use crate::util::result::Status;
use crate::{Assert, InternalError, Kind, stream, throw};

/// A solver for abduction queries.
///
/// This class is responsible for responding to get-abduct commands. It spawns
/// a subsolver SolverEngine for a sygus conjecture that captures the abduction
/// query, and implements supporting utility methods such as checkAbduct.
pub struct AbductionSolver {
    base: EnvObj,
    /// The SMT engine subsolver
    ///
    /// This is a separate copy of the SMT engine which is used for making
    /// calls that cannot be answered by this copy of the SMT engine. An example
    /// of invoking this subsolver is the get-abduct command, where we wish to
    /// solve a sygus conjecture based on the current assertions. In particular,
    /// consider the input:
    ///   (assert A)
    ///   (get-abduct B)
    /// In the copy of the SMT engine where these commands are issued, we maintain
    /// A in the assertion stack. To solve the abduction problem, instead of
    /// modifying the assertion stack to remove A and add the sygus conjecture
    /// (exists I. ...), we invoke a fresh copy of the SMT engine and leave the
    /// assertion stack unchaged. This copy of the SMT engine can be further
    /// queried for information regarding further solutions.
    d_subsolver: RefCell<Option<Rc<SolverEngine>>>,
    /// The conjecture of the current abduction problem. This expression is only
    /// valid while the parent SolverEngine is in mode SMT_MODE_ABDUCT.
    d_abdConj: RefCell<Node>,
    /// If applicable, the function-to-synthesize that the subsolver is solving
    /// for. This is used for the get-abduct command.
    d_sssf: RefCell<Node>,
    /// The list of axioms for the abduction query
    d_axioms: RefCell<Vec<Node>>,
}

impl AbductionSolver {
    pub fn new(env: &Rc<Env>) -> Self {
        AbductionSolver {
            base: EnvObj::new(env),
            d_subsolver: RefCell::new(None),
            d_abdConj: RefCell::new(Node::null()),
            d_sssf: RefCell::new(Node::null()),
            d_axioms: RefCell::new(Vec::new()),
        }
    }

    /// This method asks this SMT engine to find an abduct with respect to the
    /// current assertion stack (call it A) and the goal (call it B).
    /// If this method returns true, then abd is set to a formula C such that
    /// A ^ C is satisfiable, and A ^ ~B ^ C is unsatisfiable.
    ///
    /// @param axioms The expanded assertions A of the parent SMT engine
    /// @param goal The goal B of the abduction problem.
    /// @param grammarType A sygus datatype type that encodes the syntax
    /// restrictions on the shape of possible solutions.
    /// @param abd This argument is updated to contain the solution C to the
    /// abduction problem. Notice that this is a formula whose free symbols
    /// are contained in goal + the parent's current assertion stack.
    /// @return true if the abduct was successfully computed
    ///
    /// This method invokes a separate copy of the SMT engine for solving the
    /// corresponding sygus problem for generating such a solution.
    pub fn getAbduct(
        &self,
        axioms: &[Node],
        goal: &Node,
        grammarType: &TypeNode,
        abd: &mut Node,
    ) -> bool {
        if !self.base.options().borrow().smt().produceAbducts {
            let msg = "Cannot get abduct when produce-abducts options is off.";
            throw!(ModalException::new(msg));
        }
        let env = self.base.env();
        let tlsr = env.getTopLevelSubstitutions();
        let tls = tlsr.get();
        let mut axiomsn: Vec<Node> = Vec::new();
        for ax in axioms {
            axiomsn.push(tls.apply(&TNode::from(ax), None));
        }
        let mut asserts: Vec<Node> = axiomsn.clone();
        // must expand definitions
        let mut conjn = tls.apply(&TNode::from(goal), None);
        conjn = self.base.rewrite(&TNode::from(&conjn));
        // now negate
        conjn = conjn.negate();
        *self.d_abdConj.borrow_mut() = conjn.clone();
        asserts.push(conjn);
        let name = "__internal_abduct";
        let aconj = SygusAbduct::mkAbductionConjecture(
            &self.base.nodeManager(),
            name,
            &asserts,
            &axiomsn,
            grammarType,
        );
        // should be a quantified conjecture with one function-to-synthesize
        Assert!(aconj.getKind() == Kind::FORALL && aconj[0].getNumChildren() == 1);
        // remember the abduct-to-synthesize
        *self.d_sssf.borrow_mut() = Node::from(&aconj[0][0]);

        let mut subOptions = Options::default();
        subOptions.copyValues(&env.getOptions().borrow());
        subOptions.write_quantifiers().sygus = true;
        // by default, we don't want disjunctive terms (ITE, OR) in abducts
        // eikon: the user cannot set the expert sygusGrammarUseDisj in safe
        // mode, so cvc5's test of sygusGrammarUseDisjWasSetByUser is always
        // false here.
        subOptions.write_quantifiers().sygusGrammarUseDisj = false;
        SetDefaults::disableChecking(&mut subOptions);
        let ssi = SubsolverSetupInfo::new_env_opts(&env, &subOptions);
        // we generate a new smt engine to do the abduction query
        let mut subsolver: Option<Rc<SolverEngine>> = None;
        initializeSubsolver(&self.base.nodeManager(), &mut subsolver, &ssi, None, None);
        let subsolver = subsolver.expect("a subsolver");
        *self.d_subsolver.borrow_mut() = Some(subsolver.clone());
        // get the logic
        let mut l = subsolver.getLogicInfo().getUnlockedCopy();
        // enable everything needed for sygus
        l.enableSygus();
        subsolver.setLogic(&l);
        // assert the abduction query
        subsolver.assertFormula(&aconj);
        *self.d_axioms.borrow_mut() = axioms.to_vec();
        self.getAbductInternal(abd)
    }

    /// Get the next abduct, return true if successful and store the result
    /// in abd if so.
    ///
    /// @param abd This argument is updated to contain the solution C to the
    /// abduction problem.
    /// @return true if the abduct was successfully computed
    pub fn getAbductNext(&self, abd: &mut Node) -> bool {
        // Since we are using the subsolver's check-sat interface directly, we
        // simply call getAbductInternal again here. We assert that the subsolver
        // is already initialized, which must be the case or else we are not in the
        // proper SMT mode to make this call. Due to the default behavior of
        // subsolvers having synthesis conjectures, this is guaranteed to produce
        // a new solution.
        Assert!(self.d_subsolver.borrow().is_some());
        self.getAbductInternal(abd)
    }

    /// Get abduct internal.
    ///
    /// Get the next abduct from the internal subsolver d_subsolver. If
    /// successful, this method returns true and sets abd to that abduct.
    ///
    /// This method assumes d_subsolver has been initialized to do abduction
    /// problems.
    fn getAbductInternal(&self, abd: &mut Node) -> bool {
        // should have initialized the subsolver by now
        let subsolver = self.d_subsolver.borrow().clone().expect("a subsolver");
        let _r = subsolver.checkSat();
        // get the synthesis solution
        let mut sols: BTreeMap<Node, Node> = BTreeMap::new();
        // use the "getSubsolverSynthSolutions" interface, since we asserted the
        // internal form of the SyGuS conjecture and used check-sat.
        if subsolver.getSubsolverSynthSolutions(&mut sols) {
            Assert!(sols.len() == 1);
            let sssf = self.d_sssf.borrow().clone();
            if let Some(sol) = sols.get(&sssf) {
                *abd = sol.clone();
                if abd.getKind() == Kind::LAMBDA {
                    *abd = Node::from(&abd[1]);
                }
                // get the grammar type for the abduct
                let agdtbv = SygusUtils::getOrMkSygusArgumentList(&sssf);
                if !agdtbv.isNull() {
                    Assert!(agdtbv.getKind() == Kind::BOUND_VAR_LIST);
                    // convert back to original
                    // must replace formal arguments of abd with the free variables in the
                    // input problem that they correspond to.
                    let mut vars: Vec<Node> = Vec::new();
                    let mut syms: Vec<Node> = Vec::new();
                    for bv in agdtbv.begin() {
                        let bv = Node::from(bv);
                        syms.push(if bv.hasAttribute(SygusVarToTermAttribute) {
                            bv.getAttribute(SygusVarToTermAttribute)
                        } else {
                            bv.clone()
                        });
                        vars.push(bv);
                    }
                    *abd = abd.substitute_iter(&vars, &syms, None);
                }

                // if check abducts option is set, we check the correctness
                if self.base.options().borrow().smt().checkAbducts {
                    self.checkAbduct(abd.clone());
                }
                return true;
            }
            throw!(RecoverableModalException::new(
                "Could not find solution for get-abduct."
            ));
        }
        false
    }

    /// Check that a solution to an abduction conjecture is indeed a solution.
    ///
    /// The check is made by determining that the assertions conjoined with the
    /// solution to the abduction problem (a) is SAT, and the assertions conjoined
    /// with the abduct and the goal is UNSAT. If these criteria are not met, an
    /// internal error is thrown. We use the expanded assertions of the parent SMT
    /// engine, which are stored in d_axioms.
    ///
    /// @param a The abduct to check.
    fn checkAbduct(&self, a: Node) {
        Assert!(a.getType(None).isBoolean());
        let canTrustResult = SygusSolver::canTrustSynthesisResult(&self.base.options().borrow());
        if !canTrustResult {
            let w = self.base.warning();
            stream!(
                &mut *w.borrow_mut(),
                "Running check-abducts is not guaranteed to pass with the current options.",
                endl
            );
        }
        let mut asserts: Vec<Node> = self.d_axioms.borrow().clone();
        asserts.push(a);

        let env = self.base.env();
        let mut subOptions = Options::default();
        subOptions.copyValues(&env.getOptions().borrow());
        subOptions.write_smt().produceAbducts = false;
        SetDefaults::disableChecking(&mut subOptions);
        let ssi = SubsolverSetupInfo::new_env_opts(&env, &subOptions);
        // two checks: first, consistent with assertions, second, implies negated goal
        // is unsatisfiable.
        for j in 0..2u32 {
            // Start new SMT engine to check solution
            let mut abdChecker: Option<Rc<SolverEngine>> = None;
            initializeSubsolver(&self.base.nodeManager(), &mut abdChecker, &ssi, None, None);
            let abdChecker = abdChecker.expect("a subsolver");
            for e in &asserts {
                abdChecker.assertFormula(e);
            }
            let r = abdChecker.checkSat();
            let mut serr = stringstream::new();
            let mut isError = false;
            let mut hardFailure = canTrustResult;
            if j == 0 {
                if r.getStatus() != Status::SAT {
                    isError = true;
                    stream!(
                        &mut serr,
                        "SolverEngine::checkAbduct(): produced solution cannot be shown to be \
                         consistent with assertions, result was ",
                        r
                    );
                    hardFailure = if r.isUnknown() { false } else { hardFailure };
                }
                // add the goal to the set of assertions
                let abdConj = self.d_abdConj.borrow().clone();
                Assert!(!abdConj.isNull());
                asserts.push(abdConj);
            } else if r.getStatus() != Status::UNSAT {
                isError = true;
                stream!(
                    &mut serr,
                    "SolverEngine::checkAbduct(): negated goal cannot be shown unsatisfiable \
                     with produced solution, result was ",
                    r
                );
                hardFailure = if r.isUnknown() { false } else { hardFailure };
            }
            // did we get an unexpected result?
            if isError {
                if hardFailure {
                    InternalError!("{}", serr.str());
                } else {
                    let w = self.base.warning();
                    stream!(&mut *w.borrow_mut(), serr.str(), endl);
                }
            }
        }
    }
}
