//! Port of src/smt/interpolation_solver.{h,cpp}.
//!
//! The solver for interpolation queries.
//!
//! eikon: what the methods change is in `RefCell`s, so that they take
//! `&self`, as the SolverEngine's other solvers do. The top-level
//! substitutions are a hash map, which eikon iterates in its own order
//! (docs/porting.md, "Hash tables iterate in their own order"): that order is
//! the order of the axioms made from them. The `Trace` statements are not
//! ported.
//!
//! cvc5 refuses SyGuS with proofs ("sygus not supported with proofs or unsat
//! cores"), and interpolation solves a SyGuS conjecture: it runs only under
//! `--no-check-proofs`.

use std::cell::RefCell;
use std::rc::Rc;

use crate::base::modal_exception::ModalException;
use crate::base::ostream::{endl, stringstream};
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm as expr;
use crate::expr::type_node::TypeNode;
use crate::options::options::Options;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::set_defaults::SetDefaults;
use crate::smt::solver_engine::SolverEngine;
use crate::smt::sygus_solver::SygusSolver;
use crate::theory::quantifiers::sygus::sygus_interpol::SygusInterpol;
use crate::theory::smt_engine_subsolver::{SubsolverSetupInfo, initializeSubsolver};
use crate::theory::substitutions::SubstitutionMap;
use crate::util::hash::HashSet;
use crate::util::result::Status;
use crate::{Assert, InternalError, Kind, stream, throw};

/// A solver for interpolation queries.
///
/// This class is responsible for responding to get-interpolant commands. It
/// spawns a subsolver SolverEngine for a sygus conjecture that captures the
/// interpolation query, and implements supporting utility methods such as
/// checkInterpol.
pub struct InterpolationSolver {
    base: EnvObj,
    /// The subsolver
    d_subsolver: RefCell<Option<SygusInterpol>>,
    /// The conjunction of equalities corresponding to top-level substitutions that
    /// were applied to the goal, whose left hand sides are symbols that appeared
    /// in the goal.
    d_tlsConj: RefCell<Node>,
}

impl InterpolationSolver {
    pub fn new(env: &Rc<Env>) -> Self {
        InterpolationSolver {
            base: EnvObj::new(env),
            d_subsolver: RefCell::new(None),
            d_tlsConj: RefCell::new(Node::null()),
        }
    }

    /// This method asks this solver to find an interpolant with respect to
    /// the current assertion stack (call it A) and the conjecture (call it B). If
    /// this method returns true, then interpolant is set to a formula I such that
    /// A ^ ~I and I ^ ~B are both unsatisfiable.
    ///
    /// @param axioms The expanded assertions A of the parent SMT engine
    /// @param conj The conjecture B of the interpolation problem.
    /// @param grammarType A sygus datatype type that encodes the syntax
    /// restrictions on the shape of possible solutions.
    /// @param interpol This argument is updated to contain the solution I to the
    /// interpolation problem.
    ///
    /// This method invokes a separate copy of the SMT engine for solving the
    /// corresponding sygus problem for generating such a solution.
    pub fn getInterpolant(
        &self,
        axioms: &[Node],
        conj: &Node,
        grammarType: &TypeNode,
        interpol: &mut Node,
    ) -> bool {
        if !self.base.options().borrow().smt().produceInterpolants {
            let msg = "Cannot get interpolation when produce-interpolants options is off.";
            throw!(ModalException::new(msg));
        }
        // apply top-level substitutions
        // We can apply top-level substitutions x -> t that are implied by the
        // assertions but only if all symbols in (= x t) are also contained in the
        // goal (to satisfy the shared symbol requirement of get-interpolant).
        // We construct a subset of the top-level substitutions (tlShared) here that
        // can legally be applied, and conjoin these with our final solution when
        // applicable below.
        let env = self.base.env();
        let tlsr = env.getTopLevelSubstitutions();
        let tls = tlsr.get();
        let tlsShared = SubstitutionMap::new(None);
        let subs = tls.getSubstitutions();
        let mut conjSyms: HashSet<Node> = HashSet::default();
        expr::getSymbols(&TNode::from(conj), &mut conjSyms);
        let mut axiomsn: Vec<Node> = Vec::new();
        for (sfirst, ssecond) in &subs {
            // Furthermore note that if we have a target grammar, we cannot conjoin
            // substitutions since this would violate the grammar from the user.
            if grammarType.isNull() {
                let mut isShared = true;
                // legal substitution if all variables in (= x t) also appear in the goal
                if !conjSyms.contains(sfirst) {
                    // solved variable is not shared
                    isShared = false;
                } else {
                    let mut ssyms: HashSet<Node> = HashSet::default();
                    expr::getSymbols(&TNode::from(ssecond), &mut ssyms);
                    for sym in &ssyms {
                        if !conjSyms.contains(sym) {
                            // variable in right hand side is not shared
                            isShared = false;
                            break;
                        }
                    }
                }
                if isShared {
                    // can apply as a substitution
                    tlsShared.addSubstitution(&TNode::from(sfirst), &TNode::from(ssecond), None);
                    continue;
                }
            }
            // must treat the substitution as an assertion
            axiomsn.push(sfirst.eqNode(&TNode::from(ssecond)));
        }
        for ax in axioms {
            axiomsn.push(
                self.base
                    .rewrite(&TNode::from(&tlsShared.apply(&TNode::from(ax), None))),
            );
        }
        let mut conjn = tlsShared.apply(&TNode::from(conj), None);
        conjn = self.base.rewrite(&TNode::from(&conjn));
        let name = "__internal_interpol";

        *self.d_tlsConj.borrow_mut() = Node::null();
        let mut subsolver = self.d_subsolver.borrow_mut();
        let subsolver = subsolver.insert(SygusInterpol::new(&env));
        if subsolver.solveInterpolation(name, &axiomsn, &conjn, grammarType, interpol) {
            if !tlsShared.empty() {
                // must conjoin equalities from shared top-level substitutions
                let nm = self.base.nodeManager();
                let tlsConj = tlsShared.toFormula(&nm);
                *self.d_tlsConj.borrow_mut() = tlsConj.clone();
                *interpol = nm.mkNode(Kind::AND, vec![tlsConj, interpol.clone()]);
            }
            if self.base.options().borrow().smt().checkInterpolants {
                self.checkInterpol(interpol.clone(), axioms, conj);
            }
            return true;
        }
        false
    }

    /// Get next interpolant. This can only be called immediately after a
    /// successful call to getInterpolant or getInterpolantNext.
    ///
    /// Returns true if an interpolant was found, and sets interpol to the
    /// interpolant.
    ///
    /// This method reuses the subsolver initialized by the last call to
    /// getInterpolant.
    pub fn getInterpolantNext(&self, interpol: &mut Node) -> bool {
        // should already have initialized a subsolver, since we are immediately
        // preceeded by a successful call to get-interpolant(-next).
        let mut subsolver = self.d_subsolver.borrow_mut();
        let subsolver = subsolver.as_mut().expect("a subsolver");
        if !subsolver.solveInterpolationNext(interpol) {
            return false;
        }
        // conjoin the top-level substitutions, as computed in getInterpolant
        let tlsConj = self.d_tlsConj.borrow().clone();
        if !tlsConj.isNull() {
            let nm = self.base.nodeManager();
            *interpol = nm.mkNode(Kind::AND, vec![tlsConj, interpol.clone()]);
        }
        true
    }

    /// Check that a solution to an interpolation problem is indeed a solution.
    ///
    /// The check is made by determining that the assertions imply the solution of
    /// the interpolation problem (interpol), and the solution implies the goal
    /// (conj). If these criteria are not met, an internal error is thrown.
    fn checkInterpol(&self, interpol: Node, easserts: &[Node], conj: &Node) {
        Assert!(interpol.getType(None).isBoolean());
        let canTrustResult = SygusSolver::canTrustSynthesisResult(&self.base.options().borrow());
        if !canTrustResult {
            let w = self.base.warning();
            stream!(
                &mut *w.borrow_mut(),
                "Running check-interpolants is not guaranteed to pass with the current options.",
                endl
            );
        }

        let env = self.base.env();
        let mut subOptions = Options::default();
        subOptions.copyValues(&env.getOptions().borrow());
        subOptions.write_smt().produceInterpolants = false;
        SetDefaults::disableChecking(&mut subOptions);
        let ssi = SubsolverSetupInfo::new_env_opts(&env, &subOptions);
        // two checks: first, axioms imply interpol, second, interpol implies conj.
        for j in 0..2u32 {
            // Start new SMT engine to check solution
            let mut itpChecker: Option<Rc<SolverEngine>> = None;
            initializeSubsolver(&self.base.nodeManager(), &mut itpChecker, &ssi, None, None);
            let itpChecker = itpChecker.expect("a subsolver");
            if j == 0 {
                for e in easserts {
                    itpChecker.assertFormula(e);
                }
                let negitp = interpol.notNode();
                itpChecker.assertFormula(&negitp);
            } else {
                itpChecker.assertFormula(&interpol);
                Assert!(!conj.isNull());
                itpChecker.assertFormula(&conj.notNode());
            }
            let r = itpChecker.checkSat();
            let mut serr = stringstream::new();
            if r.getStatus() != Status::UNSAT {
                if j == 0 {
                    stream!(
                        &mut serr,
                        "SolverEngine::checkInterpol(): negated produced solution cannot be \
                         shown satisfiable with assertions, result was ",
                        r
                    );
                } else {
                    stream!(
                        &mut serr,
                        "SolverEngine::checkInterpol(): negated conjecture cannot be shown \
                         satisfiable with produced solution, result was ",
                        r
                    );
                }
                let hardFailure = canTrustResult && !r.isUnknown();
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
