//! Port of src/smt/sygus_solver.{h,cpp}.
//!
//! The solver for SyGuS queries.
//!
//! eikon: the solver points to the SMT solver, which the SolverEngine owns,
//! with a `Weak`. What its methods change is in `RefCell`s, so that they
//! take `&self`. The subsolver that cvc5 records in a context-dependent raw
//! pointer (`d_subsolverCd`), only to compare it with the current one, is a
//! context-dependent `Weak`, compared by address; a `Weak` keeps the address
//! from being reused. The `Trace` statements are not ported.
//!
//! cvc5 refuses SyGuS input with proofs ("sygus not supported with proofs or
//! unsat cores"), and so does eikon: this solver runs only under
//! `--no-check-proofs`.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::ostream::endl;
use crate::base::pointer::Pointer;
use crate::context::cdlist::CDList;
use crate::context::cdo::CDO;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm as expr;
use crate::expr::node_manager::NodeManager;
use crate::expr::subs::Subs;
use crate::expr::type_node::TypeNode;
use crate::include::cvc5::cvc5_types::UnknownExplanation;
use crate::options::CegisSampleMode;
use crate::options::options::Options;
use crate::smt::assertions::Assertions;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::logic_exception::LogicException;
use crate::smt::smt_driver::{SmtDriver, SmtDriverSingleCall};
use crate::smt::smt_solver::SmtSolver;
use crate::smt::solver_engine::SolverEngine;
use crate::theory::datatypes::sygus_datatype_utils as dt_sygus_utils;
use crate::theory::quantifiers::sygus::sygus_utils::SygusUtils;
use crate::theory::smt_engine_subsolver::{SubsolverSetupInfo, initializeSubsolver};
use crate::util::hash::{HashMap, HashSet};
use crate::util::result::{Result, Status};
use crate::util::synth_result::{SynthResult, SynthResultStatus};
use crate::{Assert, AssertEqual, InternalError, Kind, stream, throw};

type NodeList = CDList<Node>;

/// A solver for sygus queries.
///
/// This class is responsible for responding to check-synth commands. It
/// calls check satisfiability using a separate SolverEngine "subsolver".
///
/// This solver operates in two modes.
///
/// If in incremental mode, then the "main" SolverEngine for SyGuS inputs
/// only maintains a (user-context) dependent state of SyGuS assertions, as
/// well as assertions corresponding to (recursive) function definitions. The
/// subsolver that solves SyGuS conjectures may be called to checkSat multiple
/// times, however, push/pop (which impact SyGuS constraints) impacts only the
/// main solver. This means that the conjecture being handled by the
/// subsolver is reconstructed when the SyGuS conjecture is updated. The key
/// property that this enables is that the subsolver does *not* get calls to
/// push/pop, although it may receive multiple check-synth calls if the
/// sygus conjecture is not updated.
///
/// In non-incremental mode, we do not use a subsolver.
pub struct SygusSolver {
    base: EnvObj,
    /// Reference to the parent SMT solver
    d_smtSolver: Weak<SmtSolver>,
    /// sygus variable declaration (from "declare-var")
    d_sygusVars: NodeList,
    /// sygus constraints
    d_sygusConstraints: NodeList,
    /// sygus assumptions
    d_sygusAssumps: NodeList,
    /// functions-to-synthesize
    d_sygusFunSymbols: NodeList,
    /// The current sygus conjecture
    d_conj: RefCell<Node>,
    /// The functions-to-synthesize that do not occur in the conjecture
    d_trivialFuns: RefCell<Vec<Node>>,
    /// Whether we need to reconstruct the sygus conjecture.
    ///
    /// The internal synthesis conjecture is stale if a sygus constraint or
    /// function-to-synthesize has been added since the last call to
    /// checkSynth.
    d_sygusConjectureStale: CDO<bool>,
    /// The (context-dependent) pointer to the subsolver we have constructed.
    /// This is used to verify if the current subsolver is current, in case
    /// user-context dependent pop has a occurred. If this pointer does not
    /// match d_subsolver, then d_subsolver must be reconstructed in this
    /// context.
    d_subsolverCd: CDO<Option<Weak<SolverEngine>>>,
    /// The subsolver we are using
    d_subsolver: RefCell<Option<Rc<SolverEngine>>>,
}

impl SygusSolver {
    pub fn new(env: &Rc<Env>, sms: &Rc<SmtSolver>) -> Self {
        let base = EnvObj::new(env);
        let u = base.userContext();
        SygusSolver {
            d_smtSolver: Rc::downgrade(sms),
            d_sygusVars: CDList::new(&u, None, None),
            d_sygusConstraints: CDList::new(&u, None, None),
            d_sygusAssumps: CDList::new(&u, None, None),
            d_sygusFunSymbols: CDList::new(&u, None, None),
            d_conj: RefCell::new(Node::null()),
            d_trivialFuns: RefCell::new(Vec::new()),
            d_sygusConjectureStale: CDO::new(&u, Some(&true)),
            d_subsolverCd: CDO::new(&u, Some(&None)),
            d_subsolver: RefCell::new(None),
            base,
        }
    }

    /// Add variable declaration.
    ///
    /// Declared SyGuS variables may be used in SyGuS constraints, in which
    /// they are assumed to be universally quantified.
    ///
    /// In SyGuS semantics, declared functions are treated in the same manner
    /// as declared variables, i.e. as universally quantified (function)
    /// variables which can occur in the SyGuS constraints that compose the
    /// conjecture to which a function is being synthesized. Thus declared
    /// functions should use this method as well.
    pub fn declareSygusVar(&self, var: &Node) {
        self.d_sygusVars.push_back(var);
        // don't need to set that the conjecture is stale
    }

    /// Add a function-to-synthesize declaration.
    ///
    /// The given type may not correspond to the actual function type but to
    /// a datatype encoding the syntax restrictions for the
    /// function-to-synthesize. In this case this information is stored to be
    /// used during solving.
    ///
    /// vars contains the arguments of the function-to-synthesize. These
    /// variables are also stored to be used during solving.
    ///
    /// isInv determines whether the function-to-synthesize is actually an
    /// invariant. This information is necessary if we are dumping a command
    /// corresponding to this declaration, so that it can be properly
    /// printed.
    pub fn declareSynthFun(&self, fn_: &Node, sygusType: &TypeNode, vars: &[Node]) {
        let nm = self.base.nodeManager();
        self.d_sygusFunSymbols.push_back(fn_);
        if !vars.is_empty() {
            let bvl = nm.mkNode(Kind::BOUND_VAR_LIST, vars);
            // use an attribute to mark its bound variable list
            SygusUtils::setSygusArgumentList(fn_, &bvl);
        }
        // whether sygus type encodes syntax restrictions
        if !sygusType.isNull() && sygusType.isDatatype() && sygusType.getDType().isSygus() {
            // use an attribute to mark its grammar
            SygusUtils::setSygusType(fn_, sygusType);
            // we now check for free variables for sygus operators in the
            // block
            self.checkDefinitionsSygusDt(fn_, sygusType);
        }

        // sygus conjecture is now stale
        self.d_sygusConjectureStale.set(&true);
    }

    /// Add a regular sygus constraint or assumption.
    pub fn assertSygusConstraint(&self, n: &Node, isAssume: bool) {
        let mut n = n.clone();
        if n.getKind() == Kind::AND {
            // miniscope, to account for forall handling below as child of AND
            for nc in n.begin() {
                self.assertSygusConstraint(&Node::from(nc), isAssume);
            }
            return;
        } else if n.getKind() == Kind::FORALL {
            // forall as constraint is equivalent to introducing its variables
            // and using a quantifier-free constraint.
            for v in n[0].begin() {
                self.declareSygusVar(&Node::from(v));
            }
            n = Node::from(&n[1]);
        }
        if isAssume {
            self.d_sygusAssumps.push_back(&n);
        } else {
            self.d_sygusConstraints.push_back(&n);
        }

        // sygus conjecture is now stale
        self.d_sygusConjectureStale.set(&true);
    }

    /// @return The list of sygus constraints.
    pub fn getSygusConstraints(&self) -> Vec<Node> {
        Self::listToVector(&self.d_sygusConstraints)
    }

    /// @return The list of sygus assumptions.
    pub fn getSygusAssumptions(&self) -> Vec<Node> {
        Self::listToVector(&self.d_sygusAssumps)
    }

    /// @return The declared sygus variables, including those introduced for
    /// invariant constraints, and the functions to synthesize.
    pub fn getSygusSymbols(&self) -> Vec<Node> {
        let mut syms = Self::listToVector(&self.d_sygusVars);
        syms.extend(Self::listToVector(&self.d_sygusFunSymbols));
        syms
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
    /// The regular and primed variables are retrieved from the declaration
    /// of the invariant-to-synthesize.
    pub fn assertSygusInvConstraint(&self, inv: &Node, pre: &Node, trans: &Node, post: &Node) {
        // build invariant constraint

        // get variables (regular and their respective primed versions)
        let mut terms: Vec<Node> = vec![inv.clone(), pre.clone(), trans.clone(), post.clone()];
        let mut vars: Vec<Node> = Vec::new();
        let mut primed_vars: Vec<Node> = Vec::new();
        // variables are built based on the invariant type
        let nm = self.base.nodeManager();
        let argTypes = inv.getType(None).getArgTypes();
        for tn in &argTypes {
            let v = NodeManager::mkBoundVar_type(tn);
            vars.push(v.clone());
            self.d_sygusVars.push_back(&v);
            let mut ss = crate::base::ostream::stringstream::new();
            stream!(&mut ss, v, "'");
            let pv = NodeManager::mkBoundVar(&ss.str(), tn);
            primed_vars.push(pv.clone());
            self.d_sygusVars.push_back(&pv);
        }

        // make relevant terms; 0 -> Inv, 1 -> Pre, 2 -> Trans, 3 -> Post
        for i in 0..4 {
            let op = terms[i].clone();
            let mut children: Vec<Node> = vec![op.clone()];
            // transition relation applied over both variable lists
            if i == 2 {
                children.extend(vars.iter().cloned());
                children.extend(primed_vars.iter().cloned());
            } else {
                children.extend(vars.iter().cloned());
            }
            terms[i] = nm.mkNode(Kind::APPLY_UF, &children);
            // make application of Inv on primed variables
            if i == 0 {
                let mut children: Vec<Node> = vec![op];
                children.extend(primed_vars.iter().cloned());
                terms.push(nm.mkNode(Kind::APPLY_UF, &children));
            }
        }
        // make constraints
        let mut conj: Vec<Node> = Vec::new();
        conj.push(nm.mkNode(Kind::IMPLIES, vec![terms[1].clone(), terms[0].clone()]));
        let term0_and_2 = nm.mkNode(Kind::AND, vec![terms[0].clone(), terms[2].clone()]);
        conj.push(nm.mkNode(Kind::IMPLIES, vec![term0_and_2, terms[4].clone()]));
        conj.push(nm.mkNode(Kind::IMPLIES, vec![terms[0].clone(), terms[3].clone()]));
        let constraint = nm.mkNode(Kind::AND, &conj);

        self.d_sygusConstraints.push_back(&constraint);

        // sygus conjecture is now stale
        self.d_sygusConjectureStale.set(&true);
    }

    /// Assert a synthesis conjecture to the current context and call
    /// check().  Returns sat, unsat, or unknown result.
    ///
    /// The actual synthesis conjecture is built based on the previously
    /// communicated information to this module (universal variables, defined
    /// functions, functions-to-synthesize, and which constraints compose it).
    /// The built conjecture is a higher-order formula of the form
    ///
    /// exists f1...fn . forall v1...vn. F1...Fn
    ///
    /// in which f1...fn are the functions-to-synthesize, v1...vn are the
    /// declared universal variables and F1...Fn are the sygus constraints.
    ///
    /// @param isNext Whether we are asking for the next synthesis solution
    /// (if using incremental).
    pub fn checkSynth(&self, isNext: bool) -> SynthResult {
        let smtSolver = self.d_smtSolver.get();
        // if applicable, check if the subsolver is the correct one
        if !isNext {
            // if we are not using check-synth-next, we always reconstruct the
            // solver.
            self.d_sygusConjectureStale.set(&true);
        }
        if self.usingSygusSubsolver() && !self.isSubsolverCurrent() {
            // this can occur if we backtrack to a place where we were using a
            // different subsolver than the current one. In this case, we
            // should reconstruct the subsolver.
            self.d_sygusConjectureStale.set(&true);
        }
        if *self.d_sygusConjectureStale.get() {
            let nm = self.base.nodeManager();
            // build synthesis conjecture from asserted constraints and
            // declared variables/functions
            let mut body = nm.mkAnd(&Self::listToVector(&self.d_sygusConstraints));
            // note that if there are no constraints, then assumptions are
            // irrelevant
            if !self.d_sygusConstraints.empty() && !self.d_sygusAssumps.empty() {
                let bodyAssump = nm.mkAnd(&Self::listToVector(&self.d_sygusAssumps));
                body = nm.mkNode(Kind::IMPLIES, vec![bodyAssump, body]);
            }
            body = body.notNode();
            if !self.d_sygusVars.empty() {
                let boundVars =
                    nm.mkNode(Kind::BOUND_VAR_LIST, Self::listToVector(&self.d_sygusVars));
                body = nm.mkNode(Kind::EXISTS, vec![boundVars, body]);
            }
            let mut inferTrivial = true;
            // cannot omit unused functions if in incremental or sygus-stream
            {
                let opts = self.base.options();
                let opts = opts.borrow();
                if opts.quantifiers().sygusStream || opts.base().incrementalSolving {
                    inferTrivial = false;
                }
            }
            // Mark functions that do not occur in the conjecture as trivial,
            // and do not solve for them.
            let mut ntrivSynthFuns: Vec<Node> = Vec::new();
            if inferTrivial {
                // must expand definitions first
                // We consider free variables in the rewritten form of the
                // *body* of the existential, not the rewritten form of the
                // existential itself, which could permit eliminating
                // variables that are equal to terms involving functions to
                // synthesize.
                let mut ppBody = if body.getKind() == Kind::EXISTS {
                    Node::from(&body[1])
                } else {
                    body.clone()
                };
                ppBody = smtSolver.getPreprocessor().applySubstitutions(&ppBody);
                ppBody = self.base.rewrite(&ppBody);
                let mut vs: HashSet<Node> = HashSet::default();
                expr::getVariables(&TNode::from(&ppBody), &mut vs);
                for i in 0..2 {
                    let mut trivialFuns = self.d_trivialFuns.borrow_mut();
                    trivialFuns.clear();
                    for f in &self.d_sygusFunSymbols {
                        if vs.contains(&*f) {
                            ntrivSynthFuns.push(f.clone());
                        } else {
                            trivialFuns.push(f.clone());
                        }
                    }
                    // we could have dependencies from the grammars of
                    // functions-to-synthesize to trivial functions, account
                    // for this as well
                    if i == 0 && !trivialFuns.is_empty() {
                        let prevSize = vs.len();
                        for f in &ntrivSynthFuns {
                            let tnp = SygusUtils::getSygusType(f);
                            if tnp.isNull() {
                                continue;
                            }
                            dt_sygus_utils::getFreeVariablesSygusType(&tnp, &mut vs);
                        }
                        if vs.len() == prevSize {
                            // no new symbols found
                            break;
                        }
                    } else {
                        break;
                    }
                }
            } else {
                ntrivSynthFuns = Self::listToVector(&self.d_sygusFunSymbols);
            }
            body = if ntrivSynthFuns.is_empty() {
                body.negate()
            } else {
                SygusUtils::mkSygusConjecture_noattr(&nm, &ntrivSynthFuns, &body)
            };

            self.d_sygusConjectureStale.set(&false);

            *self.d_conj.borrow_mut() = body.clone();

            // if we are using a subsolver, initialize it now
            if self.usingSygusSubsolver() {
                // we generate a new solver engine to do the SyGuS query
                let mut subsolver: Option<Rc<SolverEngine>> = None;
                {
                    let as_ = smtSolver.getAssertions();
                    // eikon: a copy of options(), as the parent's options are
                    // in a RefCell.
                    let mut opts = Options::default();
                    opts.copyValues(&self.base.options().borrow());
                    self.initializeSygusSubsolver(&mut subsolver, &as_, &opts);
                }
                let subsolver = subsolver.expect("a subsolver");

                // store the pointer (context-dependent)
                self.d_subsolverCd.set(&Some(Rc::downgrade(&subsolver)));
                *self.d_subsolver.borrow_mut() = Some(subsolver.clone());

                // also assert the internal SyGuS conjecture
                subsolver.assertFormula(&body);
            }
        } else {
            Assert!(self.d_subsolver.borrow().is_some());
        }
        let r: Result = if self.usingSygusSubsolver() {
            let subsolver = self.d_subsolver.borrow().clone().expect("a subsolver");
            subsolver.checkSat()
        } else {
            let query: Vec<Node> = vec![self.d_conj.borrow().clone()];
            // use a single call driver
            let sdsc = SmtDriverSingleCall::new(&self.base.env(), &smtSolver, None);
            (&sdsc as &dyn SmtDriver).checkSat(&query)
        };
        // The result returned by the above call is typically "unknown", which
        // may or may not correspond to a state in which we solved the
        // conjecture successfully. Instead we call getSynthSolutions below.
        // If this returns true, then we were successful. In this case, we set
        // the synthesis result to "solution".
        //
        // This behavior is done for 2 reasons:
        // (1) if we do not negate the synthesis conjecture, the subsolver in
        // some cases cannot answer "sat", e.g. in the presence of recursive
        // function definitions. Instead the SyGuS language standard itself
        // indicates that a correct solution for a conjecture is one where the
        // synthesis conjecture is *T-valid* (in the presence of defined
        // recursive functions). In other words, a SyGuS query asks to prove
        // that the conjecture is valid when witnessed by the given solution.
        // (2) we do not want the solver to explicitly answer "unsat" by
        // giving an unsatisfiable set of formulas to the underlying
        // PropEngine, or otherwise we will not be able to ask for further
        // solutions. This is critical for incremental solving where multiple
        // solutions are returned for the same set of constraints. Thus, the
        // internal SyGuS solver will mark unknown with
        // IncompleteId::QUANTIFIERS_SYGUS_SOLVED. Furthermore, this id may be
        // overwritten by other means of incompleteness, so we cannot rely on
        // this identifier being the final reason for unknown.
        //
        // Thus, we use getSynthSolutions as means of knowing the conjecture
        // was solved.
        let mut sol_map: BTreeMap<Node, Node> = BTreeMap::new();
        if r.getStatus() == Status::UNSAT {
            // unsat means no solution
            SynthResult::new(SynthResultStatus::NO_SOLUTION, None)
        } else if self.getSynthSolutions(&mut sol_map) {
            // if we have solutions, we return "solution"
            // Check that synthesis solutions satisfy the conjecture
            if self.base.options().borrow().smt().checkSynthSol {
                let as_ = smtSolver.getAssertions();
                self.checkSynthSolution(&as_, &sol_map);
            }
            SynthResult::new(SynthResultStatus::SOLUTION, None)
        } else {
            // otherwise, we return "unknown"
            SynthResult::new(
                SynthResultStatus::UNKNOWN,
                Some(UnknownExplanation::UNKNOWN_REASON),
            )
        }
    }

    /// Get synth solution.
    ///
    /// This method returns true if we are in a state immediately preceded by
    /// a successful call to checkSynth.
    ///
    /// This method adds entries to sol_map that map functions-to-synthesize
    /// with their solutions, for all active conjectures. This should be
    /// called immediately after the solver answers unsat for sygus input.
    ///
    /// Specifically, given a sygus conjecture of the form
    ///   exists x1...xn. forall y1...yn. P( x1...xn, y1...yn )
    /// where x1...xn are second order bound variables, we map each xi to
    /// lambda term in sol_map such that
    ///    forall y1...yn. P( sol_map[x1]...sol_map[xn], y1...yn )
    /// is a valid formula.
    pub fn getSynthSolutions(&self, solMap: &mut BTreeMap<Node, Node>) -> bool {
        let mut ret = false;
        if self.usingSygusSubsolver() {
            // use the call to get the synth solutions from the subsolver
            let subsolver = self.d_subsolver.borrow().clone();
            if let Some(subsolver) = subsolver {
                ret = subsolver.getSubsolverSynthSolutions(solMap);
            }
        } else {
            ret = self.getSubsolverSynthSolutions(solMap);
        }
        if ret {
            // also get solutions for trivial functions to synthesize
            for f in self.d_trivialFuns.borrow().iter() {
                let sf = SygusUtils::mkSygusTermFor(f);
                AssertEqual!(f.getType(None), sf.getType(None));
                solMap.insert(f.clone(), sf);
            }
        }
        ret
    }

    /// Same as above, but used for getting synthesis solutions from a
    /// "subsolver" that has been initialized to assert the synthesis
    /// conjecture as a normal assertion.
    ///
    /// This method returns true if we are in a state immediately preceded by
    /// a successful call to checkSat, where this SolverEngine has an
    /// asserted synthesis conjecture.
    pub fn getSubsolverSynthSolutions(&self, solMap: &mut BTreeMap<Node, Node>) -> bool {
        let mut solMapn: BTreeMap<Node, BTreeMap<Node, Node>> = BTreeMap::new();
        // fail if the theory engine does not have synthesis solutions
        let qe = self.d_smtSolver.get().getQuantifiersEngine();
        match qe {
            Some(qe) if qe.getSynthSolutions(&mut solMapn) => {}
            _ => return false,
        }
        for cs in solMapn.values() {
            for (k, v) in cs {
                solMap.insert(k.clone(), v.clone());
            }
        }
        true
    }

    /// Return true if we can trust the result of synthesis based on the
    /// options. This is false if, e.g., the sygus sampling mode is set to
    /// trust.
    pub fn canTrustSynthesisResult(opts: &Options) -> bool {
        opts.quantifiers().cegisSample != CegisSampleMode::TRUST
    }

    /// Get the list of functions-to-synthesize and their sygus types, in the
    /// order they were declared.
    pub fn getSynthFunctions(&self) -> Vec<(Node, TypeNode)> {
        let mut funs: Vec<(Node, TypeNode)> = Vec::new();
        for f in &self.d_sygusFunSymbols {
            let f: Node = f.clone();
            let st = SygusUtils::getSygusType(&f);
            funs.push((f.clone(), st));
        }
        funs
    }

    /// Check that a solution to a synthesis conjecture is indeed a solution.
    ///
    /// The check is made by determining if the negation of the synthesis
    /// conjecture in which the functions-to-synthesize have been replaced by
    /// the synthesized solutions, which is a quantifier-free formula, is
    /// unsatisfiable. If not, then the found solutions are wrong.
    ///
    /// @param as The background assertions, which may include define-fun
    /// and define-fun-rec,
    /// @param sol_map Map from functions-to-synthesize to their solution (of
    /// the same type) for the asserted synthesis conjecture.
    fn checkSynthSolution(&self, as_: &Assertions, sol_map: &BTreeMap<Node, Node>) {
        if self.base.isVerboseOn(1) {
            let v = self.base.verbose(1);
            stream!(
                &mut *v.borrow_mut(),
                "SyGuS::checkSynthSolution: checking synthesis solution",
                endl
            );
        }
        let canTrustResult = Self::canTrustSynthesisResult(&self.base.options().borrow());
        if !canTrustResult {
            let w = self.base.warning();
            stream!(
                &mut *w.borrow_mut(),
                "Running check-synth-sol is not guaranteed to pass with the current options.",
                endl
            );
        }
        if sol_map.is_empty() {
            InternalError!("SygusSolver::checkSynthSolution(): Got empty solution!");
        }
        // the set of synthesis conjectures in our assertions
        let conjs: Vec<Node> = vec![self.d_conj.borrow().clone()];
        // For each of the above conjectures, the functions-to-synthesis and
        // their solutions. This is used as a substitution below.
        let fsubs = Subs::default();
        let psubs = Subs::default();
        let mut eqs: Vec<Node> = Vec::new();
        for (k, v) in sol_map {
            fsubs.add(k, Some(v));
            psubs.add(k, None);
            eqs.push(k.eqNode(v));
        }

        // Build conjecture from original assertions
        // check all conjectures
        let nm = self.base.nodeManager();
        let smtSolver = self.d_smtSolver.get();
        // eikon: cvc5 enables --cegqi-bv in checkOpts here, as sygus disables
        // it; safe mode disables it in every solver (setDefaultsPre), and
        // eikon has no such option.
        let mut checkOpts = Options::default();
        checkOpts.copyValues(&self.base.options().borrow());
        for conj in &conjs {
            // Start new SMT engine to check solutions
            let mut solChecker: Option<Rc<SolverEngine>> = None;
            self.initializeSygusSubsolver(&mut solChecker, as_, &checkOpts);
            let solChecker = solChecker.expect("a subsolver");
            {
                let opts = solChecker.getOptions();
                let mut opts = opts.borrow_mut();
                opts.write_smt().checkSynthSol = false;
                opts.write_quantifiers().sygusRecFun = false;
            }
            let mut conjBody = if conj.getKind() == Kind::FORALL {
                Node::from(&conj[1])
            } else {
                conj.negate()
            };
            // we must apply substitutions here, since define-fun may contain
            // the function-to-synthesize, which needs to be substituted.
            conjBody = smtSolver.getPreprocessor().applySubstitutions(&conjBody);
            // Apply solution map to conjecture body
            conjBody = self.base.rewrite(&fsubs.apply(&conjBody));
            // if fwd-decls, the above may contain functions-to-synthesize as
            // free variables. In this case, we add (higher-order) equalities
            // and replace functions-to-synthesize with skolems.
            if expr::hasFreeVar(&TNode::from(&conjBody)) {
                let mut conjAndSol: Vec<Node> = vec![conjBody];
                conjAndSol.extend(eqs.iter().cloned());
                conjBody = nm.mkAnd(&conjAndSol);
                conjBody = self.base.rewrite(&psubs.apply(&conjBody));
            }

            if self.base.isVerboseOn(1) {
                let v = self.base.verbose(1);
                stream!(
                    &mut *v.borrow_mut(),
                    "SyGuS::checkSynthSolution: -- body substitutes to ",
                    conjBody,
                    endl
                );
            }
            solChecker.assertFormula(&conjBody);
            let r = solChecker.checkSat();
            if self.base.isVerboseOn(1) {
                let v = self.base.verbose(1);
                stream!(
                    &mut *v.borrow_mut(),
                    "SyGuS::checkSynthSolution: result is ",
                    r,
                    endl
                );
            }
            if r.getStatus() == Status::UNSAT {
                continue;
            }
            let mut hardFailure = canTrustResult;
            let msg = if r.getStatus() == Status::SAT {
                "SygusSolver::checkSynthSolution(): produced solution leads to satisfiable \
                 negated conjecture."
            } else {
                hardFailure = false;
                "SygusSolver::checkSynthSolution(): could not check solution, result unknown."
            };
            if hardFailure {
                InternalError!("{}", msg);
            } else {
                let w = self.base.warning();
                stream!(&mut *w.borrow_mut(), msg, endl);
            }
        }
    }

    /// Check definitions sygus datatype. This checks that the sygus
    /// datatype tn does not contain any free variables in its grammar.
    /// If it does, a LogicException is thrown.
    fn checkDefinitionsSygusDt(&self, fn_: &Node, tn: &TypeNode) {
        let mut processed: HashSet<TypeNode> = HashSet::default();
        let mut toProcess: Vec<TypeNode> = vec![tn.clone()];
        let mut index = 0;
        while index < toProcess.len() {
            let tnp = toProcess[index].clone();
            index += 1;
            Assert!(tnp.isDatatype());
            Assert!(tnp.getDType().isSygus());
            let dt = tnp.getDType();
            let cons = dt.getConstructors();
            let mut scope: HashSet<TNode> = HashSet::default();
            // we allow other functions
            for f in &self.d_sygusFunSymbols {
                scope.insert(TNode::from(&*f));
            }
            let dtl = dt.getSygusVarList();
            if !dtl.isNull() {
                for v in dtl.begin() {
                    scope.insert(v.clone());
                }
            }
            for c in cons.iter() {
                let op = c.getSygusOp();
                // check for free variables here
                if expr::hasFreeVariablesScope(&TNode::from(&op), &mut scope) {
                    let mut ss = crate::base::ostream::stringstream::new();
                    stream!(
                        &mut ss,
                        "ERROR: cannot process term ",
                        op,
                        " with free variables in grammar of ",
                        fn_
                    );
                    throw!(LogicException::new(ss.str()));
                }
                // also must consider the arguments
                for j in 0..c.getNumArgs() {
                    let tnc = c.getArgType(j);
                    if tnc.isSygusDatatype() && !processed.contains(&tnc) {
                        toProcess.push(tnc.clone());
                        processed.insert(tnc);
                    }
                }
            }
        }
        // The grammar must derive a finite term, since otherwise enumerating
        // the values of its datatype does not terminate. Compute the
        // productive non-terminals as a least fixed point, in time linear in
        // the size of the grammar: a constructor is productive once all of its
        // non-terminal arguments are. Other arguments, such as the payload of
        // (Constant T), are leaves.
        let mut users: HashMap<TypeNode, Vec<usize>> = HashMap::default();
        let mut pending: Vec<usize> = Vec::new();
        let mut owner: Vec<TypeNode> = Vec::new();
        let mut productive: Vec<TypeNode> = Vec::new();
        let mut isProductive: HashSet<TypeNode> = HashSet::default();
        for tnp in &toProcess {
            for c in tnp.getDType().getConstructors().iter() {
                let mut npending = 0;
                for j in 0..c.getNumArgs() {
                    let tnc = c.getArgType(j);
                    if tnc.isSygusDatatype() {
                        users.entry(tnc).or_default().push(owner.len());
                        npending += 1;
                    }
                }
                pending.push(npending);
                owner.push(tnp.clone());
                if npending == 0 && isProductive.insert(tnp.clone()) {
                    productive.push(tnp.clone());
                }
            }
        }
        // productive doubles as the worklist
        let mut i = 0;
        while i < productive.len() {
            if let Some(us) = users.get(&productive[i]) {
                for &k in us {
                    pending[k] -= 1;
                    if pending[k] == 0 && isProductive.insert(owner[k].clone()) {
                        productive.push(owner[k].clone());
                    }
                }
            }
            i += 1;
        }
        if !isProductive.contains(tn) {
            let mut ss = crate::base::ostream::stringstream::new();
            stream!(
                &mut ss,
                "ERROR: the grammar of ",
                fn_,
                " does not derive any finite term"
            );
            throw!(LogicException::new(ss.str()));
        }
    }

    /// Converts a list of constraints to a vector
    fn listToVector(list: &NodeList) -> Vec<Node> {
        list.into_iter().map(|n| n.clone()).collect()
    }

    /// Initialize SyGuS subsolver based on the assertions from the "main"
    /// solver. This is used for check-synth using a subsolver, and for
    /// check-synth-sol. This constructs a subsolver se with options opts, and
    /// makes calls to add all define-fun and auxilary assertions.
    fn initializeSygusSubsolver(
        &self,
        se: &mut Option<Rc<SolverEngine>>,
        as_: &Assertions,
        opts: &Options,
    ) {
        let ssi = SubsolverSetupInfo::new_env_opts(&self.base.env(), opts);
        initializeSubsolver(&self.base.nodeManager(), se, &ssi, None, None);
        let se = se.as_ref().expect("a subsolver");
        let mut processed: HashSet<Node> = HashSet::default();
        // if we did not spawn a subsolver for the main check, the overall
        // SyGuS conjecture has been added as an assertion. Do not add it
        // here, which is important for check-synth-sol. Adding this also has
        // no impact when spawning a subsolver for the main check.
        processed.insert(self.d_conj.borrow().clone());
        // carry the ordinary define-fun definitions
        let alistDefs = as_.getAssertionListDefinitions();
        for def in alistDefs {
            // only consider define-fun, represented as (= f (lambda ...)).
            if def.getKind() == Kind::EQUAL {
                Assert!(def[0].isVar());
                let mut formals: Vec<Node> = Vec::new();
                let mut dbody = Node::from(&def[1]);
                if def[1].getKind() == Kind::LAMBDA {
                    formals.extend(def[1][0].begin().map(Node::from));
                    dbody = Node::from(&dbody[1]);
                }
                se.defineFunction(&Node::from(&def[0]), &formals, &dbody, None);
                processed.insert(def.clone());
            }
        }
        // Also assert auxiliary assertions, which typically correspond to
        // quantified formulas for define-fun-rec only.
        let alist = as_.getAssertionList();
        for a in alist {
            // ignore definitions here
            if !processed.contains(&*a) {
                se.assertFormula(&a);
            }
        }
    }

    /// Are we using a subsolver for the SyGuS query?
    fn usingSygusSubsolver(&self) -> bool {
        // use SyGuS subsolver if in incremental mode
        self.base.options().borrow().base().incrementalSolving
    }

    /// eikon: `d_subsolverCd.get() == d_subsolver.get()`, comparing the
    /// subsolvers by address.
    fn isSubsolverCurrent(&self) -> bool {
        let cd = self.d_subsolverCd.get().clone();
        let cur = self.d_subsolver.borrow();
        match (cd, cur.as_ref()) {
            (None, None) => true,
            (Some(w), Some(s)) => std::ptr::eq(w.as_ptr(), Rc::as_ptr(s)),
            _ => false,
        }
    }
}
