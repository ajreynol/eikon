//! Port of src/smt/check_models.{h,cpp}.
//!
//! Utility for checking models.
//!
//! eikon: the model is a `&dyn TheoryModel`. Left out, as safe mode excludes
//! them (docs/porting.md, "Safe mode decides the scope"): the refusal of a
//! model with a separation logic heap, and the warning for `--fmf-fun`
//! (expert, and set only off), which also made the failure soft.

use std::rc::Rc;

use crate::base::ostream::{endl, stringstream};
use crate::context::cdlist::CDList;
use crate::expr::node::{Node, TNode};
use crate::expr::non_closed_node_converter::NonClosedNodeConverter;
use crate::options::options::Options;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::expand_definitions::ExpandDefs;
use crate::smt::set_defaults::SetDefaults;
use crate::theory::smt_engine_subsolver::{SubsolverSetupInfo, initializeSubsolver};
use crate::theory::theory_model::TheoryModel;
use crate::theory::{THEORY_BOOL, TheoryId};
use crate::util::hash::{HashMap, HashSet};
use crate::util::result::{Result, Status};
use crate::{InternalError, Kind, stream};

/// Collect the theories of the subterms of n, and of their types, into
/// theories.
fn getTheoriesOf(env: &Env, n: &Node, theories: &mut Vec<TheoryId>) {
    let mut visited: HashSet<TNode> = HashSet::default();
    let mut visit: Vec<TNode> = vec![TNode::from(n)];
    while let Some(cur) = visit.pop() {
        if !visited.contains(&cur) {
            visited.insert(cur.clone());
            // get the theories of the term and its type
            let tid = env.theoryOf_node(&cur);
            if !theories.contains(&tid) {
                theories.push(tid);
            }
            let ttid = env.theoryOf(&cur.getType(None));
            if ttid != tid && !theories.contains(&ttid) {
                theories.push(ttid);
            }
            visit.extend(cur.begin().cloned());
        }
    }
}

/// This utility is responsible for checking the current model.
pub struct CheckModels {
    base: EnvObj,
}

impl CheckModels {
    pub fn new(e: &Rc<Env>) -> Self {
        Self {
            base: EnvObj::new(e),
        }
    }

    /// Check model m against the current set of input assertions al.
    ///
    /// This throws an exception if we fail to verify that m is a proper model
    /// given assertion list al based on the model checking policy.
    ///
    /// @param m           The model to check.
    /// @param al          The input assertions.
    /// @param hardFailure True have a failed model check should result in an
    ///                    InternalError rather than only issue a warning.
    pub fn checkModel(&self, m: &dyn TheoryModel, al: &CDList<Node>, hardFailure: bool) {
        // Throughout, we use verbose(1) to give diagnostic output.
        //
        // If this function is running, the user gave --check-model (or equivalent),
        // and if verbose(1) is on, the user gave --verbose (or equivalent).

        // expand definitions module and substitutions
        let env = self.base.env();
        let expDef = ExpandDefs::new(&env);

        let tls = env.getTopLevelSubstitutions();
        let sm = tls.get();
        let mut cache: HashMap<Node, Node> = HashMap::default();
        // the list of assertions that did not rewrite to true
        let mut noCheckList: Vec<Node> = Vec::new();
        let verbose = self.base.verbose(1);
        // Now go through all our user assertions checking if they're satisfied.
        for assertion in al {
            let assertion = assertion.clone();
            stream!(
                &mut *verbose.borrow_mut(),
                "SolverEngine::checkModel(): checking assertion ",
                &assertion,
                endl
            );

            // Apply any define-funs from the problem. We do not expand theory symbols
            // like integer division here. Hence, the code below is not able to properly
            // evaluate e.g. divide-by-zero. This is intentional since the evaluation
            // is not trustworthy, since the UF introduced by expanding definitions may
            // not be properly constrained.
            let mut n = sm.apply(&assertion, None);
            stream!(
                &mut *verbose.borrow_mut(),
                "SolverEngine::checkModel(): -- substitutes to ",
                &n,
                endl
            );

            // Expand definitions, which is required for being accurate for operators
            // that expand involving skolems during preprocessing. Not doing this will
            // increase the spurious warnings raised by this class.
            n = expDef.expandDefinitions_cache(&n, &mut cache);
            let mut processed = false;
            let mut nval;
            loop {
                let mut checkAgain = false;
                stream!(
                    &mut *verbose.borrow_mut(),
                    "SolverEngine::checkModel(): -- expands to ",
                    &n,
                    endl
                );

                n = self.base.rewrite(&n);
                stream!(
                    &mut *verbose.borrow_mut(),
                    "SolverEngine::checkModel(): -- rewrites to ",
                    &n,
                    endl
                );

                nval = m.getValue(&n);
                stream!(
                    &mut *verbose.borrow_mut(),
                    "SolverEngine::checkModel(): -- get value : ",
                    &n,
                    endl
                );

                if nval.isConst() && *nval.getConst::<bool>() {
                    // assertion is true, everything is fine
                    processed = true;
                    break;
                }

                // Otherwise, we did not succeed in showing the current assertion to be
                // true. This may either indicate that our model is wrong, or that we
                // cannot check it. The latter may be the case for several reasons. One
                // example is the occurrence of partial operators. Another example are
                // quantified formulas, which are not checkable, although we assign them
                // to true/false based on the satisfying assignment. However, quantified
                // formulas can be modified during preprocess, so they may not correspond
                // to those in the satisfying assignment. Hence we throw warnings for
                // assertions that do not simplify to either true or false. Other theories
                // such as non-linear arithmetic (in particular, transcendental functions)
                // also have the property of not being able to be checked precisely here.
                // Note that warnings like these can be avoided for quantified formulas
                // by making preprocessing passes explicitly record how they
                // rewrite quantified formulas (see cvc4-wishues#43).
                if !nval.isConst() {
                    n = expDef.expandDefinitions_cache(&nval, &mut cache);
                    if n != nval {
                        // It could be that we can expand again after simplifying. This is
                        // the case e.g. if a quantified formula with division is simplified
                        // to a quantifier-free formula.
                        checkAgain = true;
                    } else {
                        // Note that we must be a "closed" term, i.e. one that can be
                        // given in an assertion.
                        if self.base.options().borrow().smt().checkModelSubsolver
                            && NonClosedNodeConverter::isClosed(&env, &nval)
                        {
                            // satisfiability call
                            let mut subOptions = Options::default();
                            subOptions.copyValues(&self.base.options().borrow());
                            SetDefaults::disableChecking(&mut subOptions);
                            // initialize the subsolver
                            let ssi = SubsolverSetupInfo::new_env_opts(&env, &subOptions);
                            let mut checkModelChecker = None;
                            initializeSubsolver(
                                &self.base.nodeManager(),
                                &mut checkModelChecker,
                                &ssi,
                                None,
                                None,
                            );
                            let checkModelChecker =
                                checkModelChecker.expect("made by initializeSubsolver");
                            checkModelChecker.assertFormula(&nval);
                            let r = checkModelChecker.checkSat();
                            if r == Result::new(Status::SAT, None) {
                                processed = true;
                                break;
                            }
                        }
                        // Not constant, print a less severe warning message here.
                        let warning = self.base.warning();
                        stream!(
                            &mut *warning.borrow_mut(),
                            "Warning : SolverEngine::checkModel(): cannot check simplified \
                             assertion : ",
                            &nval,
                            endl
                        );
                        noCheckList.push(nval.clone());
                        processed = true;
                        break;
                    }
                }
                if !checkAgain {
                    break;
                }
            }
            // If processed in the loop above, we go to the next term
            if processed {
                continue;
            }
            // Assertions that simplify to false result in an InternalError or
            // Warning being thrown below (when hardFailure is false).
            stream!(
                &mut *verbose.borrow_mut(),
                "SolverEngine::checkModel(): *** PROBLEM: EXPECTED `TRUE' ***",
                endl
            );
            let mut ss = stringstream::new();
            stream!(
                &mut ss,
                "SolverEngine::checkModel(): ",
                "ERRORS SATISFYING ASSERTIONS WITH MODEL"
            );
            let mut ssdet = stringstream::new();
            stream!(
                &mut ssdet,
                ":",
                endl,
                "assertion:     ",
                &assertion,
                endl,
                "simplifies to: ",
                &nval,
                endl,
                "expected `true'.",
                endl,
                "Run with `--check-models -v' for additional diagnostics."
            );
            if hardFailure {
                // compute the theories involved, e.g. for the sake of issue tracking.
                // to ensure minimality, if this is a topmost AND, miniscope
                let mut nmin = n.clone();
                while nmin.getKind() == Kind::AND {
                    for nc in &nmin.clone() {
                        if m.getValue(nc) == nval {
                            nmin = Node::from(nc);
                            break;
                        }
                    }
                }
                // collect the theories of the assertion
                let mut theories: Vec<TheoryId> = Vec::new();
                getTheoriesOf(&env, &nmin, &mut theories);
                theories.sort();
                stream!(&mut ss, " {");
                for tid in theories {
                    if tid != THEORY_BOOL {
                        stream!(&mut ss, " ", tid);
                    }
                }
                stream!(&mut ss, " }");
                // internal error if hardFailure is true
                InternalError!("{}{}", ss.str(), ssdet.str());
            } else {
                let warning = self.base.warning();
                stream!(&mut *warning.borrow_mut(), ss.str(), ssdet.str(), endl);
            }
        }
        if noCheckList.is_empty() {
            stream!(
                &mut *verbose.borrow_mut(),
                "SolverEngine::checkModel(): all assertions checked out OK !",
                endl
            );
        }
        // if the noCheckList is non-empty, we could expand definitions on this list
        // and check satisfiability
    }
}
