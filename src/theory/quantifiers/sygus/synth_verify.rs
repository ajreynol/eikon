//! Port of src/theory/quantifiers/sygus/synth_verify.{h,cpp}.
//!
//! Class for verifying queries for synthesis solutions
//!
//! eikon: the oracle checker is left out. cvc5 adds the I/O pairs of oracle
//! functions to the query and re-verifies when a model calls an oracle again,
//! and checks the model in assertion builds or when there are oracles; safe
//! mode has none (`--oracles` is expert), so only the check of assertion
//! builds is kept. The overloads of `verify` are `verify` (with the model)
//! and `verify_query`. Trace output is omitted, as in the safe build.

use std::rc::Rc;

use crate::Assert;
use crate::base::configuration::Configuration;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm as expr;
use crate::options::language::Language;
use crate::options::options::Options;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::set_defaults::SetDefaults;
use crate::theory::logic_info::LogicInfo;
use crate::theory::quantifiers::sygus::term_database_sygus::TermDbSygus;
use crate::theory::smt_engine_subsolver::{SubsolverSetupInfo, checkWithSubsolver_vars};
use crate::util::hash::HashSet;
use crate::util::result::{Result, Status};

/// Class for verifying queries corresponding to synthesis conjectures
pub struct SynthVerify {
    base: EnvObj,
    /// Pointer to the term database sygus
    d_tds: Rc<TermDbSygus>,
    /// The options for subsolver calls
    d_subOptions: Options,
    /// The logic info for subsolver calls
    d_subLogicInfo: Rc<LogicInfo>,
}

impl SynthVerify {
    pub fn new(env: &Rc<Env>, tds: &Rc<TermDbSygus>) -> Self {
        let base = EnvObj::new(env);
        let d_subLogicInfo = base.logicInfo();
        // determine the options to use for the verification subsolvers we
        // spawn we start with the provided options
        let mut d_subOptions = Options::default();
        d_subOptions.copyValues(&base.options().borrow());
        // limit the number of instantiation rounds on subcalls
        // eikon: --sygus-verify-inst-max-rounds is expert, so its value is
        // its default.
        d_subOptions.write_quantifiers().instMaxRounds = 10;
        // Disable sygus on the subsolver. This is particularly important since
        // it ensures that recursive function definitions have the standard
        // ownership instead of being claimed by sygus in the subsolver.
        d_subOptions.write_base().inputLanguage = Language::LANG_SMTLIB_V2_6;
        d_subOptions.write_quantifiers().sygus = false;
        // use tangent planes by default, since we want to put effort into
        // the verification step for sygus queries with non-linear arithmetic
        if !d_subOptions.arith().nlExtTangentPlanesWasSetByUser {
            d_subOptions.write_arith().nlExtTangentPlanes = true;
        }
        // we must use the same setting for datatype selectors, since shared
        // selectors can appear in solutions
        d_subOptions.write_datatypes().dtSharedSelectors =
            base.options().borrow().datatypes().dtSharedSelectors;
        d_subOptions.write_datatypes().dtSharedSelectorsWasSetByUser = true;
        // disable checking
        SetDefaults::disableChecking(&mut d_subOptions);
        Self {
            base,
            d_tds: Rc::clone(tds),
            d_subOptions,
            d_subLogicInfo,
        }
    }

    /// Verification call, which takes into account specific aspects of the
    /// synthesis conjecture, e.g. recursive function definitions.
    ///
    /// @param query The query corresponding to the negated body of the
    /// synthesis conjecture
    /// @param vars The skolem variables witnessing the counterexample
    /// @param mvs If satisfiable, these contain the model value for vars
    /// @return The result of whether query is satisfiable.
    pub fn verify(&self, query: &Node, vars: &[Node], mvs: &mut Vec<Node>) -> Result {
        let queryp = self.preprocessQueryInternal(query);
        if queryp.isConst() {
            if !*queryp.getConst::<bool>() {
                return Result::new(Status::UNSAT, None);
            } else if vars.is_empty() {
                return Result::new(Status::SAT, None);
            }
            // sat, but we need to get arbtirary model values below
        }
        let ssi = SubsolverSetupInfo::new(
            &self.d_subOptions,
            &self.d_subLogicInfo,
            Some(&self.base.env().getResourceManager()),
        );
        let timeout = self
            .base
            .options()
            .borrow()
            .quantifiers()
            .sygusVerifyTimeout;
        let r =
            checkWithSubsolver_vars(&queryp, vars, mvs, &ssi, Some(timeout != 0), Some(timeout));
        // we try to learn models for "sat" and "unknown" here
        if r.getStatus() != Status::UNSAT {
            // check whether the query is satisfied by the model
            if Configuration::isAssertionBuild() {
                Assert!(vars.len() == mvs.len());
                // the values for the query should be a complete model
                let mut squery = query.substitute_iter(vars, &mvs[..], None);
                squery = self.d_tds.rewriteNode(&squery);
                // If the query did not simplify to true, then it may be that
                // the value for an oracle function was not what we expected
                // (eikon: there are none, see above); if it simplified to
                // false, the result should have been unknown, or else this
                // indicates a check-model failure.
                if squery.isConst() && !*squery.getConst::<bool>() {
                    Assert!(r.getStatus() == Status::UNKNOWN);
                }
            }
        }
        r
    }

    /// Same as above, without getting a model.
    pub fn verify_query(&self, query: &Node) -> Result {
        let vars: Vec<Node> = Vec::new();
        let mut mvs: Vec<Node> = Vec::new();
        self.verify(query, &vars, &mut mvs)
    }

    /// Preprocess query internal. This returns the rewritten form of query
    /// and includes all relevant function definitions, i.e. those that occur
    /// in query. These are added as top-level conjuncts to the returned
    /// formula.
    fn preprocessQueryInternal(&self, query: &Node) -> Node {
        let nm = self.base.nodeManager();
        // simplify the lemma based on the term database sygus utility
        let mut query = self.d_tds.rewriteNode(query);
        // eagerly unfold applications of evaluation function
        if !query.isConst() {
            // if non-constant, we may need to add recursive function
            // definitions
            let feval = self.d_tds.getFunDefEvaluator();
            let hasDefs = !feval.getDefinitions().is_empty();
            if hasDefs {
                // Get the relevant definitions based on the symbols in the
                // query. Notice in some cases, this may have the effect of
                // making the subcall involve no recursive function
                // definitions at all, in which case the subcall to
                // verification may be decidable, in which case the call
                // below is guaranteed to generate a new counterexample point.
                let mut syms: HashSet<Node> = HashSet::default();
                expr::getSymbols(&TNode::from(&query), &mut syms);
                let mut qconj: Vec<Node> = vec![query.clone()];
                for f in &syms {
                    // get the function definition
                    let q = feval.getDefinitionFor(f);
                    if !q.isNull() {
                        qconj.push(q);
                    }
                }
                query = nm.mkAnd(&qconj);
            }
        }
        query
    }
}
