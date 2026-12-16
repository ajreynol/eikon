//! Port of src/theory/quantifiers/candidate_rewrite_database.{h,cpp}.
//!
//! candidate_rewrite_database
//!
//! eikon: `CandidateRewriteDatabase` implements the trait `ExprMiner`, and
//! holds `ExprMiner_data` as its `base` (docs/porting.md, "Inheritance and
//! virtual methods"); its methods take `&self`, with its state in
//! `RefCell`s. The `Trace` statements are not ported.
//!
//! Simplified, as safe mode fixes the options, and for what nothing reaches:
//! - The constructor's `doCheck` is `--sygus-rr-synth-check` (expert and on)
//!   for the synthesis finder and true for the reconstruction of solutions,
//!   so it is always true: the argument and `d_doCheck` go, and with them the
//!   branch that, without a check, only refuses pairs of constants.
//! - Its `rewAccel` is false for both callers (`--sygus-rr-synth-accel` is
//!   read by nothing), so the argument, `d_rewAccel` and the symmetry
//!   breaking lemmas that it enables go.
//! - Its `rec` is `--sygus-rr-synth-rec` (expert and off) for the synthesis
//!   finder and false for the reconstruction of solutions, so the argument,
//!   `d_rec` and the recursive addition of subterms go.
//! - `initializeSygus`, `enableExtendedRewriter` and `wasVerified` are
//!   called by nothing (cvc5-changes.md, "Code that nothing reaches"), so
//!   `d_using_sygus` and `d_useExtRewriter` are always false, and the
//!   members that only they read or set go: `d_tds`, `d_candidate` and
//!   `d_verified`. The terms are their own builtin analogs, and are
//!   rewritten with the rewriter.

use std::cell::RefCell;
use std::rc::Rc;

use crate::Assert;
use crate::base::pointer::Pointer;
use crate::expr::kind::Kind;
use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::options::options::Options;
use crate::smt::env::Env;
use crate::smt::set_defaults::SetDefaults;
use crate::smt::solver_engine::SolverEngine;
use crate::theory::quantifiers::candidate_rewrite_filter::CandidateRewriteFilter;
use crate::theory::quantifiers::expr_miner::{ExprMiner, ExprMiner_data, ExprMiner_initialize};
use crate::theory::quantifiers::sygus_sampler::SygusSampler;
use crate::theory::smt_engine_subsolver::SubsolverSetupInfo;
use crate::util::hash::HashMap;
use crate::util::result::Status;

/// CandidateRewriteDatabase
///
/// This maintains the necessary data structures for generating a database
/// of candidate rewrite rules (see Noetzli et al "Syntax-Guided Rewrite Rule
/// Enumeration for SMT Solvers" SAT 2019). The primary responsibilities
/// of this class are to perform the "equivalence checking" and "congruence
/// and matching filtering" in Figure 1. The equivalence checking is done
/// through a combination of the sygus sampler object owned by this class
/// and the calls made to copies of the SolverEngine in ::addTerm. The
/// rewrite rule filtering (based on congruence, matching, variable ordering)
/// is also managed by the sygus sampler object.
pub struct CandidateRewriteDatabase {
    base: ExprMiner_data,
    /// if true, we filter pairs of terms to check equivalence
    d_filterPairs: bool,
    /// candidate rewrite filter
    d_crewrite_filter: CandidateRewriteFilter,
    /// the cache for results of addTerm
    d_add_term_cache: RefCell<HashMap<Node, Node>>,
    /// The options for subsolver calls
    d_subOptions: Options,
}

impl CandidateRewriteDatabase {
    /// Constructor
    /// @param env Reference to the environment
    /// @param filterPairs Whether to filter rewrite pairs using filtering
    /// techniques from the SAT 2019 paper above.
    pub fn new(env: &Rc<Env>, filterPairs: Option<bool>) -> Self {
        let filterPairs = filterPairs.unwrap_or(true);
        let base = ExprMiner_data::new(env);
        // determine the options to use for the verification subsolvers we
        // spawn we start with the provided options
        let mut d_subOptions = Options::default();
        d_subOptions.copyValues(&base.base.options().borrow());
        // disable checking
        SetDefaults::disableChecking(&mut d_subOptions);
        Self {
            base,
            d_filterPairs: filterPairs,
            d_crewrite_filter: CandidateRewriteFilter::new(env),
            d_add_term_cache: RefCell::new(HashMap::default()),
            d_subOptions,
        }
    }

    /// add term
    ///
    /// Notifies this class that the solution sol was enumerated. This may
    /// cause a candidate-rewrite to be printed on the output stream out.
    ///
    /// @param sol The term to add to this class.
    /// @param rewrites The set of rewrite rules discovered on this call.
    /// @return A previous term eq_sol added to this class, such that sol is
    /// equivalent to eq_sol based on the criteria used by this class. We
    /// return only terms that are verified to be equivalent to sol.
    pub fn addOrGetTerm(&self, sol: &Node, rewrites: &mut Vec<Node>) -> Node {
        // have we added this term before?
        if let Some(itac) = self.d_add_term_cache.borrow().get(sol) {
            return itac.clone();
        }

        let d_sampler = self
            .base
            .d_sampler
            .borrow()
            .as_ref()
            .expect("set by initialize")
            .get();
        // register the term
        let mut eq_sol = d_sampler.registerTerm(sol, None);
        // eq_sol is a candidate solution that is equivalent to sol
        if eq_sol != *sol {
            // cvc5 sets is_unique_term to true before registering the term,
            // a value that nothing reads
            let mut is_unique_term = false;
            // should we filter the pair?
            if !self.d_filterPairs || !self.d_crewrite_filter.filterPair(sol, &eq_sol) {
                // get the actual term
                let solb = sol.clone();
                // get the rewritten form
                let solbr = self.base.base.rewrite(&solb);
                let eq_solr = self.base.base.rewrite(&eq_sol);
                let mut verified = false;
                // verify it if applicable
                let crr = solbr.eqNode(&eq_solr).negate();

                // Notice we don't set produce-models. rrChecker takes the same
                // options as the SolverEngine we belong to, where we ensure
                // that produce-models is set.
                let ssi =
                    SubsolverSetupInfo::new_env_opts(&self.base.base.env(), &self.d_subOptions);
                let mut rrChecker: Option<Rc<SolverEngine>> = None;
                self.initializeChecker(&mut rrChecker, &crr, &ssi);
                let rrChecker = rrChecker.expect("made by initializeChecker");
                let r = rrChecker.checkSat();
                if r.getStatus() == Status::SAT {
                    is_unique_term = true;
                    let mut vars: Vec<Node> = Vec::new();
                    d_sampler.getVariables(&mut vars);
                    let mut pt: Vec<Node> = Vec::new();
                    for v in &vars {
                        let mut val = Node::null();
                        let mut refv = v.clone();
                        // if a bound variable, map to the skolem we introduce
                        // before looking up the model value
                        if v.getKind() == Kind::BOUND_VARIABLE {
                            let itf = self.base.d_fv_to_skolem.borrow().get(v).cloned();
                            match itf {
                                None => {
                                    // not in conjecture, can use arbitrary
                                    // value
                                    val = NodeManager::mkGroundTerm(&v.getType(None));
                                }
                                Some(sk) => {
                                    // get the model value of its skolem
                                    refv = sk;
                                }
                            }
                        }
                        if val.isNull() {
                            Assert!(!refv.isNull() && refv.getKind() != Kind::BOUND_VARIABLE);
                            val = rrChecker.getValue(&refv, None);
                        }
                        pt.push(val);
                    }
                    d_sampler.addSamplePoint(&pt);
                    // add the solution again
                    // by construction of the above point, we should be unique
                    // now
                    eq_sol = d_sampler.registerTerm(sol, None);
                    Assert!(
                        eq_sol == *sol,
                        "Model failed to distinguish terms {} and {}",
                        eq_sol.toString(),
                        sol.toString()
                    );
                } else {
                    verified = !r.isUnknown();
                }
                if !is_unique_term {
                    // register this as a relevant pair (helps filtering)
                    if self.d_filterPairs {
                        self.d_crewrite_filter.registerRelevantPair(sol, &eq_sol);
                    }
                    // The analog of terms sol and eq_sol are equivalent under
                    // sample points but do not rewrite to the same term.
                    // Hence, this indicates a candidate rewrite.
                    let eq = solb.eqNode(&eq_sol);
                    rewrites.push(eq);
                }
                // If we failed to verify, then we return the original term.
                // This is done so that the user of this method is not told of
                // a rewrite rule that may not hold. Furthermore, note that the
                // term is not added to the lazy trie in the sygus sampler.
                // This means that the set of rewrites is not complete, as we
                // are discarding the current solution. Ideally, we would store
                // a list of terms (that are pairwise unknown to be equal) at
                // each leaf of the lazy trie.
                if !verified {
                    eq_sol = sol.clone();
                }
            }
            // We count this as a rewrite if we did not explicitly rule it
            // out. The value of is_unique_term is false iff this call
            // resulted in a rewrite. Notice that when --sygus-rr-synth-check
            // is enabled, statistics on number of candidate rewrite rules is
            // an accurate count of (#enumerated_terms-#unique_terms) only if
            // the option sygus-rr-synth-filter-order is disabled. The reason
            // is that the sygus sampler may reason that a candidate rewrite
            // rule is not useful since its variables are unordered, whereby
            // it discards it as a redundant candidate rewrite rule before
            // checking its correctness.
        }
        self.d_add_term_cache
            .borrow_mut()
            .insert(sol.clone(), eq_sol.clone());
        eq_sol
    }
}

impl ExprMiner for CandidateRewriteDatabase {
    fn ExprMiner_data(&self) -> &ExprMiner_data {
        &self.base
    }

    /// Initialize this class
    fn initialize(&self, vars: &[Node], ss: Option<&Rc<SygusSampler>>) {
        Assert!(ss.is_some());
        if self.d_filterPairs {
            self.d_crewrite_filter
                .initialize(ss.expect("given by the caller"));
        }
        ExprMiner_initialize(self, vars, ss);
    }

    /// Same as above, returns true if the return value of addTerm was equal
    /// to sol, in other words, sol was a new unique term. This assumes false
    /// for the argument rec.
    fn addTerm(&self, sol: &Node, rewrites: &mut Vec<Node>) -> bool {
        let rsol = self.addOrGetTerm(sol, rewrites);
        *sol == rsol
    }
}
