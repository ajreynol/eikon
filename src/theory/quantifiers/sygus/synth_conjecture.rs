//! Port of src/theory/quantifiers/sygus/synth_conjecture.{h,cpp}.
//!
//! Class that encapsulates techniques for a single (SyGuS) synthesis
//! conjecture.
//!
//! eikon: the conjecture owns its sygus modules, which point back to it, so
//! it is made by `Rc::new_cyclic` and the modules hold a `Weak` to it
//! (docs/porting.md, "Mutual references"); a module that cvc5 holds by a
//! `unique_ptr` and also lists in `d_modules`, or makes its master, is an
//! `Rc`. The state, the inference manager and the registries, which the
//! quantifiers theory owns, are `Weak`s, as in `QuantifiersModule_data`; the
//! statistics, which the synthesis engine owns, are an `Rc`. What its methods
//! change is in `Cell`s and `RefCell`s, so that they take `&self`.
//! `d_exampleInfer`, which cvc5 makes in the constructor and then tests for
//! null, is never null. The `Trace` statements, and the code under
//! `TraceIsOn`, are not ported.
//!
//! Left out, for options that safe mode refuses and cvc5 never sets:
//! - `--sygus-crepair-abort` is expert, so `assign` never aborts when no
//!   constant can be repaired;
//! - `--full-sygus-verify` is expert and off, so the warning of `doCheck`
//!   after a failed verification would always suggest it; eikon omits the
//!   suggestion (cvc5-changes.md, "Safe-mode errors suggest options that safe
//!   mode refuses").
//!
//! Also left out: `d_feasible_strategy` and `getPbe`, which nothing uses (cvc5-changes.md,
//! "Code that nothing reaches"), and `debugPrint`, which only traces.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::ostream::{endl, stringstream};
use crate::base::pointer::Pointer;
use crate::expr::internal_skolem_id::InternalSkolemId;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm as expr;
use crate::expr::node_manager::NodeManager;
use crate::expr::subs::Subs;
use crate::expr::type_node::TypeNode;
use crate::options::base_options::OutputTag;
use crate::options::{CegisSampleMode, SygusFilterSolMode, SygusUnifPiMode};
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::datatypes::sygus_datatype_utils as datatypes_utils;
use crate::theory::incomplete_id::IncompleteId;
use crate::theory::inference_id::InferenceId;
use crate::theory::inference_manager_buffered::InferenceManagerBuffered;
use crate::theory::quantifiers::expr_miner_manager::ExpressionMinerManager;
use crate::theory::quantifiers::quantifiers_attributes::{
    QAttributes, QuantAttributes, SygusVarToTermAttribute,
};
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_registry::QuantifiersRegistry;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::sygus::ce_guided_single_inv::CegSingleInv;
use crate::theory::quantifiers::sygus::cegis::Cegis_data;
use crate::theory::quantifiers::sygus::cegis_core_connective::CegisCoreConnective;
use crate::theory::quantifiers::sygus::cegis_unif::CegisUnif;
use crate::theory::quantifiers::sygus::embedding_converter::EmbeddingConverter;
use crate::theory::quantifiers::sygus::enum_value_manager::EnumValueManager;
use crate::theory::quantifiers::sygus::example_eval_cache::ExampleEvalCache;
use crate::theory::quantifiers::sygus::example_infer::ExampleInfer;
use crate::theory::quantifiers::sygus::print_sygus_to_builtin::getPrintableSygusToBuiltin;
use crate::theory::quantifiers::sygus::sygus_module::SygusModule;
use crate::theory::quantifiers::sygus::sygus_pbe::SygusPbe;
use crate::theory::quantifiers::sygus::sygus_process_conj::SynthConjectureProcess;
use crate::theory::quantifiers::sygus::sygus_repair_const::SygusRepairConst;
use crate::theory::quantifiers::sygus::sygus_stats::SygusStatistics;
use crate::theory::quantifiers::sygus::synth_verify::SynthVerify;
use crate::theory::quantifiers::sygus::template_infer::SygusTemplateInfer;
use crate::theory::quantifiers::sygus::term_database_sygus::TermDbSygus;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::theory::theory_state::TheoryState;
use crate::util::result::Status;
use crate::{Assert, AssertEqual, Kind, Warning, stream};

/// A synthesis conjecture. This class implements approaches for a (single)
/// synthesis conjecture.
pub struct SynthConjecture {
    base: EnvObj,
    /// Reference to the quantifiers state
    d_qstate: Weak<QuantifiersState>,
    /// Reference to the quantifiers inference manager
    d_qim: Weak<QuantifiersInferenceManager>,
    /// The quantifiers registry
    d_qreg: Weak<QuantifiersRegistry>,
    /// Reference to the term registry
    d_treg: Weak<TermRegistry>,
    /// reference to the statistics of parent
    d_stats: Rc<SygusStatistics>,
    /// term database sygus of d_qe
    d_tds: Rc<TermDbSygus>,
    /// The synthesis verify utility
    d_verify: SynthVerify,
    /// The feasible guard.
    d_hasSolution: Cell<bool>,
    /// Whether we have computed a solution
    d_computedSolution: Cell<bool>,
    /// whether we are running expression mining
    d_runExprMiner: bool,
    /// The solutions, if d_computedSolution is true
    d_sol: RefCell<Vec<Node>>,
    /// The solution status, if d_computedSolution is true
    d_solStatus: RefCell<Vec<i8>>,
    /// the candidate values of a solution, recorded by recordSolution
    d_solutionValues: RefCell<Vec<Vec<Node>>>,
    /// single invocation utility
    d_ceg_si: CegSingleInv,
    /// template inference utility
    d_templInfer: SygusTemplateInfer,
    /// utility for static preprocessing and analysis of conjectures
    d_ceg_proc: SynthConjectureProcess,
    /// utility for converting to deep embedding
    d_embConv: EmbeddingConverter,
    /// The repair constant utility
    d_sygus_rconst: SygusRepairConst,
    /// Example inference utility
    d_exampleInfer: ExampleInfer,
    /// map from enumerators to their enumerator manager
    d_enumManager: RefCell<BTreeMap<Node, Rc<EnumValueManager>>>,

    //------------------------modules
    // eikon: the modules are owned here, as in cvc5, and shared with
    // d_modules and d_master; nothing else reads these fields.
    /// program by examples module
    #[allow(dead_code)]
    d_ceg_pbe: Rc<SygusPbe>,
    /// CEGIS module
    #[allow(dead_code)]
    d_ceg_cegis: Rc<Cegis_data>,
    /// CEGIS UNIF module
    #[allow(dead_code)]
    d_ceg_cegisUnif: Rc<CegisUnif>,
    /// connective core utility
    #[allow(dead_code)]
    d_sygus_ccore: Rc<CegisCoreConnective>,
    /// the set of active modules (subset of the above list)
    d_modules: Vec<Rc<dyn SygusModule>>,
    /// master module
    ///
    /// This is the module (one of those above) that takes sole responsibility
    /// for this conjecture, determined during assign(...).
    d_master: RefCell<Option<Rc<dyn SygusModule>>>,
    //------------------------end modules

    //------------------------enumerators
    /// list of candidates
    d_candidates: RefCell<Vec<Node>>,
    /// base instantiation
    /// If d_embed_quant is forall d. exists y. P( d, y ), then
    /// this is the formula  exists y. P( d_candidates, y ). Notice that
    /// (exists y. F) is shorthand above for ~( forall y. ~F ).
    d_base_inst: RefCell<Node>,
    /// The skolemized form of the body of the base instantiation
    d_checkBody: RefCell<Node>,
    /// list of variables on inner quantification
    d_innerVars: RefCell<Vec<Node>>,
    /// list of skolems on inner quantification
    d_innerSks: RefCell<Vec<Node>>,
    /// the asserted (negated) conjecture
    d_quant: RefCell<Node>,
    /// The side condition for solving the conjecture, after conversion to
    /// deep embedding.
    d_embedSideCondition: RefCell<Node>,
    /// (negated) conjecture after simplification
    d_simp_quant: RefCell<Node>,
    /// (negated) conjecture after simplification, conversion to deep
    /// embedding
    d_embed_quant: RefCell<Node>,
    /// The repair index, which is the index of the solution (in
    /// d_solutionValues) we will try to repair next.
    d_repair_index: Cell<usize>,
    /// expression miner managers for each function-to-synthesize
    ///
    /// Notice that for each function-to-synthesize, we enumerate a stream of
    /// candidate solutions, where each of these streams is independent. Thus,
    /// we maintain separate expression miner managers for each of them.
    d_exprm: RefCell<BTreeMap<Node, Rc<ExpressionMinerManager>>>,
    /// Whether we have issued a warning that verification failed
    d_verifyWarned: Cell<bool>,
}

impl SynthConjecture {
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        qim: &Weak<QuantifiersInferenceManager>,
        qr: &Weak<QuantifiersRegistry>,
        tr: &Weak<TermRegistry>,
        s: &Rc<SygusStatistics>,
    ) -> Rc<SynthConjecture> {
        Rc::new_cyclic(|this| {
            let base = EnvObj::new(env);
            let d_tds = tr
                .get()
                .getTermDatabaseSygus()
                .expect("the sygus term database");
            let d_ceg_pbe = Rc::new(SygusPbe::new(env, qs, qim, &d_tds, this));
            let d_ceg_cegis = Rc::new(Cegis_data::new(env, qs, qim, &d_tds, this));
            let d_ceg_cegisUnif = Rc::new(CegisUnif::new(env, qs, qim, &d_tds, this));
            let d_sygus_ccore = Rc::new(CegisCoreConnective::new(env, qs, qim, &d_tds, this));
            let (symBreakPbe, unifPbe, unifPi, coreConnective) = {
                let opts = base.options();
                let opts = opts.borrow();
                (
                    opts.datatypes().sygusSymBreakPbe,
                    opts.quantifiers().sygusUnifPbe,
                    opts.quantifiers().sygusUnifPi,
                    opts.quantifiers().sygusCoreConnective,
                )
            };
            let mut d_modules: Vec<Rc<dyn SygusModule>> = Vec::new();
            if symBreakPbe || unifPbe {
                d_modules.push(d_ceg_pbe.clone());
            }
            if unifPi != SygusUnifPiMode::NONE {
                d_modules.push(d_ceg_cegisUnif.clone());
            }
            if coreConnective {
                d_modules.push(d_sygus_ccore.clone());
            }
            d_modules.push(d_ceg_cegis.clone());
            SynthConjecture {
                d_qstate: qs.clone(),
                d_qim: qim.clone(),
                d_qreg: qr.clone(),
                d_treg: tr.clone(),
                d_stats: Rc::clone(s),
                d_verify: SynthVerify::new(env, &d_tds),
                d_hasSolution: Cell::new(false),
                d_computedSolution: Cell::new(false),
                d_runExprMiner: base.options().borrow().quantifiers().sygusFilterSolMode
                    != SygusFilterSolMode::NONE,
                d_sol: RefCell::new(Vec::new()),
                d_solStatus: RefCell::new(Vec::new()),
                d_solutionValues: RefCell::new(Vec::new()),
                d_ceg_si: CegSingleInv::new(env, tr, s),
                d_templInfer: SygusTemplateInfer::new(env),
                d_ceg_proc: SynthConjectureProcess::new(env),
                d_embConv: EmbeddingConverter::new(env, &d_tds, this),
                d_sygus_rconst: SygusRepairConst::new(env, &d_tds),
                d_exampleInfer: ExampleInfer::new(&base.nodeManager()),
                d_enumManager: RefCell::new(BTreeMap::new()),
                d_ceg_pbe,
                d_ceg_cegis,
                d_ceg_cegisUnif,
                d_sygus_ccore,
                d_modules,
                d_master: RefCell::new(None),
                d_candidates: RefCell::new(Vec::new()),
                d_base_inst: RefCell::new(Node::null()),
                d_checkBody: RefCell::new(Node::null()),
                d_innerVars: RefCell::new(Vec::new()),
                d_innerSks: RefCell::new(Vec::new()),
                d_quant: RefCell::new(Node::null()),
                d_embedSideCondition: RefCell::new(Node::null()),
                d_simp_quant: RefCell::new(Node::null()),
                d_embed_quant: RefCell::new(Node::null()),
                d_repair_index: Cell::new(0),
                d_exprm: RefCell::new(BTreeMap::new()),
                d_verifyWarned: Cell::new(false),
                d_tds,
                base,
            }
        })
    }

    fn qim(&self) -> Rc<QuantifiersInferenceManager> {
        self.d_qim.get()
    }

    /// presolve
    pub fn presolve(&self) {
        // If we previously had a solution, block it. Notice that
        // excludeCurrentSolution in the block below ensures we implement a
        // policy where a *new* solution is generated for check-synth if the
        // set of SyGuS constraints has not changed. This call will block
        // solutions for *smart* enumerators only. This behavior makes smart
        // enumeration have a consistent policy with *fast* enumerators, which
        // will generate a new, next solution in their enumeration.
        if self.d_hasSolution.get() {
            let last = self
                .d_solutionValues
                .borrow()
                .last()
                .cloned()
                .unwrap_or_default();
            self.excludeCurrentSolution(&last, InferenceId::QUANTIFIERS_SYGUS_INC_EXCLUDE_CURRENT);
            // we don't have a solution yet
            self.d_hasSolution.set(false);
            self.d_computedSolution.set(false);
            self.d_sol.borrow_mut().clear();
            self.d_solStatus.borrow_mut().clear();
        }
    }

    /// get original version of conjecture
    pub fn getConjecture(&self) -> Node {
        self.d_quant.borrow().clone()
    }

    /// get deep embedding version of conjecture
    pub fn getEmbeddedConjecture(&self) -> Node {
        self.d_embed_quant.borrow().clone()
    }

    //-------------------------------for counterexample-guided check/refine
    /// whether the conjecture is waiting for a call to doCheck below
    pub fn needsCheck(&self) -> bool {
        true
    }

    /// do single invocation check
    /// This updates Gamma for an iteration of step 2 of Figure 1 of Reynolds
    /// et al CAV 2015.
    ///
    /// Returns true if the conjecture is finished, either with a solution, or
    /// determined to be infeasible.
    pub fn doCheck(&self) -> bool {
        if self.d_hasSolution.get() {
            return true;
        }
        if self.isSingleInvocation() {
            // We now try to solve with the single invocation solver, which may
            // or may not succeed in solving the conjecture. In either case,
            // we are done and return true.
            let res = self.d_ceg_si.solve();
            if res.getStatus() == Status::UNSAT {
                self.d_hasSolution.set(true);
                // the conjecture has a solution, we set incomplete
                self.qim()
                    .setModelUnsound(IncompleteId::QUANTIFIERS_SYGUS_SOLVED);
            } else if res.getStatus() == Status::SAT {
                // the conjecture is definitely infeasible
                self.qim().lemma(
                    &self.getConjecture().negate(),
                    InferenceId::QUANTIFIERS_SYGUS_SI_INFEASIBLE,
                    None,
                );
            }
            return true;
        }
        let master = self.d_master.borrow().clone();
        Assert!(master.is_some());
        let master = master.expect("a master module");

        let candidates = self.d_candidates.borrow().clone();
        // get the list of terms that the master strategy is interested in
        let mut terms: Vec<Node> = Vec::new();
        master.getTermList(&candidates, &mut terms);

        Assert!(!candidates.is_empty());

        let mut candidate_values: Vec<Node> = Vec::new();
        let mut constructed_cand = false;

        let (sygusRepairConst, cegisSample) = {
            let opts = self.base.options();
            let opts = opts.borrow();
            (
                opts.quantifiers().sygusRepairConst,
                opts.quantifiers().cegisSample,
            )
        };
        // If a module is not trying to repair constants in solutions and the
        // option sygusRepairConst  is true, we use a default scheme for
        // trying to repair constants here.
        let doRepairConst = sygusRepairConst && !master.usingRepairConst();
        if doRepairConst {
            // have we tried to repair the previous solution?
            // if not, call the repair constant utility
            let ninst = self.d_solutionValues.borrow().len();
            if self.d_repair_index.get() < ninst {
                let fail_cvs = self.d_solutionValues.borrow()[self.d_repair_index.get()].clone();
                self.d_repair_index.set(self.d_repair_index.get() + 1);
                if self
                    .d_sygus_rconst
                    .repairSolution(&candidates, &fail_cvs, &mut candidate_values)
                {
                    constructed_cand = true;
                }
            }
        }

        let printDebug = self.base.isOutputOn(OutputTag::SYGUS);
        if !constructed_cand {
            // get the model value of the relevant terms from the master module
            let mut enum_values: Vec<Node> = Vec::new();
            let mut activeIncomplete = false;
            let fullModel =
                self.getEnumeratedValues(&mut terms, &mut enum_values, &mut activeIncomplete);

            // if the master requires a full model and the model is partial,
            // we fail
            if !master.allowPartialModel() && !fullModel {
                // we retain the values in d_ev_active_gen_waiting
                // if we are partial due to an active enumerator, we may still
                // succeed on the next call
                return !activeIncomplete;
            }
            // determine if we had at least one value for an enumerator
            Assert!(terms.len() == enum_values.len());
            let modelSuccess = enum_values.iter().any(|v| !v.isNull());
            if modelSuccess {
                if printDebug {
                    let mut sygusEnumOut = stringstream::new();
                    let m = self.d_treg.get().getModel();
                    for (t, nv) in terms.iter().zip(enum_values.iter()) {
                        let onv = if nv.isNull() {
                            m.getValue(&TNode::from(t))
                        } else {
                            nv.clone()
                        };
                        let mut ss = stringstream::new();
                        TermDbSygus::toStreamSygus(&mut ss, &onv);
                        stream!(&mut sygusEnumOut, " ", ss.str());
                    }
                    let out = self.base.output(OutputTag::SYGUS);
                    stream!(
                        &mut *out.borrow_mut(),
                        "(sygus-enum",
                        sygusEnumOut.str(),
                        ")",
                        endl
                    );
                }
                Assert!(candidate_values.is_empty());
                constructed_cand = master.constructCandidates(
                    &terms,
                    &enum_values,
                    &candidates,
                    &mut candidate_values,
                );
            }
            // notify the enumerator managers of the status of the candidate
            let managers: Vec<Rc<EnumValueManager>> =
                self.d_enumManager.borrow().values().cloned().collect();
            for ecp in &managers {
                ecp.notifyCandidate(modelSuccess);
            }
            // if we did not generate a candidate, return now
            if !modelSuccess {
                return !activeIncomplete;
            }
        }

        if constructed_cand {
            // check the side condition if we constructed a candidate
            if !self.checkSideCondition(&candidate_values) {
                self.excludeCurrentSolution(
                    &candidate_values,
                    InferenceId::QUANTIFIERS_SYGUS_SC_EXCLUDE_CURRENT,
                );
                return false;
            }
        } else {
            return false;
        }

        // must get a counterexample to the value of the current candidate
        Assert!(candidate_values.len() == candidates.len());
        let mut query =
            self.d_checkBody
                .borrow()
                .substitute_iter(&candidates, &candidate_values, None);
        query = self.base.rewrite(&query);
        if expr::hasFreeVar(&TNode::from(&query)) {
            let nm = self.base.nodeManager();
            let mut qconj: Vec<Node> = vec![query.clone()];
            let psubs = Subs::default();
            let dq = self.getConjecture();
            for i in 0..candidates.len() {
                let mut bsol = datatypes_utils::sygusToBuiltin(&candidate_values[i], Some(false));
                // convert to lambda
                let tn = candidates[i].getType(None);
                let dt = tn.getDType();
                let fvar = Node::from(&dq[0][i]);
                let bvl = dt.getSygusVarList();
                if !bvl.isNull() {
                    // since we don't have function subtyping, this assertion
                    // should only check the return type
                    Assert!(fvar.getType(None).isFunction());
                    AssertEqual!(fvar.getType(None).getRangeType(), bsol.getType(None));
                    bsol = nm.mkNode(Kind::LAMBDA, vec![bvl, bsol]);
                }
                // add purifying substitution, in case the dependencies are
                // recusive
                psubs.add(&fvar, None);
                // conjoin higher-order equality
                qconj.push(fvar.eqNode(&bsol));
            }
            query = nm.mkAnd(&qconj);
            query = self.base.rewrite(&psubs.apply(&query));
        }

        // if we trust the sampling we ran, we terminate now
        if cegisSample == CegisSampleMode::TRUST {
            // we have that the current candidate passed a sample test
            // since we trust sampling in this mode, we assume there is a
            // solution here and set incomplete.
            self.d_hasSolution.set(true);
            self.qim()
                .setModelUnsound(IncompleteId::QUANTIFIERS_SYGUS_SOLVED);
            self.recordSolution(&candidate_values);
            return true;
        }

        // print the candidate solution for debugging
        if constructed_cand && printDebug {
            let out = self.base.output(OutputTag::SYGUS);
            let mut out = out.borrow_mut();
            stream!(&mut *out, "(sygus-candidate ");
            let dq = self.getConjecture();
            Assert!(dq[0].getNumChildren() == candidate_values.len());
            for (i, v) in candidate_values.iter().enumerate() {
                stream!(&mut *out, "(", &dq[0][i], " ");
                TermDbSygus::toStreamSygus(&mut *out, v);
                stream!(&mut *out, ")");
            }
            stream!(&mut *out, ")", endl);
        }

        // Record the solution, which may be falsified below. We require
        // recording here since the result of the satisfiability test may be
        // unknown.
        self.recordSolution(&candidate_values);

        let mut skModel: Vec<Node> = Vec::new();
        let r = self
            .d_verify
            .verify(&query, &self.d_innerSks.borrow(), &mut skModel);

        if r.getStatus() == Status::SAT {
            // we have a counterexample
            return self.processCounterexample(&skModel);
        } else if r.getStatus() != Status::UNSAT {
            if !self.d_verifyWarned.get() {
                self.d_verifyWarned.set(true);
                // eikon: without the suggestion of --full-sygus-verify (see
                // the header).
                Warning!(
                    "Warning: The SyGuS solver failed to verify a candidate solution, \
                     likely due to the base logic being undecidable. Use -q to \
                     silence this warning.",
                    endl
                );
            }
            // In the rare case that the subcall is unknown, we simply exclude
            // the solution, without adding a counterexample point. This should
            // only happen if the quantifier free logic is undecidable.
            self.excludeCurrentSolution(
                &candidate_values,
                InferenceId::QUANTIFIERS_SYGUS_NO_VERIFY_EXCLUDE_CURRENT,
            );
            // We should set refutation unsound, since an "unsat" answer should
            // not be interpreted as "infeasible", which would make a
            // difference in the rare case where e.g. we had a finite grammar
            // and exhausted the grammar. In other words, we are unsound by
            // excluding the current candidate which we could not verify
            // whether or not it was a solution.
            self.qim()
                .setRefutationUnsound(IncompleteId::QUANTIFIERS_SYGUS_NO_VERIFY);
            return false;
        }
        // otherwise we are unsat, and we will process the solution below

        // now mark that we have a solution
        self.d_hasSolution.set(true);
        self.d_stats.d_solutions.add(1);
        // determine if we should filter this solution, e.g. based on
        // expression mining or sygus stream
        if self.runExprMiner() {
            // excluded due to expression mining
            self.excludeCurrentSolution(
                &candidate_values,
                InferenceId::QUANTIFIERS_SYGUS_STREAM_EXCLUDE_CURRENT,
            );
            // streaming means now we immediately are looking for a new solution
            self.d_hasSolution.set(false);
            self.d_computedSolution.set(false);
            self.d_sol.borrow_mut().clear();
            self.d_solStatus.borrow_mut().clear();
            return false;
        }
        // We set incomplete and terminate with unknown.
        self.qim()
            .setModelUnsound(IncompleteId::QUANTIFIERS_SYGUS_SOLVED);
        true
    }
    //-------------------------------end for counterexample-guided check/refine

    /// Get the synthesis solutions. This method returns true if this class
    /// has a solution.
    ///
    /// @param solMap A map from the synthesis conjectures to their solutions,
    /// as a map from functions-to-synthesize to their solutions.
    pub fn getSynthSolutions(&self, sol_map: &mut BTreeMap<Node, BTreeMap<Node, Node>>) -> bool {
        let nm = self.base.nodeManager();
        let mut sols: Vec<Node> = Vec::new();
        let mut statuses: Vec<i8> = Vec::new();
        if !self.getSynthSolutionsInternal(&mut sols, &mut statuses) {
            return false;
        }
        let dq = self.getConjecture();
        let deq = self.getEmbeddedConjecture();
        // we add it to the solution map, indexed by this conjecture
        let smc = sol_map.entry(dq.clone()).or_default();
        for i in 0..deq[0].getNumChildren() {
            let sol = &sols[i];
            let status = statuses[i];
            // get the builtin solution
            let mut bsol = sol.clone();
            if status != 0 {
                // Convert sygus to builtin here.
                // We must use the external representation to ensure bsol
                // matches the grammar.
                bsol = datatypes_utils::sygusToBuiltin(sol, Some(true));
            }
            // convert to lambda
            let tn = deq[0][i].getType(None);
            let dt = tn.getDType();
            let fvar = Node::from(&dq[0][i]);
            let bvl = dt.getSygusVarList();
            if !bvl.isNull() {
                // since we don't have function subtyping, this assertion
                // should only check the return type
                Assert!(fvar.getType(None).isFunction());
                AssertEqual!(fvar.getType(None).getRangeType(), bsol.getType(None));
                bsol = nm.mkNode(Kind::LAMBDA, vec![bvl, bsol]);
            } else {
                AssertEqual!(fvar.getType(None), bsol.getType(None));
            }
            // store in map
            smc.insert(fvar, bsol);
        }
        true
    }

    /// The feasible guard whose semantics are "this conjecture is feasiable".
    /// This is "G" in Figure 3 of Reynolds et al CAV 2015.
    ///
    /// eikon: is this conjecture ground, i.e. does it have no inner
    /// variables?
    pub fn isGround(&self) -> bool {
        self.d_innerVars.borrow().is_empty()
    }

    /// does this conjecture correspond to a single invocation?
    pub fn isSingleInvocation(&self) -> bool {
        self.d_ceg_si.isSingleInvocation()
    }

    /// preregister conjecture
    /// This is used as a heuristic for solution reconstruction, so that we
    /// remember expressions in the conjecture before preprocessing, since they
    /// may be helpful during solution reconstruction (Figure 5 of Reynolds et
    /// al CAV 2015)
    pub fn ppNotifyConjecture(&self, q: &Node) {
        self.d_ceg_si.ppNotifyConjecture(q);
    }

    /// assign conjecture q to this class
    pub fn assign(&self, q: &Node) {
        Assert!(self.d_embed_quant.borrow().isNull());
        Assert!(q.getKind() == Kind::FORALL);
        *self.d_quant.borrow_mut() = q.clone();
        let nm = self.base.nodeManager();
        let sm = nm.getSkolemManager();

        // pre-simplify the quantified formula based on the process utility
        *self.d_simp_quant.borrow_mut() = self.d_ceg_proc.preSimplify(q);

        // compute its attributes
        let mut qa = QAttributes::default();
        QuantAttributes::computeQuantAttributes(q, &mut qa);

        let sc = qa.d_sygusSideCondition.clone();
        // we check whether the conjecture is single invocation if we are
        // marked with the sygus attribute and don't have a side condition
        let checkSingleInvocation = qa.d_sygus && sc.isNull();

        let mut templates: BTreeMap<Node, Node> = BTreeMap::new();
        let mut templates_arg: BTreeMap<Node, Node> = BTreeMap::new();
        // register with single invocation if applicable
        if checkSingleInvocation {
            let simp = self.d_simp_quant.borrow().clone();
            self.d_ceg_si.initialize(&simp);
            *self.d_simp_quant.borrow_mut() = self.d_ceg_si.getSimplifiedConjecture();
            if !self.d_ceg_si.isSingleInvocation() {
                let simp = self.d_simp_quant.borrow().clone();
                self.d_templInfer.initialize(&simp);
            }
            // carry the templates
            for v in q[0].begin() {
                let v = Node::from(v);
                let templ = self.d_templInfer.getTemplate(&v);
                if !templ.isNull() {
                    templates.insert(v.clone(), templ);
                    templates_arg.insert(v.clone(), self.d_templInfer.getTemplateArg(&v));
                }
            }
        }

        // post-simplify the quantified formula based on the process utility
        let simp = self.d_simp_quant.borrow().clone();
        *self.d_simp_quant.borrow_mut() = self.d_ceg_proc.postSimplify(&simp);

        // finished simplifying the quantified formula at this point

        // convert to deep embedding and finalize single invocation here
        let simp = self.d_simp_quant.borrow().clone();
        let embed = self.d_embConv.process(&simp, &templates, &templates_arg);
        *self.d_embed_quant.borrow_mut() = embed.clone();
        // In very rare cases, the above call will return null if we construct
        // a well-founded grammar. In this case, we fail immediately with
        // "unknown".
        if embed.isNull() {
            self.qim().lemma(
                &q.negate(),
                InferenceId::QUANTIFIERS_SYGUS_NO_WF_GRAMMAR,
                None,
            );
            self.qim()
                .setRefutationUnsound(IncompleteId::QUANTIFIERS_SYGUS_NO_WF_GRAMMAR);
            return;
        }

        if !sc.isNull() {
            // Immediately check if unsat, use lambda returning true for
            // functions to synthesize.
            let mut vars: Vec<Node> = Vec::new();
            let mut subs: Vec<Node> = Vec::new();
            for v in q[0].begin() {
                let v = Node::from(v);
                let vtype = v.getType(None);
                Assert!(
                    vtype.isBoolean() || (vtype.isFunction() && vtype.getRangeType().isBoolean())
                );
                let mut s = nm.mkConst(&true);
                if vtype.isFunction() {
                    let atypes = vtype.getArgTypes();
                    let lvars: Vec<Node> =
                        atypes.iter().map(NodeManager::mkBoundVar_type).collect();
                    s = nm.mkNode(
                        Kind::LAMBDA,
                        vec![nm.mkNode(Kind::BOUND_VAR_LIST, &lvars), s],
                    );
                }
                vars.push(v);
                subs.push(s);
            }
            let ksc = sc.substitute_iter(&vars, &subs, None);
            let r = self.d_verify.verify_query(&ksc);
            // if infeasible, we are done
            if r.getStatus() == Status::UNSAT {
                self.qim().lemma(
                    &q.negate(),
                    InferenceId::QUANTIFIERS_SYGUS_SC_INFEASIBLE,
                    None,
                );
                return;
            }
            // convert to deep embedding
            *self.d_embedSideCondition.borrow_mut() = self.d_embConv.convertToEmbedding(&sc);
        }

        // we now finalize the single invocation module, based on the syntax
        // restrictions
        if checkSingleInvocation {
            self.d_ceg_si
                .finishInit(self.d_embConv.isSyntaxRestricted());
        }

        Assert!(self.d_candidates.borrow().is_empty());
        let simp = self.d_simp_quant.borrow().clone();
        let mut vars: Vec<Node> = Vec::new();
        for i in 0..embed[0].getNumChildren() {
            let v = Node::from(&embed[0][i]);
            let e = sm.mkInternalSkolemFunction(
                InternalSkolemId::QUANTIFIERS_SYNTH_FUN_EMBED,
                &v.getType(None),
                Some(&[Node::from(&simp[0][i])]),
            );
            vars.push(v);
            self.d_candidates.borrow_mut().push(e);
        }
        let candidates = self.d_candidates.borrow().clone();
        // construct base instantiation
        let bsubs = Subs::default();
        bsubs.add_vectors(&vars, Some(&candidates));
        let base_inst = self.d_tds.rewriteNode(&bsubs.apply(&Node::from(&embed[1])));
        *self.d_base_inst.borrow_mut() = base_inst.clone();
        let mut checkBody = Node::from(&embed[1]);
        if checkBody.getKind() == Kind::NOT && checkBody[0].getKind() == Kind::FORALL {
            for v in checkBody[0][0].begin() {
                let v = Node::from(v);
                let sk = NodeManager::mkDummySkolem("rsk", &v.getType(None), None);
                bsubs.add(&v, Some(&sk));
                self.d_innerVars.borrow_mut().push(v);
                self.d_innerSks.borrow_mut().push(sk);
            }
            checkBody = checkBody[0][1].negate();
        }
        checkBody = bsubs.apply(&checkBody);
        checkBody = self.d_tds.rewriteNode(&checkBody);
        *self.d_checkBody.borrow_mut() = checkBody;
        if !self.d_embedSideCondition.borrow().isNull() && !vars.is_empty() {
            let esc = self
                .d_embedSideCondition
                .borrow()
                .substitute_iter(&vars, &candidates, None);
            *self.d_embedSideCondition.borrow_mut() = esc;
        }

        let (sygusRepairConst,) = {
            let opts = self.base.options();
            let opts = opts.borrow();
            (opts.quantifiers().sygusRepairConst,)
        };
        // initialize the sygus constant repair utility
        if sygusRepairConst {
            self.d_sygus_rconst
                .initialize(&base_inst.negate(), &candidates);
            // eikon: --sygus-crepair-abort is left out (see the header).
        }
        // initialize the example inference utility
        // Notice that we must also consider the side condition when inferring
        // whether the conjecture is PBE. This ensures we do not prune
        // solutions that may satisfy the side condition based on
        // equivalence-up-to-examples with solutions that do not.
        let mut conjForExamples = base_inst.clone();
        let esc = self.d_embedSideCondition.borrow().clone();
        if !esc.isNull() {
            conjForExamples = nm.mkNode(Kind::AND, vec![esc, base_inst.clone()]);
        }
        // eikon: d_exampleInfer is never null (see the header).
        if !self
            .d_exampleInfer
            .initialize(&conjForExamples, &candidates)
        {
            // there is a contradictory example pair, the conjecture is
            // infeasible.
            let infLem = q.negate();
            self.qim().lemma(
                &infLem,
                InferenceId::QUANTIFIERS_SYGUS_EXAMPLE_INFER_CONTRA,
                None,
            );
            // we don't need to continue initialization in this case
            return;
        }

        // register this term with sygus database and other utilities that
        // impact the enumerative sygus search
        if !self.isSingleInvocation() {
            self.d_ceg_proc.initialize(&base_inst, &candidates);
            for m in &self.d_modules {
                if m.initialize(&simp, &base_inst, &candidates) {
                    *self.d_master.borrow_mut() = Some(Rc::clone(m));
                    break;
                }
            }
            Assert!(self.d_master.borrow().is_some());
        }

        Assert!(self.d_qreg.get().getQuantAttributes().isSygus(q));
    }

    /// has a conjecture been assigned to this class
    pub fn isAssigned(&self) -> bool {
        !self.d_embed_quant.borrow().isNull()
    }

    /// get model value for term n
    pub fn getModelValue(&self, n: &Node) -> Node {
        self.d_treg.get().getModel().getValue(&TNode::from(n))
    }

    /// get utility for static preprocessing and analysis of conjectures
    pub fn getProcess(&self) -> &SynthConjectureProcess {
        &self.d_ceg_proc
    }

    /// get constant repair utility
    pub fn getRepairConst(&self) -> &SygusRepairConst {
        &self.d_sygus_rconst
    }

    /// get example inference utility
    pub fn getExampleInfer(&self) -> &ExampleInfer {
        &self.d_exampleInfer
    }

    /// get the example evaluation cache utility for enumerator e
    pub fn getExampleEvalCache(&self, e: &Node) -> Option<Rc<ExampleEvalCache>> {
        let eman = self.getEnumValueManagerFor(e);
        eman.getExampleEvalCache()
    }

    /// get the symmetry breaking predicate for type
    pub fn getSymmetryBreakingPredicate(
        &self,
        x: &Node,
        e: &Node,
        tn: &TypeNode,
        tindex: u32,
        depth: u32,
    ) -> Node {
        let mut sb_lemmas: Vec<Node> = Vec::new();

        // based on simple preprocessing
        let ppred = self
            .d_ceg_proc
            .getSymmetryBreakingPredicate(x, e, tn, tindex, depth);
        if !ppred.isNull() {
            sb_lemmas.push(ppred);
        }

        // other static conjecture-dependent symmetry breaking goes here

        if !sb_lemmas.is_empty() {
            if sb_lemmas.len() == 1 {
                sb_lemmas[0].clone()
            } else {
                self.base.nodeManager().mkNode(Kind::AND, &sb_lemmas)
            }
        } else {
            Node::null()
        }
    }

    /// Check side condition. Returns true if the side condition of the
    /// conjecture, under the substitution { d_candidates -> cvals } is
    /// satisfiable.
    pub fn checkSideCondition(&self, cvals: &[Node]) -> bool {
        let esc = self.d_embedSideCondition.borrow().clone();
        if esc.isNull() {
            return true;
        }
        let mut sc = esc;
        if !cvals.is_empty() {
            sc = sc.substitute_iter(&self.d_candidates.borrow()[..], cvals, None);
        }
        let r = self.d_verify.verify_query(&sc);
        r.getStatus() != Status::UNSAT
    }

    /// get a reference to the statistics of parent
    pub fn getSygusStatistics(&self) -> &SygusStatistics {
        &self.d_stats
    }

    /// Exclude the current solution { d_candidates -> values }. This method
    /// adds a lemma that ensures the current solution is excluded from the
    /// current set of solutions.
    pub fn excludeCurrentSolution(&self, values: &[Node], id: InferenceId) {
        let candidates = self.d_candidates.borrow().clone();
        Assert!(values.len() == candidates.len());
        // However, we need to exclude the current solution using an explicit
        // blocking clause, so that we proceed to the next solution. We do
        // this only for passively-generated enumerators
        // (TermDbSygus::isPassiveEnumerator).
        let mut exp: Vec<Node> = Vec::new();
        for (cprog, cval) in candidates.iter().zip(values) {
            Assert!(self.d_tds.isEnumerator(cprog));
            if !self.d_tds.isPassiveEnumerator(cprog) {
                // If any candidate is actively generated, then we should not
                // add the lemma below. We never mix fast and smart
                // enumerators.
                return;
            }
            // add to explanation of exclusion
            self.d_tds
                .getExplain()
                .getExplanationForEquality(cprog, cval, &mut exp, None);
        }
        if !exp.is_empty() {
            let mut exc_lem = if exp.len() == 1 {
                exp[0].clone()
            } else {
                self.base.nodeManager().mkNode(Kind::AND, &exp)
            };
            exc_lem = exc_lem.negate();
            self.qim().lemma(&exc_lem, id, None);
        }
    }

    /// Process the counterexample given by skModel. Returns true if a lemma
    /// was added.
    fn processCounterexample(&self, skModel: &[Node]) -> bool {
        let mut base_lem = self.d_checkBody.borrow().negate();

        let innerSks = self.d_innerSks.borrow().clone();
        Assert!(innerSks.len() == skModel.len());

        base_lem = base_lem.substitute_iter(&innerSks, skModel, None);
        base_lem = self.d_tds.rewriteNode(&base_lem);
        let qim = self.qim();
        let prevPending = qim.numPendingLemmas();
        let master = self.d_master.borrow().clone().expect("a master module");
        master.registerRefinementLemma(&innerSks, &base_lem);

        // check if we added a lemma
        let addedLemma = qim.numPendingLemmas() > prevPending;
        if !addedLemma {
            let cvals = self
                .d_solutionValues
                .borrow()
                .last()
                .cloned()
                .unwrap_or_default();
            // something went wrong, exclude the current candidate
            self.excludeCurrentSolution(
                &cvals,
                InferenceId::QUANTIFIERS_SYGUS_REPEAT_CEX_EXCLUDE_CURRENT,
            );
            // Note this happens when evaluation is incapable of disproving a
            // candidate for counterexample point c, but satisfiability
            // checking happened to find the the same point c is indeed a true
            // counterexample. It is sound to exclude the candidate in this
            // case.
        }
        addedLemma
    }

    /// get enumerated values
    ///
    /// This gets the values of the enumerators in n, and stores them in v.
    /// Returns true if all values are non-null. It sets activeIncomplete to
    /// true if there is an actively-generated enumerator whose current value
    /// is null but it has not finished generating values.
    fn getEnumeratedValues(
        &self,
        n: &mut Vec<Node>,
        v: &mut Vec<Node>,
        activeIncomplete: &mut bool,
    ) -> bool {
        let ncheck = std::mem::take(n);
        let mut ret = true;
        for e in &ncheck {
            // if it is not active, we return null
            let g = self.d_tds.getActiveGuardForEnumerator(e);
            if !g.isNull() {
                let gstatus = self
                    .d_qstate
                    .get()
                    .getValuation()
                    .getSatValue(&TNode::from(&g));
                if gstatus.isNull() || !*gstatus.getConst::<bool>() {
                    continue;
                }
            }
            let eman = self.getEnumValueManagerFor(e);
            let nv = eman.getEnumeratedValue(activeIncomplete);
            n.push(e.clone());
            ret = ret && !nv.isNull();
            v.push(nv);
        }
        ret
    }

    /// Get or make enumerator manager for the enumerator e.
    fn getEnumValueManagerFor(&self, e: &Node) -> Rc<EnumValueManager> {
        if let Some(eman) = self.d_enumManager.borrow().get(e) {
            return Rc::clone(eman);
        }
        // otherwise, allocate it
        let f = self.d_tds.getSynthFunForEnumerator(e);
        let hasExamples =
            self.d_exampleInfer.hasExamples(&f) && self.d_exampleInfer.getNumExamples(&f) != 0;
        let eman = Rc::new(EnumValueManager::new(
            &self.base.env(),
            &self.d_qim,
            &self.d_treg,
            &self.d_stats,
            e,
            hasExamples,
        ));
        self.d_enumManager
            .borrow_mut()
            .insert(e.clone(), Rc::clone(&eman));
        // set up the examples
        if hasExamples {
            let eec = eman.getExampleEvalCache();
            Assert!(eec.is_some());
            let eec = eec.expect("an example evaluation cache");
            for i in 0..self.d_exampleInfer.getNumExamples(&f) {
                let mut input: Vec<Node> = Vec::new();
                self.d_exampleInfer.getExample(&f, i, &mut input);
                eec.addExample(&input);
            }
        }
        eman
    }

    /// Get or make the expression miner manager for enumerator e.
    fn getExprMinerManagerFor(&self, e: &Node) -> Option<Rc<ExpressionMinerManager>> {
        if !self.d_runExprMiner {
            return None;
        }
        if let Some(emm) = self.d_exprm.borrow().get(e) {
            return Some(Rc::clone(emm));
        }
        let emm = Rc::new(ExpressionMinerManager::new(&self.base.env()));
        self.d_exprm.borrow_mut().insert(e.clone(), Rc::clone(&emm));
        emm.initializeSygus(&e.getType(None));
        Some(emm)
    }

    /// record solution (this is used to construct solutions later)
    fn recordSolution(&self, vs: &[Node]) {
        Assert!(vs.len() == self.d_candidates.borrow().len());
        let mut sv = self.d_solutionValues.borrow_mut();
        sv.clear();
        sv.push(vs.to_vec());
    }

    /// get synth solutions internal
    ///
    /// This function constructs the body of solutions for all
    /// functions-to-synthesize in this conjecture and stores them in sols, in
    /// order. For each solution added to sols, we add an integer indicating
    /// what kind of solution n is, where if sols[i] is:
    /// (0) the (builtin) body of a solution for the function-to-synthesize
    ///     ...
    /// (1) the sygus datatype term of a solution
    ///     ...
    /// This function returns true if a solution was found and false
    /// otherwise.
    fn getSynthSolutionsInternal(&self, sols: &mut Vec<Node>, statuses: &mut Vec<i8>) -> bool {
        if !self.d_hasSolution.get() {
            return false;
        }
        if self.d_computedSolution.get() {
            sols.extend(self.d_sol.borrow().iter().cloned());
            statuses.extend(self.d_solStatus.borrow().iter().cloned());
            return true;
        }
        self.d_computedSolution.set(true);
        // get the (SyGuS datatype) values of the solutions, if they exist
        let svals: Vec<Node> = self
            .d_solutionValues
            .borrow()
            .last()
            .cloned()
            .unwrap_or_default();
        let dq = self.getConjecture();
        let deq = self.getEmbeddedConjecture();
        for i in 0..deq[0].getNumChildren() {
            let prog = Node::from(&deq[0][i]);
            let tn = prog.getType(None);
            Assert!(tn.isDatatype());
            // get the solution
            let mut sol = Node::null();
            let mut status: i8 = -1;
            if self.isSingleInvocation() {
                sol = self.d_ceg_si.getSolution(i, &tn, &mut status, true);
                if sol.isNull() {
                    return false;
                }
                if sol.getKind() == Kind::LAMBDA {
                    sol = Node::from(&sol[1]);
                }
            } else if !svals.is_empty() {
                // the solution is the value of the last term
                sol = svals[i].clone();
                status = 1;

                // check if there was a template
                let sf = Node::from(&dq[0][i]);
                let templ = self.d_templInfer.getTemplate(&sf);
                if !templ.isNull() {
                    let templa = TNode::from(&self.d_templInfer.getTemplateArg(&sf));
                    // make the builtin version of the full solution
                    sol = self.d_tds.sygusToBuiltin(&sol, &sol.getType(None));
                    let tsol = TNode::from(&sol);
                    sol = templ.substitute(&templa, &tsol, None);
                    sol = self.base.rewrite(&sol);
                    // now, reconstruct to the syntax
                    sol = self
                        .d_ceg_si
                        .reconstructToSyntax(&sol, &tn, &mut status, true);
                    if sol.getKind() == Kind::LAMBDA {
                        sol = Node::from(&sol[1]);
                    }
                }
            }
            self.d_sol.borrow_mut().push(sol.clone());
            self.d_solStatus.borrow_mut().push(status);
            // Note that this assumes that the name of the resulting datatype
            // matches the original name from the user. This is usually the
            // case, although if grammar normalization is used, it is not. If
            // it is not, the names in the annotation will not match, but no
            // failures will occur. Also note that we do not print annotations
            // if the solution was not reconstructed to the grammar (status !=
            // 1), which is the case if the grammar is ignored by single
            // invocation above. On the other hand, annotations will be printed
            // correctly if the solution was successfully reconstructed by
            // single invocation (status == 1).
            if self.base.isOutputOn(OutputTag::SYGUS_SOL_GTERM) && status == 1 {
                let psol = getPrintableSygusToBuiltin(&sol);
                let out = self.base.output(OutputTag::SYGUS_SOL_GTERM);
                stream!(
                    &mut *out.borrow_mut(),
                    "(sygus-sol-gterm (",
                    &dq[0][i],
                    " ",
                    &psol,
                    "))",
                    endl
                );
            }
        }
        sols.extend(self.d_sol.borrow().iter().cloned());
        statuses.extend(self.d_solStatus.borrow().iter().cloned());
        true
    }

    /// Run expression mining on the last synthesis solution. Return true
    /// if we should skip it.
    ///
    /// This method also prints the current synthesis solution to output stream
    /// out when sygusStream is enabled, which does not enclose solutions in
    /// parentheses. If sygusStream is enabled, this always returns true, as
    /// the current solution should be printed and then immediately excluded.
    fn runExprMiner(&self) -> bool {
        let sygusStream = self.base.options().borrow().quantifiers().sygusStream;
        // if not using expression mining and sygus stream
        if !self.d_runExprMiner && !sygusStream {
            return false;
        }
        let deq = self.getEmbeddedConjecture();
        Assert!(self.getConjecture()[0].getNumChildren() == deq[0].getNumChildren());
        let mut sols: Vec<Node> = Vec::new();
        let mut statuses: Vec<i8> = Vec::new();
        if !self.getSynthSolutionsInternal(&mut sols, &mut statuses) {
            return false;
        }
        // always exclude if sygus stream is enabled
        let mut doExclude = sygusStream;
        let nm = self.base.nodeManager();
        let out = self.base.options().borrow().base().out.star();
        for i in 0..deq[0].getNumChildren() {
            let sol = &sols[i];
            if sol.isNull() {
                // failed to reconstruct to syntax, skip
                continue;
            }
            let e = Node::from(&deq[0][i]);
            let status = statuses[i];
            // run expression mining
            if status != 0
                && let Some(emm) = self.getExprMinerManagerFor(&e)
            {
                let ret = emm.addTerm(sol);
                if !ret {
                    // count the number of filtered solutions
                    self.d_stats.d_filtered_solutions.add(1);
                    // if any term is excluded due to mining, its output is
                    // excluded from sygus stream, and the entire solution
                    // is excluded.
                    doExclude = true;
                    continue;
                }
            }
            // print to stream
            if !sygusStream {
                continue;
            }
            // eikon: the stream is borrowed only to print, as the mining
            // above runs a subsolver.
            let mut out = out.borrow_mut();
            let tn = e.getType(None);
            let dt = tn.getDType();
            let mut ss = stringstream::new();
            stream!(&mut ss, &e);
            let mut f = ss.str();
            f.remove(0);
            stream!(&mut *out, "(define-fun ", f, " ");
            // Only include variables that are truly bound variables of the
            // function-to-synthesize. This means we exclude variables that
            // encode external terms. This ensures that --sygus-stream prints
            // solutions with no arguments on the predicate for responses to
            // the get-abduct command.
            // pvs stores the variables that will be printed in the argument
            // list below.
            let mut pvs: Vec<Node> = Vec::new();
            let vl = dt.getSygusVarList();
            if !vl.isNull() {
                Assert!(vl.getKind() == Kind::BOUND_VAR_LIST);
                for v in vl.begin() {
                    if !v.hasAttribute(SygusVarToTermAttribute) {
                        pvs.push(Node::from(v));
                    }
                }
            }
            if pvs.is_empty() {
                stream!(&mut *out, "() ");
            } else {
                let vl = nm.mkNode(Kind::BOUND_VAR_LIST, &pvs);
                stream!(&mut *out, &vl, " ");
            }
            stream!(&mut *out, &dt.getSygusType(), " ");
            if status == 0 {
                stream!(&mut *out, sol);
            } else {
                let bsol = datatypes_utils::sygusToBuiltin(sol, Some(true));
                stream!(&mut *out, &bsol);
            }
            stream!(&mut *out, ")", endl);
        }
        doExclude
    }
}
