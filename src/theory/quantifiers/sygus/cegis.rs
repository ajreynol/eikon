//! Port of src/theory/quantifiers/sygus/cegis.{h,cpp}.
//!
//! cegis
//!
//! eikon: `Cegis` is a sygus module and the base class of `CegisUnif` and
//! `CegisCoreConnective`, and its methods call virtual methods that they
//! override (`processInitialize`, `processConstructCandidates`), so it is a
//! trait over `SygusModule`, with its members in `Cegis_data` and an
//! accessor of that name; `Cegis_data` is itself the plain module, as
//! `InstMatchGenerator_data` is (docs/porting.md, "Inheritance and virtual
//! methods"). Its overrides of `SygusModule`'s methods, and its versions of
//! its own virtual methods, are functions named for the class and the method
//! (`Cegis_initialize`), which the derived classes call where cvc5 calls
//! `Cegis::initialize`. Its protected methods that call no virtual method are
//! inherent methods of `Cegis_data`. `d_eval_unfold`, which cvc5 takes from
//! the term database once, is read from it where it is used. The `Trace`
//! statements, and the code under `TraceIsOn`, are not ported.
//!
//! The refinement lemmas are kept in hash sets, which eikon iterates in its
//! own order (docs/porting.md, "Hash tables iterate in their own order").

use std::cell::{Cell, RefCell};
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm as expr;
use crate::expr::node_manager::NodeManager;
use crate::expr::subs::Subs;
use crate::options::{CegisSampleMode, SygusEvalUnfoldMode, SygusGrammarConsMode};
use crate::smt::env::Env;
use crate::theory::inference_id::InferenceId;
use crate::theory::inference_manager_buffered::InferenceManagerBuffered;
use crate::theory::quantifiers::lazy_trie::LazyTrieEvaluator;
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::sygus::sygus_invariance::{
    EvalSygusInvarianceTest, SygusInvarianceTest,
};
use crate::theory::quantifiers::sygus::sygus_module::{SygusModule, SygusModule_data};
use crate::theory::quantifiers::sygus::sygus_repair_const::SygusRepairConst;
use crate::theory::quantifiers::sygus::synth_conjecture::SynthConjecture;
use crate::theory::quantifiers::sygus::term_database_sygus::{EnumeratorRole, TermDbSygus};
use crate::theory::quantifiers::sygus_sampler::SygusSampler;
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::util::hash::{HashMap, HashSet};
use crate::{Assert, AssertEqual, Kind};

/// Cegis
///
/// The default sygus module for synthesis, counterexample-guided inductive
/// synthesis (CEGIS).
///
/// It initializes a list of sygus enumerators that are one-to-one with
/// candidates, and returns a list of candidates that are the model values
/// of these enumerators on calls to constructCandidates.
///
/// It implements an optimization (getRefinementEvalLemmas) that evaluates all
/// previous refinement lemmas for a term before returning it as a candidate
/// in calls to constructCandidates.
pub struct Cegis_data {
    pub base: SygusModule_data,
    /// Base body of the conjecture
    pub d_base_body: RefCell<Node>,
    /// Base variables of the conjecture
    pub d_base_vars: RefCell<Vec<Node>>,
    //----------------------------------cegis-implementation-specific
    /// refinement lemmas
    pub d_refinement_lemmas: RefCell<Vec<Node>>,
    /// (processed) conjunctions of refinement lemmas that are not unit
    pub d_refinement_lemma_conj: RefCell<HashSet<Node>>,
    /// (processed) conjunctions of refinement lemmas that are unit
    pub d_refinement_lemma_unit: RefCell<HashSet<Node>>,
    /// substitution entailed by d_refinement_lemma_unit
    pub d_rl_eval_hds: RefCell<Vec<Node>>,
    pub d_rl_vals: RefCell<Vec<Node>>,
    /// all variables appearing in refinement lemmas
    pub d_refinement_lemma_vars: RefCell<HashSet<Node>>,
    /// Are the counterexample variables closed enumerable? If not, we do not
    /// send refinement lemmas to the datatypes solver.
    pub d_cexClosedEnum: Cell<bool>,
    //----------------------------------end cegis-implementation-specific

    //----------------------------------- refinement lemma sampling
    /// sampler object for the option cegisSample()
    ///
    /// This samples points of the type of the inner variables of the
    /// synthesis conjecture (d_base_vars).
    pub d_cegis_sampler: RefCell<SygusSampler>,
    /// cegis sample refine points
    ///
    /// Stores the list of indices of sample points in d_cegis_sampler we have
    /// added as refinement lemmas.
    pub d_cegis_sample_refine: RefCell<HashSet<u32>>,
    //----------------------------------- end refinement lemma sampling
    /// are we using grammar-based repair?
    ///
    /// This flag is set ot true if at least one of the enumerators allocated
    /// by this class has been configured to allow model values with symbolic
    /// constructors, such as the "any constant" constructor.
    pub d_usingSymCons: Cell<bool>,
    /// The substitution of the functions-to-synthesize to their evaluation
    /// functions, used for evaluation unfolding.
    pub d_euSubs: Subs,
    /// Whether we are doing evaluation unfolding
    pub d_doEvalUnfold: Cell<bool>,
}

impl Cegis_data {
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        qim: &Weak<QuantifiersInferenceManager>,
        tds: &Rc<TermDbSygus>,
        p: &Weak<SynthConjecture>,
    ) -> Self {
        Cegis_data {
            base: SygusModule_data::new(env, qs, qim, tds, p),
            d_base_body: RefCell::new(Node::null()),
            d_base_vars: RefCell::new(Vec::new()),
            d_refinement_lemmas: RefCell::new(Vec::new()),
            d_refinement_lemma_conj: RefCell::new(HashSet::default()),
            d_refinement_lemma_unit: RefCell::new(HashSet::default()),
            d_rl_eval_hds: RefCell::new(Vec::new()),
            d_rl_vals: RefCell::new(Vec::new()),
            d_refinement_lemma_vars: RefCell::new(HashSet::default()),
            d_cexClosedEnum: Cell::new(false),
            d_cegis_sampler: RefCell::new(SygusSampler::new(env)),
            d_cegis_sample_refine: RefCell::new(HashSet::default()),
            d_usingSymCons: Cell::new(false),
            d_euSubs: Subs::default(),
            d_doEvalUnfold: Cell::new(false),
        }
    }

    fn tds(&self) -> &Rc<TermDbSygus> {
        &self.base.d_tds
    }

    fn qim(&self) -> Rc<QuantifiersInferenceManager> {
        self.base.d_qim.get()
    }

    fn parent(&self) -> Rc<SynthConjecture> {
        self.base.d_parent.get()
    }

    fn nodeManager(&self) -> Rc<NodeManager> {
        self.base.base.nodeManager()
    }

    /// add refinement lemma
    ///
    /// This adds a lemma to the specification. It returns true if this lemma
    /// was not already present in our database of refinement lemmas.
    pub fn addRefinementLemma(&self, lem: &Node) {
        self.d_refinement_lemmas.borrow_mut().push(lem.clone());
        // apply existing substitution
        let mut slem = lem.clone();
        if !self.d_rl_eval_hds.borrow().is_empty() {
            slem = lem.substitute_iter(
                &self.d_rl_eval_hds.borrow()[..],
                &self.d_rl_vals.borrow()[..],
                None,
            );
        }
        // rewrite with extended rewriter
        slem = self.tds().rewriteNode(&slem);
        // collect all variables in slem
        expr::getSymbols(
            &TNode::from(&slem),
            &mut self.d_refinement_lemma_vars.borrow_mut(),
        );
        let mut waiting: Vec<Node> = vec![lem.clone()];
        let mut wcounter: usize = 0;
        // while we are not done adding lemmas
        while wcounter < waiting.len() {
            // add the conjunct, possibly propagating
            self.addRefinementLemmaConjunct(wcounter, &mut waiting);
            wcounter += 1;
        }
    }

    /// add refinement lemma conjunct
    ///
    /// This is a helper function for addRefinementLemma.
    ///
    /// This adds waiting[wcounter] to the proper vector (d_refinement_lemma_conj
    /// or d_refinement_lemma_unit). In the case that it is a unit, it may
    /// propagate. This may impact other waiting conjuncts by applying the
    /// substitution, which updates waiting.
    fn addRefinementLemmaConjunct(&self, wcounter: usize, waiting: &mut Vec<Node>) {
        let mut lem = waiting[wcounter].clone();
        lem = self.base.base.rewrite(&lem);
        // apply substitution and rewrite if applicable
        if lem.isConst() {
            if !*lem.getConst::<bool>() {
                // conjecture is infeasible
            } else {
                return;
            }
        }
        // break into conjunctions
        if lem.getKind() == Kind::AND {
            for lc in lem.begin() {
                waiting.push(Node::from(lc));
            }
            return;
        }
        // does this correspond to a substitution?
        let nm = self.nodeManager();
        let mut term = Node::null();
        let mut val = Node::null();
        if lem.getKind() == Kind::EQUAL {
            for i in 0..2 {
                if lem[i].isConst() && self.tds().isEvaluationPoint(&Node::from(&lem[1 - i])) {
                    term = Node::from(&lem[1 - i]);
                    val = Node::from(&lem[i]);
                    break;
                }
            }
        } else {
            term = if lem.getKind() == Kind::NOT {
                Node::from(&lem[0])
            } else {
                lem.clone()
            };
            // predicate case: the conjunct is a (negated) evaluation point
            if self.tds().isEvaluationPoint(&term) {
                val = nm.mkConst(&(lem.getKind() != Kind::NOT));
            }
        }
        if !val.isNull() {
            if self.d_refinement_lemma_unit.borrow().contains(&lem) {
                // already added
                return;
            }
            self.d_rl_eval_hds.borrow_mut().push(term.clone());
            self.d_rl_vals.borrow_mut().push(val.clone());
            self.d_refinement_lemma_unit
                .borrow_mut()
                .insert(lem.clone());

            let tterm = TNode::from(&term);
            let tval = TNode::from(&val);
            // apply to waiting lemmas beyond this one
            for w in waiting.iter_mut().skip(wcounter + 1) {
                *w = w.substitute(&tterm, &tval, None);
            }
            // apply to all existing refinement lemmas
            let mut to_rem: Vec<Node> = Vec::new();
            for rl in self.d_refinement_lemma_conj.borrow().iter() {
                let srl = rl.substitute(&tterm, &tval, None);
                if srl != *rl {
                    waiting.push(srl);
                    to_rem.push(rl.clone());
                }
            }
            for tr in &to_rem {
                self.d_refinement_lemma_conj.borrow_mut().remove(tr);
            }
        } else {
            self.d_refinement_lemma_conj.borrow_mut().insert(lem);
        }
    }

    /// sample add refinement lemma
    ///
    /// This function will check if there is a sample point in d_sampler that
    /// refutes the candidate solution (d_quant_vars->vals). If so, it adds a
    /// refinement lemma to the lists d_refinement_lemmas that corresponds to
    /// that sample point, and adds a lemma to lems if cegisSample mode is not
    /// trust.
    pub fn sampleAddRefinementLemma(&self, candidates: &[Node], vals: &[Node]) -> bool {
        Assert!(vals.len() == candidates.len());
        let mut sbody = self
            .d_base_body
            .borrow()
            .substitute_iter(candidates, vals, None);
        // do eager rewriting
        sbody = self.base.base.rewrite(&sbody);

        let nm = self.nodeManager();
        let npoints = self.d_cegis_sampler.borrow().getNumSamplePoints();
        for i in 0..npoints {
            if !self.d_cegis_sample_refine.borrow().contains(&i) {
                let ev = self.d_cegis_sampler.borrow().evaluate(&sbody, i);
                Assert!(ev.getType(None).isBoolean());
                // if it evaluates to false
                if ev.isConst() && !*ev.getConst::<bool>() {
                    // mark this as a CEGIS point (no longer sampled)
                    self.d_cegis_sample_refine.borrow_mut().insert(i);
                    let pt: Vec<Node> = self
                        .d_cegis_sampler
                        .borrow()
                        .getSamplePoint(i as usize)
                        .to_vec();
                    Assert!(self.d_base_vars.borrow().len() == pt.len());
                    let mut rlem = self.d_base_body.borrow().substitute_iter(
                        &self.d_base_vars.borrow()[..],
                        &pt[..],
                        None,
                    );
                    rlem = self.base.base.rewrite(&rlem);
                    if !self.d_refinement_lemmas.borrow().contains(&rlem) {
                        self.addRefinementLemma(&rlem);
                        // if trust, we are not interested in sending out
                        // refinement lemmas
                        if self.base.base.options().borrow().quantifiers().cegisSample
                            != CegisSampleMode::TRUST
                        {
                            let lem = nm.mkNode(
                                Kind::OR,
                                vec![self.parent().getConjecture().negate(), rlem],
                            );
                            self.qim().addPendingLemma(
                                &lem,
                                InferenceId::QUANTIFIERS_SYGUS_CEGIS_REFINE_SAMPLE,
                                None,
                                None,
                                None,
                            );
                        }
                        return true;
                    }
                }
            }
        }
        false
    }

    /// add the refinement lemma evaluation lemmas
    ///
    /// For each refinement lemma in d_refinement_lemmas, if the given
    /// candidate values do not satisfy it, we add a lemma that excludes the
    /// candidate values and others that also do not satisfy it to the lemma
    /// list. Returns true if any lemmas were added.
    pub fn addEvalLemmas(&self, candidates: &[Node], candidate_values: &[Node]) -> bool {
        // First, decide if this call will apply "conjecture-specific
        // refinement". In other words, in some settings, the following method
        // will identify and block a class of solutions {candidates -> S} that
        // generalizes the current one (given by {candidates ->
        // candidate_values}), such that for each candidate_values' in S, we
        // have that {candidates -> candidate_values'} is also not a solution
        // for the given conjecture. We may not apply this form of refinement
        // if any (relevant) enumerator in candidates is "actively generated"
        // (see TermDbSygs::isPassiveEnumerator), since its model values are
        // themselves interpreted as classes of solutions.
        let mut doGen = true;
        for v in candidates {
            // if it is relevant to refinement
            if self.d_refinement_lemma_vars.borrow().contains(v)
                && !self.tds().isPassiveEnumerator(v)
            {
                doGen = false;
                break;
            }
        }
        let nm = self.nodeManager();
        let mut addedEvalLemmas = false;
        // Refinement evaluation should not be done for grammars with symbolic
        // constructors.
        if !self.d_usingSymCons.get() {
            // see if any refinement lemma is refuted by evaluation
            if doGen {
                let mut cre_lems: Vec<Node> = Vec::new();
                self.getRefinementEvalLemmas(candidates, candidate_values, &mut cre_lems);
                if !cre_lems.is_empty() {
                    for cl in &cre_lems {
                        self.qim().addPendingLemma(
                            cl,
                            InferenceId::QUANTIFIERS_SYGUS_REFINE_EVAL,
                            None,
                            None,
                            None,
                        );
                    }
                    addedEvalLemmas = true;
                    // we could, but do not return here. experimentally, it is
                    // better to add the lemmas below as well, in parallel.
                }
            } else {
                // just check whether the refinement lemmas are satisfied,
                // fail if not
                if self.checkRefinementEvalLemmas(candidates, candidate_values) {
                    return true;
                }
            }
        }
        // we only do evaluation unfolding for passive enumerators
        let doEvalUnfold = doGen && self.d_doEvalUnfold.get();
        if doEvalUnfold {
            let mut eager_terms: Vec<Node> = Vec::new();
            let mut eager_vals: Vec<Node> = Vec::new();
            let mut eager_exps: Vec<Node> = Vec::new();
            for (c, cv) in candidates.iter().zip(candidate_values) {
                self.tds().getEvalUnfold().registerModelValue(
                    c,
                    cv,
                    &mut eager_terms,
                    &mut eager_vals,
                    &mut eager_exps,
                );
            }
            for i in 0..eager_terms.len() {
                let mut lem = nm.mkNode(
                    Kind::OR,
                    vec![
                        eager_exps[i].negate(),
                        eager_terms[i].eqNode(&eager_vals[i]),
                    ],
                );
                // apply the substitution, which ensures that this lemma does
                // not contain free variables (e.g. if using forward
                // declarations).
                lem = self.d_euSubs.apply(&lem);
                self.qim().addPendingLemma(
                    &lem,
                    InferenceId::QUANTIFIERS_SYGUS_EVAL_UNFOLD,
                    None,
                    None,
                    None,
                );
                addedEvalLemmas = true;
            }
        }
        addedEvalLemmas
    }

    /// Get the substitution for the refinement lemmas, the conjunction of
    /// the refinement lemmas, and the propagated values.
    pub fn getRefinementLemmaFormula(&self) -> Node {
        let mut conj: Vec<Node> = self.d_refinement_lemmas.borrow().clone();
        // get the propagated values
        {
            let hds = self.d_rl_eval_hds.borrow();
            let vals = self.d_rl_vals.borrow();
            for (h, v) in hds.iter().zip(vals.iter()) {
                conj.push(h.eqNode(v));
            }
        }
        // make the formula
        let nm = self.nodeManager();
        if conj.is_empty() {
            nm.mkConst(&true)
        } else if conj.len() == 1 {
            conj[0].clone()
        } else {
            nm.mkNode(Kind::AND, &conj)
        }
    }

    /// Get refinement evaluation lemmas
    ///
    /// This method performs "refinement evaluation", that is, it tests
    /// whether the current solution, given by { vs -> ms }, satisfies all
    /// current refinement lemmas. If it does not, it may add blocking lemmas L
    /// to lems which exclude (a generalization of) the current solution.
    ///
    /// Given a refinement lemma R(f,k) for the current candidate f and
    /// counterexample point k, ...
    ///
    /// Returns true if any such lemma exists.
    pub fn getRefinementEvalLemmas(&self, vs: &[Node], ms: &[Node], lems: &mut Vec<Node>) -> bool {
        Assert!(vs.len() == ms.len());

        let nm = self.nodeManager();

        let nfalse = nm.mkConst(&false);
        let neg_guard = self.parent().getConjecture().negate();
        let mut ret = false;

        for r in 0..2 {
            let rlemmas: Vec<Node> = if r == 0 {
                self.d_refinement_lemma_unit
                    .borrow()
                    .iter()
                    .cloned()
                    .collect()
            } else {
                self.d_refinement_lemma_conj
                    .borrow()
                    .iter()
                    .cloned()
                    .collect()
            };
            for lem in &rlemmas {
                Assert!(!lem.isNull());
                let mut vsit = EvalSygusInvarianceTest::new(self.base.base.env().getRewriter());
                let lemcs = lem.substitute_iter(vs, ms, None);
                let lemcsu = self.tds().rewriteNode(&lemcs);
                if lemcsu.isConst() && !*lemcsu.getConst::<bool>() {
                    ret = true;
                    let mut msu: Vec<Node> = ms.to_vec();
                    let mut mexp: Vec<Node> = Vec::new();
                    let mut var_count = std::collections::BTreeMap::new();
                    for k in 0..vs.len() {
                        vsit.setUpdatedTerm(&msu[k]);
                        msu[k] = vs[k].clone();
                        // substitute for everything except this
                        let sconj = lem.substitute_iter(vs, &msu[..], None);
                        vsit.init(&sconj, &vs[k], &nfalse);
                        // get minimal explanation for this
                        let ut = vsit.getUpdatedTerm();
                        self.tds().getExplain().getExplanationFor_count(
                            &vs[k],
                            &ut,
                            &mut mexp,
                            &mut vsit,
                            &mut var_count,
                            Some(false),
                        );
                        msu[k] = vsit.getUpdatedTerm();
                    }
                    let cre_lem = if !mexp.is_empty() {
                        let en = if mexp.len() == 1 {
                            mexp[0].clone()
                        } else {
                            nm.mkNode(Kind::AND, &mexp)
                        };
                        nm.mkNode(Kind::OR, vec![en.negate(), neg_guard.clone()])
                    } else {
                        neg_guard.clone()
                    };
                    if !lems.contains(&cre_lem) {
                        lems.push(cre_lem);
                    }
                }
            }
            if !lems.is_empty() {
                break;
            }
        }
        ret
    }

    /// Check refinement evaluation lemmas
    ///
    /// This method is similar to above, but does not perform any
    /// generalization techniques. It is used when we are using only fast
    /// enumerators for all functions-to-synthesize.
    ///
    /// Returns true if a refinement lemma is false for the solution
    /// { vs -> ms }.
    pub fn checkRefinementEvalLemmas(&self, vs: &[Node], ms: &[Node]) -> bool {
        // Maybe we already evaluated some terms in refinement lemmas.
        // In particular, the example eval cache for f may have some
        // evaluations cached, which we add to evalVisited and pass to the
        // evaluator below.
        let mut evalVisited: HashMap<Node, Node> = HashMap::default();
        let parent = self.parent();
        let ei = parent.getExampleInfer();
        for i in 0..vs.len() {
            let f = &vs[i];
            if let Some(eec) = parent.getExampleEvalCache(f) {
                // get the results we obtained through the example evaluation
                // utility
                let mut vsProc: Vec<Node> = Vec::new();
                let mut msProc: Vec<Node> = Vec::new();
                let bmsi = self.tds().sygusToBuiltin(&ms[i], &ms[i].getType(None));
                ei.getExampleTerms(f, &mut vsProc);
                eec.evaluateVec(&bmsi, &mut msProc, None);
                Assert!(vsProc.len() == msProc.len());
                for (vp, mp) in vsProc.iter().zip(msProc.iter()) {
                    AssertEqual!(vp.getType(None), mp.getType(None));
                    evalVisited.insert(vp.clone(), mp.clone());
                }
            }
        }

        for r in 0..2 {
            let rlemmas: Vec<Node> = if r == 0 {
                self.d_refinement_lemma_unit
                    .borrow()
                    .iter()
                    .cloned()
                    .collect()
            } else {
                self.d_refinement_lemma_conj
                    .borrow()
                    .iter()
                    .cloned()
                    .collect()
            };
            for lem in &rlemmas {
                // We may have computed the evaluation of some function
                // applications via example-based symmetry breaking, stored in
                // evalVisited.
                let lemcsu =
                    self.base
                        .base
                        .evaluate_visited(&TNode::from(lem), vs, ms, &evalVisited, true);
                if lemcsu.isConst() && !*lemcsu.getConst::<bool>() {
                    return true;
                }
            }
        }
        false
    }
}

/// The virtual methods of Cegis, which the classes derived from it
/// override.
pub trait Cegis: SygusModule {
    fn Cegis_data(&self) -> &Cegis_data;

    /// do cegis-implementation-specific initialization for this class
    fn processInitialize(&self, conj: &Node, n: &Node, candidates: &[Node]) -> bool {
        Cegis_processInitialize(self, conj, n, candidates)
    }

    /// do cegis-implementation-specific post-processing for construct
    /// candidate
    ///
    /// satisfiedRl is whether all refinement lemmas are satisfied under the
    /// substitution { enums -> enum_values }.
    fn processConstructCandidates(
        &self,
        enums: &[Node],
        enum_values: &[Node],
        candidates: &[Node],
        candidate_values: &mut Vec<Node>,
        satisfiedRl: bool,
    ) -> bool {
        Cegis_processConstructCandidates(
            self,
            enums,
            enum_values,
            candidates,
            candidate_values,
            satisfiedRl,
        )
    }
}

/// Cegis::initialize
pub fn Cegis_initialize<C: Cegis + ?Sized>(
    this: &C,
    conj: &Node,
    n: &Node,
    candidates: &[Node],
) -> bool {
    let d = this.Cegis_data();
    let mut base_body = n.clone();
    d.d_cexClosedEnum.set(true);
    if base_body.getKind() == Kind::NOT && base_body[0].getKind() == Kind::FORALL {
        for v in base_body[0][0].begin() {
            d.d_base_vars.borrow_mut().push(Node::from(v));
            if !v.getType(None).isClosedEnumerable() {
                // not closed enumerable, refinement lemmas cannot be sent to
                // the quantifier-free datatype solver
                d.d_cexClosedEnum.set(false);
            }
        }
        base_body = Node::from(&base_body[0][1]);
    }
    *d.d_base_body.borrow_mut() = base_body.clone();

    let (cegisSample, evalUnfoldMode) = {
        let opts = d.base.base.options();
        let opts = opts.borrow();
        (
            opts.quantifiers().cegisSample,
            opts.quantifiers().sygusEvalUnfoldMode,
        )
    };
    // eikon: --sygus-samples is expert, so its value is its default.
    let sygusSamples: u32 = 1000;
    // assign the cegis sampler if applicable
    if cegisSample != CegisSampleMode::NONE {
        let bt = base_body.getType(None);
        d.d_cegis_sampler.borrow_mut().initialize(
            &bt,
            &d.d_base_vars.borrow()[..],
            sygusSamples,
            None,
        );
    }
    Assert!(conj.getKind() == Kind::FORALL);
    Assert!(conj[0].getNumChildren() == candidates.len());
    // construct the substitution d_euSubs if evaluation unfolding is enabled.
    if evalUnfoldMode != SygusEvalUnfoldMode::NONE {
        d.d_doEvalUnfold.set(true);
        let nm = d.base.base.nodeManager();
        for i in 0..conj[0].getNumChildren() {
            let tn = candidates[i].getType(None);
            let ti = d.base.d_tds.getTypeInfo(&tn);
            let vars = ti.getVarList();
            let vs: Vec<Node> = vars
                .iter()
                .map(|v| NodeManager::mkBoundVar_type(&v.getType(None)))
                .collect();
            let mut eargs: Vec<Node> = vec![candidates[i].clone()];
            let ret = if !vs.is_empty() {
                let lvl = nm.mkNode(Kind::BOUND_VAR_LIST, &vs);
                eargs.extend(vs.iter().cloned());
                nm.mkNode(
                    Kind::LAMBDA,
                    vec![lvl, nm.mkNode(Kind::DT_SYGUS_EVAL, &eargs)],
                )
            } else {
                nm.mkNode(Kind::DT_SYGUS_EVAL, &eargs)
            };
            let rt = ret.getType(None);
            if rt.isRegExp() || (rt.isFunction() && rt.getRangeType().isRegExp()) {
                // cannot do evaluation unfolding for regular expressions
                d.d_doEvalUnfold.set(false);
                break;
            }
            d.d_euSubs.add(&Node::from(&conj[0][i]), Some(&ret));
        }
    }
    this.processInitialize(conj, n, candidates)
}

/// Cegis::processInitialize
pub fn Cegis_processInitialize<C: Cegis + ?Sized>(
    this: &C,
    conj: &Node,
    _n: &Node,
    candidates: &[Node],
) -> bool {
    let d = this.Cegis_data();
    let csize = candidates.len();
    // The role of enumerators is to be either the single solution or part of
    // a solution involving multiple enumerators.
    let erole = if csize == 1 {
        EnumeratorRole::ROLE_ENUM_SINGLE_SOLUTION
    } else {
        EnumeratorRole::ROLE_ENUM_MULTI_SOLUTION
    };
    let (sygusRepairConst, grammarConsMode) = {
        let opts = d.base.base.options();
        let opts = opts.borrow();
        (
            opts.quantifiers().sygusRepairConst,
            opts.quantifiers().sygusGrammarConsMode,
        )
    };
    let tds = &d.base.d_tds;
    // initialize an enumerator for each candidate
    let mut activeGuards: Vec<Node> = Vec::new();
    for e in candidates {
        // We use symbolic constants if we are doing repair constants or if
        // the grammar construction was not simple.
        if sygusRepairConst || grammarConsMode != SygusGrammarConsMode::SIMPLE {
            let ctn = e.getType(None);
            tds.registerSygusType(&ctn);
            let cti = tds.getTypeInfo(&ctn);
            if cti.hasSubtermSymbolicCons() {
                // remember that we are using symbolic constructors
                d.d_usingSymCons.set(true);
            }
        }
        tds.registerEnumerator(e, e, Some(&d.base.d_parent), erole);
        let g = tds.getActiveGuardForEnumerator(e);
        if !g.isNull() {
            activeGuards.push(g);
        }
    }
    if !activeGuards.is_empty() {
        // This lemma has the semantics "if the conjecture holds, then there
        // must be another value to enumerate for each function to
        // synthesize". Note that active guards are only assigned for
        // "actively generated" enumerators, e.g. when using sygus-enum=fast.
        // Thus, this lemma is typically only added for single function
        // conjectures. This lemma allows us to answer infeasible when we run
        // out of values (for finite grammars).
        let nm = d.base.base.nodeManager();
        let enumLem = nm.mkNode(Kind::IMPLIES, vec![conj.clone(), nm.mkAnd(&activeGuards)]);
        d.base
            .d_qim
            .get()
            .lemma(&enumLem, InferenceId::QUANTIFIERS_SYGUS_COMPLETE_ENUM, None);
    }
    true
}

/// Cegis::getTermList
pub fn Cegis_getTermList<C: Cegis + ?Sized>(_this: &C, candidates: &[Node], enums: &mut Vec<Node>) {
    enums.extend(candidates.iter().cloned());
}

/// Cegis::constructCandidates
pub fn Cegis_constructCandidates<C: Cegis + ?Sized>(
    this: &C,
    enums: &[Node],
    enum_values: &[Node],
    candidates: &[Node],
    candidate_values: &mut Vec<Node>,
) -> bool {
    let d = this.Cegis_data();
    let (sygusRepairConst, cegisSample) = {
        let opts = d.base.base.options();
        let opts = opts.borrow();
        (
            opts.quantifiers().sygusRepairConst,
            opts.quantifiers().cegisSample,
        )
    };
    // if we are using grammar-based repair
    if d.d_usingSymCons.get() && sygusRepairConst {
        let parent = d.base.d_parent.get();
        let src = parent.getRepairConst();
        // check if any enum_values have symbolic terms that must be repaired
        let mustRepair = enum_values.iter().any(SygusRepairConst::mustRepair);
        // if the solution contains a subterm that must be repaired
        if mustRepair {
            let fail_cvs: Vec<Node> = enum_values.to_vec();
            Assert!(candidates.len() == fail_cvs.len());
            // try to solve entire problem?
            if src.repairSolution(candidates, &fail_cvs, candidate_values) {
                return true;
            }
            let rl = d.getRefinementLemmaFormula();
            // try to solve for the refinement lemmas only
            let ret = src.repairSolution_body(&rl, candidates, &fail_cvs, candidate_values);
            // Even if ret is true, we will exclude the skeleton as well; this
            // means that we have one chance to repair each skeleton. It is
            // possible however that we might want to repair the same skeleton
            // multiple times.
            let mut exp: Vec<Node> = Vec::new();
            let mut doExplain = true;
            for (e, ev) in enums.iter().zip(enum_values) {
                if !d.base.d_tds.isPassiveEnumerator(e) {
                    // don't exclude active (fast) enumerators
                    doExplain = false;
                    break;
                }
                d.base
                    .d_tds
                    .getExplain()
                    .getExplanationForEquality(e, ev, &mut exp, None);
            }
            if doExplain {
                Assert!(!exp.is_empty());
                let nm = d.base.base.nodeManager();
                let mut expn = if exp.len() == 1 {
                    exp[0].clone()
                } else {
                    nm.mkNode(Kind::AND, &exp)
                };
                // must guard it
                expn = nm.mkNode(
                    Kind::OR,
                    vec![parent.getConjecture().negate(), expn.negate()],
                );
                d.base.d_qim.get().addPendingLemma(
                    &expn,
                    InferenceId::QUANTIFIERS_SYGUS_REPAIR_CONST_EXCLUDE,
                    None,
                    None,
                    None,
                );
            }
            return ret;
        }
    }

    // evaluate on refinement lemmas
    let addedEvalLemmas = d.addEvalLemmas(enums, enum_values);

    // try to construct candidates
    if !this.processConstructCandidates(
        enums,
        enum_values,
        candidates,
        candidate_values,
        !addedEvalLemmas,
    ) {
        return false;
    }

    if cegisSample != CegisSampleMode::NONE && !addedEvalLemmas {
        // if we didn't add a lemma, trying sampling to add a refinement lemma
        // that immediately refutes the candidate we just constructed
        if d.sampleAddRefinementLemma(candidates, candidate_values) {
            candidate_values.clear();
            // restart (should be guaranteed to add evaluation lemmas on this
            // call)
            return this.constructCandidates(enums, enum_values, candidates, candidate_values);
        }
    }
    true
}

/// Cegis::processConstructCandidates
pub fn Cegis_processConstructCandidates<C: Cegis + ?Sized>(
    _this: &C,
    _enums: &[Node],
    enum_values: &[Node],
    _candidates: &[Node],
    candidate_values: &mut Vec<Node>,
    satisfiedRl: bool,
) -> bool {
    if satisfiedRl {
        candidate_values.extend(enum_values.iter().cloned());
        return true;
    }
    false
}

/// Cegis::registerRefinementLemma
pub fn Cegis_registerRefinementLemma<C: Cegis + ?Sized>(this: &C, _vars: &[Node], lem: &Node) {
    let d = this.Cegis_data();
    d.addRefinementLemma(lem);
    // must be closed enumerable
    if d.d_cexClosedEnum.get() && d.d_doEvalUnfold.get() {
        // Make the refinement lemma and add it to lems.
        // This lemma is guarded by the parent's conjecture, which has the
        // semantics "this conjecture has a solution", hence this lemma
        // states: if the parent conjecture has a solution, it satisfies the
        // specification for the given concrete point.
        let nm = d.base.base.nodeManager();
        let rlem = nm.mkNode(
            Kind::OR,
            vec![d.base.d_parent.get().getConjecture().negate(), lem.clone()],
        );
        d.base.d_qim.get().addPendingLemma(
            &rlem,
            InferenceId::QUANTIFIERS_SYGUS_CEGIS_REFINE,
            None,
            None,
            None,
        );
    }
}

/// Cegis::usingRepairConst
pub fn Cegis_usingRepairConst<C: Cegis + ?Sized>(_this: &C) -> bool {
    true
}

impl SygusModule for Cegis_data {
    fn SygusModule_data(&self) -> &SygusModule_data {
        &self.base
    }
    fn initialize(&self, conj: &Node, n: &Node, candidates: &[Node]) -> bool {
        Cegis_initialize(self, conj, n, candidates)
    }
    fn getTermList(&self, candidates: &[Node], enums: &mut Vec<Node>) {
        Cegis_getTermList(self, candidates, enums)
    }
    fn constructCandidates(
        &self,
        enums: &[Node],
        enum_values: &[Node],
        candidates: &[Node],
        candidate_values: &mut Vec<Node>,
    ) -> bool {
        Cegis_constructCandidates(self, enums, enum_values, candidates, candidate_values)
    }
    fn registerRefinementLemma(&self, vars: &[Node], lem: &Node) {
        Cegis_registerRefinementLemma(self, vars, lem)
    }
    fn usingRepairConst(&self) -> bool {
        Cegis_usingRepairConst(self)
    }
}

impl Cegis for Cegis_data {
    fn Cegis_data(&self) -> &Cegis_data {
        self
    }
}
