//! Port of src/theory/quantifiers/instantiate.{h,cpp}.
//!
//! Utilities for instantiation.
//!
//! The quantifiers state, inference manager, registry and term registry are
//! `Weak`s; the rewriters added by addRewriter, which their modules own, are
//! `Weak`s too. The tries and lists in context-dependent maps, which cvc5
//! shares through `shared_ptr`s, are in `Rc`s. The maps that cvc5 changes in
//! non-`const` methods are in `RefCell`s.
//!
//! Left out, for an option value that safe mode never has (`--inst-max-level`
//! is expert, so it keeps its default, -1): the eligibility check and the
//! instantiation levels of the terms and lemma. Left out, as only tracing
//! reaches it: debugPrintModel. The assertions that cvc5 compiles only with
//! CVC5_ASSERTIONS are kept as `Assert!`s, which eikon compiles with its
//! `assertions` feature.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::ProofRule;
use crate::base::ostream::endl;
use crate::base::pointer::Pointer;
use crate::context::cdhashmap::CDHashMap;
use crate::context::cdlist::CDList;
use crate::context::context::Context;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm::hasSubterm_nodes;
use crate::options::base_options::OutputTag;
use crate::proof::lazy_proof::LazyCDProof;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::trust_id::TrustId;
use crate::proof::trust_node::{TrustNode, TrustNodeKind};
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::incomplete_id::IncompleteId;
use crate::theory::inference_id::{InferenceId, mkInferenceIdNode};
use crate::theory::inference_manager_buffered::InferenceManagerBuffered;
use crate::theory::lemma_property::LemmaProperty;
use crate::theory::quantifiers::inst_match_trie::{CDInstMatchTrie, InstMatchTrie};
use crate::theory::quantifiers::quant_util::QuantifiersUtil;
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_registry::QuantifiersRegistry;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::quantifiers::term_util::TermUtil;
use crate::theory::theory::Effort;
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::theory::theory_state::TheoryState;
use crate::util::resource_manager::Resource;
use crate::util::statistics_registry::StatisticsRegistry;
use crate::util::statistics_stats::IntStat;
use crate::{Assert, DebugUnhandled, stream};

/// Instantiation rewriter
///
/// This class is used for cases where instantiation lemmas can be rewritten
/// by external utilities. Examples of this include virtual term substitution
/// and nested quantifier elimination techniques.
pub trait InstantiationRewriter {
    /// Rewrite the instantiation inst of quantified formula q for terms;
    /// return the trust node corresponding to the rewrite of inst, if the
    /// instantiation was rewritten, or the null trust node otherwise.
    fn rewriteInstantiation(&self, q: &Node, terms: &[Node], inst: &Node, doVts: bool)
    -> TrustNode;
}

/// Context-dependent list of instantiations for a quantified formula
pub struct InstLemmaList {
    /// The list of instantiations
    pub d_list: CDList<Node>,
}

impl InstLemmaList {
    pub fn new(c: &Context) -> Self {
        Self {
            d_list: CDList::new(c, None, None),
        }
    }
}

/// Statistics class for instantiate
pub struct Statistics {
    pub d_instantiations: IntStat,
    pub d_inst_duplicate: IntStat,
    pub d_inst_duplicate_eq: IntStat,
    pub d_inst_duplicate_ent: IntStat,
}

impl Statistics {
    pub fn new(sr: &StatisticsRegistry) -> Self {
        Self {
            d_instantiations: sr.registerInt("Instantiate::Instantiations_Total", None),
            d_inst_duplicate: sr.registerInt("Instantiate::Duplicate_Inst", None),
            d_inst_duplicate_eq: sr.registerInt("Instantiate::Duplicate_Inst_Eq", None),
            d_inst_duplicate_ent: sr.registerInt("Instantiate::Duplicate_Inst_Entailed", None),
        }
    }
}

/// Instantiate
///
/// This class is used for generating instantiation lemmas.  It maintains an
/// instantiation trie, which is represented by a different data structure
/// depending on whether incremental solving is enabled (see d_inst_match_trie
/// and d_c_inst_match_trie).
///
/// Below, we say an instantiation lemma for q = forall x. F under
/// substitution { x -> t } is the formula:
///   ( ~forall x. F V F * { x -> t } )
/// where * is application of substitution.
///
/// Its main interface is ::addInstantiation(...), which is called by many of
/// the quantifiers modules, which enqueues instantiation lemmas in quantifiers
/// engine via calls to QuantifiersInferenceManager::addPendingLemma.
///
/// It also has utilities for constructing instantiations, and interfaces for
/// getting the results of the instantiations produced during check-sat calls.
pub struct Instantiate {
    base: EnvObj,
    /// statistics
    pub d_statistics: Statistics,
    /// Reference to the quantifiers state
    d_qstate: Weak<QuantifiersState>,
    /// Reference to the quantifiers inference manager
    d_qim: Weak<QuantifiersInferenceManager>,
    /// The quantifiers registry
    d_qreg: Weak<QuantifiersRegistry>,
    /// Reference to the term registry
    d_treg: Weak<TermRegistry>,
    /// instantiation rewriter classes
    d_instRewrite: RefCell<Vec<Weak<dyn InstantiationRewriter>>>,
    /// The instantiations we have added, for each quantified formula. This
    /// is user-context-dependent.
    d_insts: CDHashMap<Node, Option<Rc<InstLemmaList>>>,
    /// List of recorded instantiations. This is used for cases where we
    /// require recording instantiations, despite not sending them as lemmas,
    /// for the sake of user-level queries for instantiations.
    d_recordedInst: RefCell<BTreeMap<Node, Vec<Node>>>,
    /// statistics for debugging total instantiations per quantifier per round
    d_instDebugTemp: RefCell<BTreeMap<Node, u32>>,
    /// The instantiation trie, used when not using incremental solving.
    d_imt: RefCell<BTreeMap<Node, InstMatchTrie>>,
    /// The user-context-dependent instantiation trie, used when incremental
    /// solving.
    d_uimt: CDHashMap<Node, Option<Rc<CDInstMatchTrie>>>,
    /// The SAT-context-dependent instantiation trie, for local
    /// instantiations.
    d_cimt: CDHashMap<Node, Option<Rc<CDInstMatchTrie>>>,
    /// Instantiation proof
    d_pfInst: Option<Rc<CDProof>>,
    /// Whether we are using a user-context dependent trie, based on whether
    /// incremental solving is enabled.
    d_useCdInstTrie: bool,
}

impl Instantiate {
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        qim: &Weak<QuantifiersInferenceManager>,
        qr: &Weak<QuantifiersRegistry>,
        tr: &Weak<TermRegistry>,
    ) -> Self {
        let base = EnvObj::new(env);
        let d_pfInst = if env.isTheoryProofProducing() {
            let pnm = env
                .getProofNodeManager()
                .expect("proofs without a proof node manager");
            Some(Rc::new(CDProof::new(
                &pnm,
                Some(&base.userContext()),
                "Instantiate::pfInst",
                true,
            )))
        } else {
            None
        };
        // We need to use user context-dependent trie for the main
        // instantiation trie if incremental.
        let d_useCdInstTrie = base.options().borrow().base().incrementalSolving;
        Self {
            d_statistics: Statistics::new(&base.statisticsRegistry()),
            d_qstate: qs.clone(),
            d_qim: qim.clone(),
            d_qreg: qr.clone(),
            d_treg: tr.clone(),
            d_instRewrite: RefCell::new(Vec::new()),
            d_insts: CDHashMap::new(&base.userContext()),
            d_recordedInst: RefCell::new(BTreeMap::new()),
            d_instDebugTemp: RefCell::new(BTreeMap::new()),
            d_imt: RefCell::new(BTreeMap::new()),
            d_uimt: CDHashMap::new(&base.userContext()),
            d_cimt: CDHashMap::new(&base.context()),
            d_pfInst,
            d_useCdInstTrie,
            base,
        }
    }

    //--------------------------------------rewrite objects
    /// add instantiation rewriter
    pub fn addRewriter(&self, ir: &Weak<dyn InstantiationRewriter>) {
        self.d_instRewrite.borrow_mut().push(ir.clone());
    }

    /// Notify flush lemmas
    ///
    /// This is called just before the quantifiers engine flushes its lemmas
    /// to the output channel.
    pub fn notifyFlushLemmas(&self) {}
    //--------------------------------------end rewrite objects

    /// Do instantiation specified by m.
    ///
    /// This method returns true if the instantiation lemma for quantified
    /// formula q for the substitution specified by terms is successfully
    /// enqueued via a call to QuantifiersInferenceManager::addPendingLemma.
    /// @param q the quantified formula to instantiate
    /// @param terms the terms to instantiate with
    /// @param id the identifier of the instantiation lemma sent via the
    /// inference manager
    /// @param pfArg an additional node to add to the arguments of the
    /// INSTANTIATE step
    /// @param doVts whether we must apply virtual term substitution to the
    /// instantiation lemma.
    ///
    /// This call may fail if it can be determined that the instantiation is
    /// not relevant or legal in the current context. This happens if:
    /// (1) The substitution is not well-typed,
    /// (2) The substitution involves terms whose instantiation level is above
    /// the allowed limit,
    /// (3) The resulting instantiation is entailed in the current context
    /// using a fast entailment check (see TermDb::isEntailed),
    /// (4) The range of the substitution is a duplicate of that of a
    /// previously added instantiation,
    /// (5) The instantiation lemma is a duplicate of previously added lemma.
    pub fn addInstantiation(
        &self,
        q: &Node,
        terms: &mut [Node],
        id: InferenceId,
        pfArg: Option<&Node>,
        doVts: Option<bool>,
    ) -> bool {
        // do the instantiation
        let ret = self.addInstantiationInternal(q, terms, id, pfArg, doVts.unwrap_or(false));
        // process the instantiation with callbacks via term registry
        self.d_treg.get().processInstantiation(q, terms);
        // return whether the instantiation was successful
        ret
    }

    /// Same as above, but we also compute a vector failMask indicating which
    /// values in terms led to the instantiation not being added when this
    /// method returns false.  For example, if q is the formula
    ///   forall xy. x>5 => P(x,y)
    /// If terms = { 4, 0 }, then this method will return false since
    ///   4>5 => P(4,0)
    /// is entailed true based on rewriting. This method may set failMask to
    /// "10", indicating that x's value was critical, but y's value was not. In
    /// other words, all instantiations including { x -> 4 } will also lead to
    /// this method returning false.
    ///
    /// The bits of failMask are computed in a greedy fashion, in reverse order.
    /// That is, we check whether each variable is critical one at a time,
    /// starting from the end.
    ///
    /// The parameter expFull is whether try to set all bits of the fail mask
    /// to 0. If this argument is true, then we only try to set a suffix of the
    /// bits in failMask to false. The motivation for expFull=false is for
    /// callers of this method that are enumerating tuples in lexiocographic
    /// order. The number of false bits in the suffix of failMask tells the
    /// caller how many "decimal" places to increment their iterator.
    #[allow(clippy::too_many_arguments)]
    pub fn addInstantiationExpFail(
        &self,
        q: &Node,
        terms: &mut [Node],
        failMask: &mut Vec<bool>,
        id: InferenceId,
        pfArg: Option<&Node>,
        doVts: Option<bool>,
        expFull: Option<bool>,
    ) -> bool {
        let doVts = doVts.unwrap_or(false);
        if self.addInstantiation(q, terms, id, pfArg, Some(doVts)) {
            return true;
        }
        let tsize = terms.len();
        failMask.resize(tsize, true);
        if tsize == 1 {
            // will never succeed with 1 variable
            return false;
        }
        let echeck = self.d_treg.get().getEntailmentCheck();
        // set up information for below
        let vars = self
            .d_qreg
            .get()
            .d_vars
            .borrow()
            .get(q)
            .cloned()
            .unwrap_or_default();
        Assert!(tsize == vars.len());
        let mut subs: BTreeMap<TNode, TNode> = BTreeMap::new();
        for i in 0..tsize {
            subs.insert(TNode::from(&vars[i]), TNode::from(&terms[i]));
        }
        // get the instantiation body
        let idNone = InferenceId::UNKNOWN;
        let ibody =
            self.getInstantiation_vars(q, &vars, terms, Some(idNone), None, Some(doVts), None);
        let ibody = self.base.rewrite(&ibody);
        let instNoEntail = self.base.options().borrow().quantifiers().instNoEntail;
        for i in 0..tsize {
            // process consecutively in reverse order, which is important since
            // we use the fail mask for incrementing in a lexicographic order
            let ii = (tsize - 1) - i;
            // replace with the identity substitution
            let prev = std::mem::replace(&mut terms[ii], vars[ii].clone());
            subs.remove(&TNode::from(&vars[ii]));
            if subs.is_empty() {
                // will never succeed with empty substitution
                break;
            }
            // check whether we are still redundant
            let mut success = false;
            // check entailment, only if option is set
            if instNoEntail {
                success = echeck.isEntailed_subs(&q[1], &subs, false, true);
            }
            // check whether the instantiation rewrites to the same thing
            if !success {
                let ibodyc = self.getInstantiation_vars(
                    q,
                    &vars,
                    terms,
                    Some(idNone),
                    None,
                    Some(doVts),
                    None,
                );
                let ibodyc = self.base.rewrite(&ibodyc);
                success = ibodyc == ibody;
            }
            if success {
                // if we still fail, we are not critical
                failMask[ii] = false;
            } else {
                terms[ii] = prev;
                subs.insert(TNode::from(&vars[ii]), TNode::from(&terms[ii]));
                // not necessary to proceed if expFull is false
                if !expFull.unwrap_or(true) {
                    break;
                }
            }
        }
        false
    }

    /// Get instantiation representatives
    pub fn processInstantiationRep(&self, q: &Node, terms: &mut [Node]) {
        Assert!(q.getKind() == Kind::FORALL);
        Assert!(terms.len() == q[0].getNumChildren());
        let model = self.d_treg.get().getModel();
        for (i, t) in terms.iter_mut().enumerate() {
            Assert!(!t.isNull());
            // pick the best possible representative for instantiation, based
            // on past use and simplicity of term
            *t = model.getInternalRepresentative(t, q, i);
            // Note it may be a null representative here, it is then replaced
            // by an arbitrary term if necessary during addInstantiation.
        }
    }

    /// record instantiation
    ///
    /// Explicitly record that q has been instantiated with terms, with virtual
    /// term substitution if doVts is true. This is the same as
    /// addInstantiation, but does not enqueue an instantiation lemma.
    pub fn recordInstantiation(&self, q: &Node, terms: &[Node], doVts: Option<bool>) {
        // get the instantiation list, which ensures that q is marked as a
        // quantified formula we instantiated, despite only recording an
        // instantiation here
        self.getOrMkInstLemmaList(q);
        let inst = self.getInstantiation(q, terms, doVts);
        self.d_recordedInst
            .borrow_mut()
            .entry(q.clone())
            .or_default()
            .push(inst);
    }

    /// exists instantiation
    ///
    /// Returns true if and only if the instantiation already was added or
    /// recorded by this class.
    pub fn existsInstantiation(&self, q: &Node, terms: &[Node]) -> bool {
        if self.d_useCdInstTrie {
            if let Some(trie) = self.d_uimt.find(q).and_then(|it| it.get().clone()) {
                return trie.existsInstMatch(&self.base.userContext(), q, terms, None);
            }
        } else if let Some(it) = self.d_imt.borrow_mut().get_mut(q) {
            return it.existsInstMatch(q, terms, None, None);
        }
        false
    }

    //--------------------------------------general utilities
    /// get instantiation
    ///
    /// Returns the instantiation lemma for q under substitution { vars ->
    /// terms }. doVts is whether to apply virtual term substitution to its
    /// body.
    ///
    /// If provided, pf is a lazy proof for which we store a proof of the
    /// returned formula with free assumption q. This typically stores a
    /// single INSTANTIATE step concluding the instantiated body of q from q.
    #[allow(clippy::too_many_arguments)]
    pub fn getInstantiation_vars(
        &self,
        q: &Node,
        vars: &[Node],
        terms: &[Node],
        id: Option<InferenceId>,
        pfArg: Option<&Node>,
        doVts: Option<bool>,
        pf: Option<&LazyCDProof>,
    ) -> Node {
        let id = id.unwrap_or(InferenceId::UNKNOWN);
        let doVts = doVts.unwrap_or(false);
        Assert!(vars.len() == terms.len());
        Assert!(q[0].getNumChildren() == vars.len());
        // Notice that this could be optimized, but no significant performance
        // improvements were observed with alternative implementations (see
        // #1386).
        let mut body = Node::from(&q[1]).substitute_iter(vars, terms, None);

        // store the proof of the instantiated body, with (open) assumption q
        if let Some(pf) = pf {
            let nm = self.base.nodeManager();
            // Include the list of terms as an SEXPR.
            let mut pfTerms: Vec<Node> = vec![nm.mkNode(Kind::SEXPR, terms)];
            // additional arguments: if the inference id is not unknown,
            // include it, followed by the proof argument if non-null. The
            // latter is used e.g. to track which trigger caused an
            // instantiation.
            if id != InferenceId::UNKNOWN {
                pfTerms.push(mkInferenceIdNode(&nm, id));
                if let Some(pfArg) = pfArg.filter(|a| !a.isNull()) {
                    pfTerms.push(pfArg.clone());
                }
            }
            pf.addStep(
                &body,
                ProofRule::INSTANTIATE,
                std::slice::from_ref(q),
                &pfTerms,
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }

        // run rewriters to rewrite the instantiation in sequence.
        let rewriters: Vec<Weak<dyn InstantiationRewriter>> = self.d_instRewrite.borrow().clone();
        for ir in &rewriters {
            let trn = ir.get().rewriteInstantiation(q, terms, &body, doVts);
            if !trn.isNull() {
                let newBody = trn.getNode();
                // if using proofs, we store a preprocess + transformation step.
                if let Some(pf) = pf {
                    let proven = trn.getProven();
                    pf.addLazyStep_trusted(
                        &proven,
                        trn.getGenerator().as_ref(),
                        TrustId::QUANTIFIERS_INST_REWRITE,
                        true,
                        "Instantiate::getInstantiation:rewrite_inst",
                        false,
                    );
                    pf.addStep(
                        &newBody,
                        ProofRule::EQ_RESOLVE,
                        &[body.clone(), proven],
                        &[],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                }
                body = newBody;
            }
        }
        body
    }

    /// get instantiation
    ///
    /// Same as above but with vars equal to the bound variables of q.
    pub fn getInstantiation(&self, q: &Node, terms: &[Node], doVts: Option<bool>) -> Node {
        let vars = self.d_qreg.get().d_vars.borrow().get(q).cloned();
        Assert!(vars.is_some());
        let vars = vars.unwrap_or_default();
        self.getInstantiation_vars(
            q,
            &vars,
            terms,
            Some(InferenceId::UNKNOWN),
            None,
            doVts,
            None,
        )
    }
    //--------------------------------------end general utilities

    /// called at the end of each instantiation round
    pub fn notifyEndRound(&self) {
        // debug information
        if self.base.isOutputOn(OutputTag::INST) {
            let req = !self.base.options().borrow().quantifiers().printInstFull;
            let qreg = self.d_qreg.get();
            for (q, n) in self.d_instDebugTemp.borrow().iter() {
                let mut name = Node::null();
                if !qreg.getNameForQuant_out(q, &mut name, Some(req)) {
                    continue;
                }
                let out = self.base.output(OutputTag::INST);
                let out = &mut *out.borrow_mut();
                stream!(out, "(num-instantiations ", name, " ", n, ")", endl);
            }
        }
    }

    //--------------------------------------user-level interface utilities
    /// get instantiated quantified formulas
    ///
    /// Get the list of quantified formulas that were instantiated in the
    /// current user context, store them in qs.
    pub fn getInstantiatedQuantifiedFormulas(&self, qs: &mut Vec<Node>) {
        for e in &self.d_insts {
            qs.push(e.getKey().clone());
        }
    }

    /// Get instantiation term vectors for quantified formula q.
    ///
    /// This adds to tvecs the list of vectors of terms that have been used to
    /// instantiate q in the current context.
    pub fn getInstantiationTermVectors(&self, q: &Node, tvecs: &mut Vec<Vec<Node>>) {
        if self.d_useCdInstTrie {
            if let Some(trie) = self.d_uimt.find(q).and_then(|it| it.get().clone()) {
                trie.getInstantiations(q, tvecs);
            }
        } else if let Some(it) = self.d_imt.borrow().get(q) {
            it.getInstantiations(q, tvecs);
        }
    }

    /// Get instantiation term vectors
    ///
    /// Get term vectors corresponding to for all quantified formulas that
    /// have been instantiated in the current context.
    pub fn getInstantiationTermVectors_all(&self, insts: &mut BTreeMap<Node, Vec<Vec<Node>>>) {
        let qs: Vec<Node> = if self.d_useCdInstTrie {
            (&self.d_uimt)
                .into_iter()
                .map(|e| e.getKey().clone())
                .collect()
        } else {
            self.d_imt.borrow().keys().cloned().collect()
        };
        for q in qs {
            let mut v = insts.remove(&q).unwrap_or_default();
            self.getInstantiationTermVectors(&q, &mut v);
            insts.insert(q, v);
        }
    }

    /// Get instantiations for quantified formula q. If q is (forall ((x T))
    /// (P x)), this is a list of the form (P t1) ... (P tn) for ground terms
    /// ti.
    pub fn getInstantiations(&self, q: &Node, insts: &mut Vec<Node>) {
        let ill = self.getOrMkInstLemmaList(q);
        insts.extend(ill.d_list.begin().map(|n| n.clone()));
        // also include recorded instantations (for qe-partial)
        if let Some(it) = self.d_recordedInst.borrow().get(q) {
            insts.extend(it.iter().cloned());
        }
    }
    //--------------------------------------end user-level interface utilities

    /// Are proofs enabled for this object?
    pub fn isProofEnabled(&self) -> bool {
        self.base.env().isTheoryProofProducing()
    }

    /// Helper for addInstantiation. Note that addInstantiation calls this
    /// method and then calls d_treg.processInstantiation on the result.
    fn addInstantiationInternal(
        &self,
        q: &Node,
        terms: &mut [Node],
        id: InferenceId,
        pfArg: Option<&Node>,
        doVts: bool,
    ) -> bool {
        let qim = self.d_qim.get();
        let qreg = self.d_qreg.get();
        let treg = self.d_treg.get();
        // For resource-limiting (also does a time check).
        qim.safePoint(Resource::QuantifierStep);
        Assert!(!self.d_qstate.get().isInConflict());
        Assert!(q.getKind() == Kind::FORALL);
        Assert!(terms.len() == q[0].getNumChildren());
        // ensure the terms are non-null and well-typed
        for (i, t) in terms.iter_mut().enumerate() {
            if t.isNull() {
                *t = treg.getTermForType(&q[0][i].getType(None));
            }
        }
        if cfg!(feature = "assertions") {
            for (i, t) in terms.iter().enumerate() {
                let tn = q[0][i].getType(None);
                Assert!(!t.isNull());
                Assert!(t.getType(None) == tn);
                let mut bad_inst = false;
                if TermUtil::containsUninterpretedConstant(t) || t.getType(None) != tn {
                    bad_inst = true;
                } else {
                    // This checks whether the term represents a
                    // "counterexample". It is model-unsound to instantiate
                    // with such terms.
                    // Note we check this even if cegqi is false, since
                    // sygusInst also introduces terms with this attribute.
                    let icf = TermUtil::getInstConstAttr(t);
                    if !icf.isNull() {
                        let ics = qreg
                            .d_inst_constants
                            .borrow()
                            .get(q)
                            .cloned()
                            .unwrap_or_default();
                        if icf == *q || hasSubterm_nodes(t, &ics, None) {
                            bad_inst = true;
                        }
                    }
                }
                // this assertion is critical to soundness
                if bad_inst {
                    DebugUnhandled!();
                }
            }
        }
        let mut isLocal = false;
        let (instLocal, instNoEntail) = {
            let opts = self.base.options();
            let opts = opts.borrow();
            (
                opts.quantifiers().instLocal,
                opts.quantifiers().instNoEntail,
            )
        };
        if instLocal {
            // determine if it is an instantiation type that is treated as local
            isLocal = Self::isLocalInstId(id);
        }

        // Note we check for entailment before checking for term vector
        // duplication. Although checking for term vector duplication is a
        // faster check, it is included automatically with
        // recordInstantiationInternal, hence we prefer two checks instead of
        // three. In experiments, it is 1% slower or so to call
        // existsInstantiation here.
        // Alternatively, we could return an (index, trie node) in the call to
        // existsInstantiation here, where this would return the node in the
        // trie where we determined that there is definitely no duplication,
        // and then continue from that point in recordInstantiation below.
        // However, for simplicity, we do not pursue this option (as it would
        // likely only lead to very small gains).

        // check for positive entailment
        if instNoEntail {
            let ec = treg.getEntailmentCheck();
            // should check consistency of equality engine
            // (if not aborting on utility's reset)
            let mut subs: BTreeMap<TNode, TNode> = BTreeMap::new();
            for (i, t) in terms.iter().enumerate() {
                subs.insert(q[0][i].clone(), TNode::from(t));
            }
            if ec.isEntailed_subs(&q[1], &subs, false, true) {
                self.d_statistics.d_inst_duplicate_ent.inc();
                return false;
            }
        }

        // record the instantiation
        let recorded = self.recordInstantiationInternal(q, terms, isLocal);
        if !recorded {
            self.d_statistics.d_inst_duplicate_eq.inc();
            return false;
        }

        // Set up a proof if proofs are enabled. This proof stores a proof of
        // the instantiation body with q as a free assumption.
        let pfTmp: Option<LazyCDProof> = if self.isProofEnabled() {
            let pnm = self
                .base
                .env()
                .getProofNodeManager()
                .expect("proofs without a proof node manager");
            Some(LazyCDProof::new(
                &pnm,
                None,
                None,
                "Instantiate::LazyCDProof::tmp",
                true,
                true,
            ))
        } else {
            None
        };

        // construct the instantiation
        let vars = qreg.d_vars.borrow().get(q).cloned().unwrap_or_default();
        Assert!(vars.len() == terms.len());
        // get the instantiation
        let mut body = self.getInstantiation_vars(
            q,
            &vars,
            terms,
            Some(id),
            pfArg,
            Some(doVts),
            pfTmp.as_ref(),
        );
        let orig_body = body.clone();
        // now preprocess, storing the trust node for the rewrite
        let tpBody = qreg.getPreprocess().preprocess(&body, Some(true));
        if !tpBody.isNull() {
            Assert!(tpBody.getKind() == TrustNodeKind::REWRITE);
            body = tpBody.getNode();
            // do a tranformation step
            if let Some(pfTmp) = &pfTmp {
                //              ----------------- from preprocess
                // orig_body    orig_body = body
                // ------------------------------ EQ_RESOLVE
                // body
                let proven = tpBody.getProven();
                // add the transformation proof, or the trusted rule if none
                // provided
                pfTmp.addLazyStep_trusted(
                    &proven,
                    tpBody.getGenerator().as_ref(),
                    TrustId::QUANTIFIERS_PREPROCESS,
                    true,
                    "Instantiate::getInstantiation:qpreprocess",
                    false,
                );
                pfTmp.addStep(
                    &body,
                    ProofRule::EQ_RESOLVE,
                    &[orig_body, proven],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            }
        }
        // construct the lemma
        // construct the instantiation, and rewrite the lemma
        let mut lem = self.base.nodeManager().mkNode(Kind::IMPLIES, (q, &body));

        // If proofs are enabled, construct the proof, which is of the form:
        // ... free assumption q ...
        // ------------------------- from pfTmp
        // body
        // ------------------------- SCOPE
        // (=> q body)
        // -------------------------- MACRO_SR_PRED_ELIM
        // lem
        let mut hasProof = false;
        if let Some(pfTmp) = &pfTmp {
            let pnm = self
                .base
                .env()
                .getProofNodeManager()
                .expect("proofs without a proof node manager");
            // make the proof of body
            let pfn = pfTmp.getProofFor(&body);
            // make the scope proof to get (=> q body)
            let mut assumps: Vec<Node> = vec![q.clone()];
            let pfns = pnm
                .mkScope(&pfn, &mut assumps, true, false, &Node::null())
                .expect("a closed proof");
            Assert!(assumps.len() == 1 && assumps[0] == *q);
            // store in the main proof
            let pfInst = self.d_pfInst.as_ref().expect("an instantiation proof");
            pfInst.addProof(&pfns, CDPOverwrite::ASSUME_ONLY, false);
            let prevLem = lem.clone();
            lem = self.base.rewrite(&lem);
            if prevLem != lem {
                pfInst.addStep(
                    &lem,
                    ProofRule::MACRO_SR_PRED_ELIM,
                    &[prevLem],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            }
            hasProof = true;
        } else {
            lem = self.base.rewrite(&lem);
        }

        // added lemma, which checks for lemma duplication
        let p = if isLocal {
            LemmaProperty::LOCAL
        } else {
            LemmaProperty::INPROCESS
        };
        let addedLem = if hasProof {
            // use proof generator
            let pg: Option<Rc<dyn ProofGenerator>> =
                self.d_pfInst.clone().map(|p| p as Rc<dyn ProofGenerator>);
            qim.addPendingLemma(&lem, id, Some(p), pg.as_ref(), None)
        } else {
            qim.addPendingLemma(&lem, id, Some(p), None, None)
        };

        if !addedLem {
            self.d_statistics.d_inst_duplicate.inc();
            return false;
        }

        // add to list of instantiations
        let ill = self.getOrMkInstLemmaList(q);
        ill.d_list.push_back(&body);
        // add to temporary debug statistics (# inst on this round)
        *self
            .d_instDebugTemp
            .borrow_mut()
            .entry(q.clone())
            .or_insert(0) += 1;
        self.d_statistics.d_instantiations.inc();
        true
    }

    /// record instantiation, return true if it was not a duplicate
    fn recordInstantiationInternal(&self, q: &Node, terms: &[Node], isLocal: bool) -> bool {
        if isLocal {
            // if local, the return value will be based on the SAT-context
            // dependent trie.
            let trie = match self.d_cimt.find(q).and_then(|it| it.get().clone()) {
                Some(trie) => trie,
                None => {
                    let strie = Rc::new(CDInstMatchTrie::new(&self.base.context()));
                    self.d_cimt.insert(q, &Some(strie.clone()));
                    strie
                }
            };
            // Note that we do not add to the main trie. This means that this
            // instantiation won't be recorded when asked for the global list
            // of instantiations (SolverEngine::getInstantiatedQuantifiedFormulas
            // and related methods). Note that the global list of
            // instantiations is relied on e.g. for quantifier elimination, and
            // for SyGuS single invocation techniques. These applications
            // typically use CEGQI, which should never use local
            // instantiations or else the solutions for QE and sygus will be
            // incorrect.
            return trie.addInstMatch(&self.base.context(), q, terms, None, None);
        }
        if self.d_useCdInstTrie {
            let trie = match self.d_uimt.find(q).and_then(|it| it.get().clone()) {
                Some(trie) => trie,
                None => {
                    let strie = Rc::new(CDInstMatchTrie::new(&self.base.userContext()));
                    self.d_uimt.insert(q, &Some(strie.clone()));
                    strie
                }
            };
            trie.addInstMatch(&self.base.userContext(), q, terms, None, None)
        } else {
            self.d_imt
                .borrow_mut()
                .entry(q.clone())
                .or_default()
                .addInstMatch(q, terms, None, None, None)
        }
    }

    /// Is the inference id a local instantiation id?
    fn isLocalInstId(id: InferenceId) -> bool {
        matches!(
            id,
            InferenceId::QUANTIFIERS_INST_E_MATCHING
                | InferenceId::QUANTIFIERS_INST_E_MATCHING_SIMPLE
                | InferenceId::QUANTIFIERS_INST_E_MATCHING_MT
                | InferenceId::QUANTIFIERS_INST_E_MATCHING_MTL
                | InferenceId::QUANTIFIERS_INST_E_MATCHING_VAR_GEN
                | InferenceId::QUANTIFIERS_INST_E_MATCHING_RELATIONAL
                | InferenceId::QUANTIFIERS_INST_CBQI_CONFLICT
                | InferenceId::QUANTIFIERS_INST_CBQI_PROP
        )
    }

    /// Get or make the instantiation list for quantified formula q
    fn getOrMkInstLemmaList(&self, q: &Node) -> Rc<InstLemmaList> {
        if let Some(ill) = self.d_insts.find(q).and_then(|it| it.get().clone()) {
            return ill;
        }
        let ill = Rc::new(InstLemmaList::new(&self.base.userContext()));
        self.d_insts.insert(q, &Some(ill.clone()));
        ill
    }
}

impl QuantifiersUtil for Instantiate {
    fn reset(&self, _e: Effort) -> bool {
        // clear explicitly recorded instantiations
        self.d_recordedInst.borrow_mut().clear();
        self.d_instDebugTemp.borrow_mut().clear();
        true
    }

    fn registerQuantifier(&self, _q: &Node) {}

    fn identify(&self) -> String {
        "Instantiate".to_string()
    }

    /// Check incomplete.
    /// Returns false if the instantiations sent were incomplete, which can
    /// be the case if we have recorded instantiations, but did not send them
    /// as lemmas.
    fn checkComplete(&self, incId: &mut IncompleteId) -> bool {
        if !self.d_recordedInst.borrow().is_empty() {
            *incId = IncompleteId::QUANTIFIERS_RECORDED_INST;
            return false;
        }
        true
    }
}
