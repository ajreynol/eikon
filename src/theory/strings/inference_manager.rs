//! Port of src/theory/strings/inference_manager.{h,cpp}.
//!
//! Customized inference manager for the theory of strings.
//!
//! It derives from InferSideEffectProcess and InferenceManagerBuffered, so it
//! holds the latter's members (`base`) and implements both traits and
//! TheoryInferenceManager's (docs/porting.md, "Inheritance and virtual
//! methods"). It is made in an `Rc` that knows itself (`d_this`), which the
//! InferInfos it sends point to. The solver state, term registry, extended
//! theory and statistics, which cvc5 holds by reference, are shared or
//! `Weak`.
//!
//! `--strings-infer-as-lemmas`, `--strings-infer-sym` and
//! `--strings-rexplain-lemmas` are expert and nothing sets them, so they are
//! always false, true and true: their branches of `sendInference` and
//! `processLemma` are left out or taken unconditionally (docs/porting.md,
//! "Safe mode decides the scope"). Trace output is omitted, as in the safe
//! build.

use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::configuration::Configuration;
use crate::base::pointer::Pointer;
use crate::expr::node::{Node, TNode};
use crate::proof::proof_generator::ProofGenerator;
use crate::proof::trust_node::{TrustNode, TrustNodeKind};
use crate::smt::env::Env;
use crate::theory::ext_theory::{ExtReducedId, ExtTheory};
use crate::theory::inference_id::InferenceId;
use crate::theory::inference_manager_buffered::{
    InferenceManagerBuffered, InferenceManagerBuffered_data,
    InferenceManagerBuffered_notifyInConflict,
};
use crate::theory::lemma_property::LemmaProperty;
use crate::theory::strings::infer_info::{InferInfo, InferSideEffectProcess};
use crate::theory::strings::infer_proof_cons::InferProofCons;
use crate::theory::strings::sequences_stats::SequencesStatistics;
use crate::theory::strings::solver_state::SolverState;
use crate::theory::strings::term_registry::TermRegistry;
use crate::theory::strings::theory_strings_utils::utils;
use crate::theory::strings::word::Word;
use crate::theory::theory::Theory;
use crate::theory::theory_inference::TheoryInference;
use crate::theory::theory_inference_manager::{
    TheoryInferenceManager, TheoryInferenceManager_data,
};
use crate::theory::theory_state::TheoryState;
use crate::{Assert, Kind, Rational};

pub struct InferenceManager {
    base: InferenceManagerBuffered_data,
    d_this: Weak<InferenceManager>,
    /// Reference to the solver state of the theory of strings.
    d_state: Weak<SolverState>,
    /// Reference to the term registry of theory of strings
    d_termReg: Weak<TermRegistry>,
    /// the extended theory object for the theory of strings
    d_extt: Weak<ExtTheory>,
    /// Reference to the statistics for the theory of strings/sequences.
    d_statistics: Rc<SequencesStatistics>,
    /// Conversion from inferences to proofs for facts
    d_ipc: Option<Rc<InferProofCons>>,
    /// Conversion from inferences to proofs for lemmas and conflicts. This is
    /// separate from the above proof generator to avoid rare cases where the
    /// conclusion of a lemma is a duplicate of the conclusion of another
    /// lemma, or is a fact in the current equality engine.
    d_ipcl: Option<Rc<InferProofCons>>,
    /// Common nodes
    d_true: Node,
    d_false: Node,
    #[allow(dead_code)]
    d_zero: Node,
    #[allow(dead_code)]
    d_one: Node,
}

impl InferenceManager {
    pub fn new(
        env: &Rc<Env>,
        t: &Weak<dyn Theory>,
        s: &Weak<SolverState>,
        tr: &Weak<TermRegistry>,
        e: &Weak<ExtTheory>,
        statistics: &Rc<SequencesStatistics>,
    ) -> Rc<Self> {
        Rc::new_cyclic(|this: &Weak<InferenceManager>| {
            let state: Weak<dyn TheoryState> = s.clone();
            let base =
                InferenceManagerBuffered_data::new(env, t, &state, "theory::strings::", None);
            let eo = &base.base.base;
            let isProofEnabled = env.isTheoryProofProducing();
            let mkIpc = || {
                if isProofEnabled {
                    Some(Rc::new(InferProofCons::new(env, &eo.context())))
                } else {
                    None
                }
            };
            let d_ipc = mkIpc();
            let d_ipcl = mkIpc();
            let nm = eo.nodeManager();
            Self {
                d_this: this.clone(),
                d_state: s.clone(),
                d_termReg: tr.clone(),
                d_extt: e.clone(),
                d_statistics: statistics.clone(),
                d_ipc,
                d_ipcl,
                d_zero: nm.mkConstInt(&Rational::from(0)),
                d_one: nm.mkConstInt(&Rational::from(1)),
                d_true: nm.mkConst(&true),
                d_false: nm.mkConst(&false),
                base,
            }
        })
    }

    fn state(&self) -> Rc<SolverState> {
        self.d_state.get()
    }

    fn sim(&self) -> Weak<dyn InferSideEffectProcess> {
        self.d_this.clone()
    }

    /// send internal inferences
    ///
    /// This is called when we have inferred exp => conc, where exp is a set
    /// of equalities and disequalities that hold in the current equality
    /// engine. This method adds equalities and disequalities ~( s = t ) via
    /// sendInference such that both s and t are either constants or terms
    /// that already occur in the equality engine, and ~( s = t ) is a
    /// consequence of conc. This function can be seen as a "conservative"
    /// version of sendInference below in that it does not introduce any new
    /// non-constant terms to the state.
    ///
    /// The argument infer identifies the reason for the inference.
    /// This is used for debugging and statistics purposes.
    ///
    /// Return true if the inference is complete, in the sense that we
    /// inferred inferences that are equivalent to conc. This returns false
    /// e.g. if conc (or one of its conjuncts if it is a conjunction) was not
    /// inferred due to the criteria mentioned above.
    pub fn sendInternalInference(
        &self,
        exp: &mut Vec<Node>,
        conc: &Node,
        infer: InferenceId,
    ) -> bool {
        if conc.getKind() == Kind::AND
            || (conc.getKind() == Kind::NOT && conc[0].getKind() == Kind::OR)
        {
            let conj = if conc.getKind() == Kind::AND {
                conc.clone()
            } else {
                Node::from(&conc[0])
            };
            let pol = conc.getKind() == Kind::AND;
            let mut ret = true;
            for cc in conj.begin() {
                let cc = Node::from(cc);
                let retc =
                    self.sendInternalInference(exp, &if pol { cc } else { cc.negate() }, infer);
                ret = ret && retc;
            }
            return ret;
        }
        let state = self.state();
        let pol = conc.getKind() != Kind::NOT;
        let lit = if pol {
            conc.clone()
        } else {
            Node::from(&conc[0])
        };
        if lit.getKind() == Kind::EQUAL {
            for i in 0..2 {
                if !lit[i].isConst() && !state.hasTerm(&lit[i]) {
                    // introduces a new non-constant term, do not infer
                    return false;
                }
            }
            // does it already hold?
            if if pol {
                state.areEqual(&lit[0], &lit[1])
            } else {
                state.areDisequal(&lit[0], &lit[1])
            } {
                return true;
            }
        } else if lit.isConst() {
            if *lit.getConst::<bool>() {
                Assert!(pol);
                // trivially holds
                return true;
            }
        } else if !state.hasTerm(&lit) {
            // introduces a new non-constant term, do not infer
            return false;
        } else if state.areEqual(&lit, if pol { &self.d_true } else { &self.d_false }) {
            // already holds
            return true;
        }
        self.sendInference(exp, conc, infer, None, None);
        true
    }

    /// send inference
    ///
    /// This function should be called when exp => eq. The set exp
    /// contains literals that are explainable, i.e. those that hold in the
    /// equality engine of the theory of strings. On the other hand, the set
    /// noExplain contains nodes that are not explainable by the theory of
    /// strings. This method may call sendLemma or otherwise add a
    /// InferInfo to d_pending, indicating a fact should be asserted to the
    /// equality engine. Overall, the result of this method is one of the
    /// following:
    ///
    /// [1] (No-op) Do nothing if eq is equivalent to true,
    ///
    /// [2] (Infer) Indicate that eq should be added to the equality engine of
    /// this class with explanation exp, where exp is a set of literals that
    /// currently hold in the equality engine. We add this to the pending
    /// vector d_pending.
    ///
    /// [3] (Lemma) Indicate that the lemma
    ///   ( EXPLAIN(exp \ noExplain) ^ noExplain ) => eq
    /// should be sent on the output channel of the theory of strings, where
    /// EXPLAIN returns the explanation of the node in exp in terms of the
    /// literals asserted to the theory of strings, as computed by the
    /// equality engine. This is also added to a pending vector, d_pendingLem.
    ///
    /// [4] (Conflict) Immediately report a conflict EXPLAIN(exp) on the
    /// output channel of the theory of strings.
    ///
    /// Determining which case to apply depends on the form of eq and whether
    /// noExplain is empty. In particular, lemmas must be used whenever
    /// noExplain is non-empty, conflicts are used when noExplain is empty and
    /// eq is false.
    ///
    /// @param exp The explanation of eq.
    /// @param noExplain The subset of exp that cannot be explained by the
    /// equality engine. This may impact whether we are processing this call
    /// as a fact or as a lemma.
    /// @param eq The conclusion.
    /// @param infer Identifies the reason for inference, used for
    /// debugging. This updates the statistics about the number of inferences
    /// made of each type.
    /// @param isRev Whether this is the "reverse variant" of the inference,
    /// which is used as a hint for proof reconstruction.
    /// @param asLemma If true, then this method will send a lemma instead
    /// of a fact whenever applicable.
    /// @return true if the inference was not trivial (e.g. its conclusion did
    /// not rewrite to true).
    pub fn sendInference_noExplain(
        &self,
        exp: &[Node],
        noExplain: &[Node],
        eq: &Node,
        infer: InferenceId,
        isRev: Option<bool>,
        asLemma: Option<bool>,
    ) -> bool {
        let mut eq = eq.clone();
        if eq.isNull() {
            eq = self.d_false.clone();
        } else if self.base.base.base.rewrite(&eq) == self.d_true {
            // if trivial, return
            return false;
        }
        // wrap in infer info and send below
        let mut ii = InferInfo::new(infer);
        ii.d_idRev = isRev.unwrap_or(false);
        ii.d_conc = eq;
        ii.d_premises = exp.to_vec();
        ii.d_noExplain = noExplain.to_vec();
        self.sendInference_ii(&mut ii, asLemma);
        true
    }

    /// Same as above, but where noExplain is empty
    pub fn sendInference(
        &self,
        exp: &[Node],
        eq: &Node,
        infer: InferenceId,
        isRev: Option<bool>,
        asLemma: Option<bool>,
    ) -> bool {
        self.sendInference_noExplain(exp, &[], eq, infer, isRev, asLemma)
    }

    /// Send inference
    ///
    /// This implements the above methods for the InferInfo object. It is
    /// called by the methods above.
    ///
    /// The inference info ii should have a rewritten conclusion and should
    /// not be trivial (InferInfo::isTrivial). It is the responsibility of the
    /// caller to ensure this.
    ///
    /// If the flag asLemma is true, then this method will send a lemma
    /// instead of a fact whenever applicable.
    pub fn sendInference_ii(&self, ii: &mut InferInfo, asLemma: Option<bool>) {
        Assert!(!ii.isTrivial());
        // This inference manager will be processing the side effects of this
        // inferences if the inference manager has not been marked already.
        if ii.d_sim.is_none() {
            ii.d_sim = Some(self.sim());
        }
        // check if we should send a conflict, lemma or a fact
        if ii.isConflict() {
            self.d_statistics.d_conflictsInfer.inc();
            // process the conflict immediately
            self.processConflict(ii);
            return;
        } else if asLemma.unwrap_or(false) || !ii.isFact() {
            // eikon: --strings-infer-as-lemmas is always false (see the header)
            self.addPendingLemma_inference(Rc::new(ii.clone()));
            return;
        }
        // eikon: --strings-infer-sym is always true (see the header)
        let mut unproc: Vec<Node> = Vec::new();
        let termReg = self.d_termReg.get();
        for ac in &ii.d_premises {
            termReg.removeProxyEqs(ac, &mut unproc);
        }
        if unproc.is_empty() {
            let eqs = ii.d_conc.clone();
            // keep the same id for now, since we are transforming the form of
            // the inference, not the root reason.
            let mut iiSubsLem = InferInfo::new(ii.getId());
            iiSubsLem.d_sim = Some(self.sim());
            iiSubsLem.d_conc = eqs;
            self.addPendingLemma_inference(Rc::new(iiSubsLem));
            return;
        }
        // add to pending to be processed as a fact
        self.addPendingFact_inference(Rc::new(ii.clone()));
    }

    /// Send split
    ///
    /// This requests that ( a = b V a != b ) is sent on the output channel as
    /// a lemma. We additionally request a phase requirement for the equality
    /// a=b with polarity preq.
    ///
    /// The argument infer identifies the reason for inference, used for
    /// debugging. This updates the statistics about the number of
    /// inferences made of each type.
    ///
    /// This method returns true if the split was non-trivial, and false
    /// otherwise. A split is trivial if a=b rewrites to a constant.
    pub fn sendSplit(&self, a: &Node, b: &Node, infer: InferenceId, preq: Option<bool>) -> bool {
        let mut eq = a.eqNode(b);
        eq = self.base.base.base.rewrite(&eq);
        if eq.isConst() {
            return false;
        }
        let nm = self.base.base.base.nodeManager();
        let mut iiSplit = InferInfo::new(infer);
        iiSplit.d_sim = Some(self.sim());
        iiSplit.d_conc = nm.mkNode(Kind::OR, (&eq, &nm.mkNode(Kind::NOT, &eq)));
        self.addPendingPhaseRequirement(&eq, preq.unwrap_or(true));
        self.addPendingLemma_inference(Rc::new(iiSplit));
        true
    }

    /// Adds equality a = b to the vector exp if a and b are distinct terms.
    /// It must be the case that areEqual( a, b ) holds in this context.
    pub fn addToExplanation(&self, a: &Node, b: &Node, exp: &mut Vec<Node>) {
        if a != b {
            let (mut a, mut b) = (a.clone(), b.clone());
            // prefer having constants on the RHS, which helps proof
            // reconstruction
            if a.isConst() && !b.isConst() {
                std::mem::swap(&mut a, &mut b);
            }
            Assert!(self.state().areEqual(&a, &b));
            exp.push(a.eqNode(&b));
        }
    }

    /// Adds lit to the vector exp if it is non-null
    pub fn addToExplanation_lit(&self, lit: &Node, exp: &mut Vec<Node>) {
        if !lit.isNull() {
            Assert!(!lit.isConst());
            exp.push(lit.clone());
        }
    }

    //----------------------------constraints
    /// Mark that terms a and b are congruent in the current context. This
    /// makes a call to markCongruent in the extended theory object of the
    /// parent theory if the kind of a (and b) is owned by the extended theory.
    ///
    /// mark reduced, which indicates that the extended function n has been
    /// reduced via a lemma, and does not need to be processed.
    pub fn markInactive(&self, n: &Node, id: ExtReducedId, contextDepend: Option<bool>) {
        self.d_extt
            .get()
            .markInactive(n, id, Some(contextDepend.unwrap_or(true)));
    }

    /// Called when ii is ready to be processed as a conflict. This makes a
    /// trusted node whose generator is the underlying proof equality engine
    /// (if it exists), and sends it on the output channel.
    #[allow(clippy::needless_range_loop)]
    pub fn processConflict(&self, ii: &InferInfo) {
        Assert!(!self.state().isInConflict());
        if ii.getId() == InferenceId::STRINGS_PREFIX_CONFLICT {
            let isSuf = ii.d_idRev;
            // The shape of prefix conflicts is P1? ^ P2? ^ (= x y)?
            // where if applicable:
            //   P1 implies a prefix on string x,
            //   P2 implies a (conflicting) prefix on string y.
            // See EqcInfo::mkMergeConflict.
            let npremises = ii.d_premises.len();
            let eq = ii.d_premises[npremises - 1].clone();
            // if we included an equality, we will try to minimize its
            // explanation
            if eq.getKind() == Kind::EQUAL {
                let mut iim = InferInfo::new(InferenceId::STRINGS_PREFIX_CONFLICT_MIN);
                let mut pft: [Node; 2] = [Node::from(&eq[0]), Node::from(&eq[1])];
                for i in 0..(npremises - 1) {
                    if ii.d_premises[i].getKind() == Kind::STRING_IN_REGEXP {
                        let eindex = if ii.d_premises[i][0] == eq[0] { 0 } else { 1 };
                        Assert!(ii.d_premises[i][0] == eq[eindex]);
                        // the basis of prefix for eq[eindex] is the RE of
                        // this premise
                        pft[eindex] = Node::from(&ii.d_premises[i][1]);
                    }
                    // include it in the explanation
                    iim.d_premises.push(ii.d_premises[i].clone());
                }
                let mut pfv: [Node; 2] = [Node::null(), Node::null()];
                for i in 0..2 {
                    pfv[i] = utils::getConstantEndpoint(&TNode::from(&pft[i]), isSuf);
                }
                for i in 0..2 {
                    if pft[1 - i] == eq[1 - i] && pft[i] != eq[i] {
                        // if the other side is justified by itself and we are
                        // justified externally, we can try to minimize the
                        // explanation of this get the minimal conflicting
                        // prefix
                        let mut assumptions: Vec<TNode> = Vec::new();
                        self.explain(&TNode::from(&eq), &mut assumptions);
                        let emap = Self::getExplanationMap(&assumptions);
                        let mexp = self.mkPrefixExplainMin(
                            &Node::from(&eq[i]),
                            &pfv[i],
                            &assumptions,
                            &emap,
                            Some(isSuf),
                        );
                        // if we minimized the conflict, process it
                        if !mexp.isNull() {
                            // must flatten here
                            utils::flattenOp(Kind::AND, &mexp, &mut iim.d_premises);
                            iim.d_conc = ii.d_conc.clone();
                            self.processConflict(&iim);
                            return;
                        }
                    }
                }
            }
            // otherwise if we fail to minimize, process the original
        }
        // setup the fact to reproduce the proof in the call below
        if let Some(ipcl) = &self.d_ipcl {
            ipcl.notifyLemma(ii);
        }
        // make the trust node
        let pg: Option<Rc<dyn ProofGenerator>> =
            self.d_ipcl.clone().map(|p| p as Rc<dyn ProofGenerator>);
        let tconf = self.mkConflictExp_generator(&ii.d_premises, pg.as_ref());
        Assert!(tconf.getKind() == TrustNodeKind::CONFLICT);
        // send the trusted conflict
        self.trustedConflict(&tconf, ii.getId());
    }

    /// Returns a mapping from terms to equalities, where t -> E if E is an
    /// equality of the form (= t *) or (= * t) in assumptions.
    fn getExplanationMap(assumptions: &[TNode]) -> BTreeMap<TNode, TNode> {
        let mut emap: BTreeMap<TNode, TNode> = BTreeMap::new();
        for e in assumptions {
            if e.getKind() != Kind::EQUAL {
                // skip non-equalities, which could be included if we
                // internally concluded an equality as a fact from a
                // non-equality
                continue;
            }
            for i in 0..2 {
                emap.insert(e[i].clone(), e.clone());
            }
        }
        emap
    }

    /// Make the minimal explanation for why x has prefix (resp. suffix if
    /// isSuf) prefix, given the assumptions and the explanation map emap.
    /// Returns null if we cannot do better than assumptions.
    fn mkPrefixExplainMin(
        &self,
        x: &Node,
        prefix: &Node,
        assumptions: &[TNode],
        emap: &BTreeMap<TNode, TNode>,
        isSuf: Option<bool>,
    ) -> Node {
        let isSuf = isSuf.unwrap_or(false);
        Assert!(prefix.isConst());
        let mut minAssumptions: Vec<TNode> = Vec::new();
        // the current node(s) we are looking at
        let mut cc: Vec<TNode> = vec![TNode::from(x)];
        let mut pindex: usize = 0;
        let pchars = Word::getChars(prefix);
        let mut isConflict = false;
        while pindex < pchars.len() && !cc.is_empty() {
            let c = cc.pop().expect("non-empty");
            if c.isConst() {
                // check for conflict
                let cchars = Word::getChars(&c);
                let mut cindex: usize = 0;
                while pindex < pchars.len() && cindex < cchars.len() {
                    let pii = if isSuf {
                        (pchars.len() - 1) - pindex
                    } else {
                        pindex
                    };
                    let cii = if isSuf {
                        (cchars.len() - 1) - cindex
                    } else {
                        cindex
                    };
                    if cchars[cii] != pchars[pii] {
                        isConflict = true;
                        break;
                    }
                    pindex += 1;
                    cindex += 1;
                }
                if isConflict {
                    break;
                }
                continue;
            }
            if let Some(ceq) = emap.get(&c) {
                // do not continue if not already processed, which also avoids
                // non-termination
                if !minAssumptions.contains(ceq) {
                    Assert!(ceq.getKind() == Kind::EQUAL);
                    Assert!(ceq[0] == c || ceq[1] == c);
                    // add to explanation and look at the term it is equal to
                    minAssumptions.push(ceq.clone());
                    let oc = ceq[if ceq[0] == c { 1 } else { 0 }].clone();
                    cc.push(oc);
                    continue;
                }
            }
            // we don't know what it is equal to
            // if it is a concatenation, try to recurse into children
            if c.getKind() == Kind::STRING_CONCAT {
                let nchild = c.getNumChildren();
                for i in 0..nchild {
                    // reverse if it is a prefix
                    let ii = if isSuf { i } else { (nchild - 1) - i };
                    cc.push(c[ii].clone());
                }
                continue;
            }
            break;
        }
        if isConflict && minAssumptions.len() < assumptions.len() {
            return self.base.base.base.nodeManager().mkAnd(&minAssumptions);
        }
        Node::null()
    }
}

impl InferSideEffectProcess for InferenceManager {
    /// Called when ii is ready to be processed as a fact. This will send the
    /// fact on the output channel and register terms in the fact, if
    /// necessary.
    fn processFact(&self, ii: &InferInfo, pg: &mut Option<Rc<dyn ProofGenerator>>) {
        if let Some(ipc) = &self.d_ipc {
            // ensure the proof generator is ready to explain this fact in the
            // current SAT context
            ipc.notifyFact(ii);
            *pg = Some(ipc.clone() as Rc<dyn ProofGenerator>);
        }
        // ensure facts are for rewritten terms
        if Configuration::isAssertionBuild() {
            let atom = if ii.d_conc.getKind() == Kind::NOT {
                Node::from(&ii.d_conc[0])
            } else {
                ii.d_conc.clone()
            };
            let rr = &self.base.base.base;
            if atom.getKind() == Kind::EQUAL {
                Assert!(rr.rewrite(&atom[0]) == atom[0]);
                Assert!(rr.rewrite(&atom[1]) == atom[1]);
            } else {
                Assert!(rr.rewrite(&atom) == atom);
            }
        }
    }

    /// Called when ii is ready to be processed as a lemma. This will send
    /// the lemma on the output channel.
    fn processLemma(&self, ii: &InferInfo, p: &mut LemmaProperty) -> TrustNode {
        Assert!(!ii.isTrivial());
        Assert!(!ii.isConflict());
        // set up the explanation and no-explanation
        let mut exp: Vec<Node> = Vec::new();
        for ec in &ii.d_premises {
            utils::flattenOp(Kind::AND, ec, &mut exp);
        }
        let mut noExplain: Vec<Node> = Vec::new();
        // eikon: --strings-rexplain-lemmas is expert and always true, so the
        // no-explain literals are those provided
        for ecn in &ii.d_noExplain {
            utils::flattenOp(Kind::AND, ecn, &mut noExplain);
        }
        // ensure that the proof generator is ready to explain the final
        // conclusion of the lemma (ii.d_conc).
        if let Some(ipcl) = &self.d_ipcl {
            ipcl.notifyLemma(ii);
        }
        let pg: Option<Rc<dyn ProofGenerator>> =
            self.d_ipcl.clone().map(|p| p as Rc<dyn ProofGenerator>);
        let tlem = self.mkLemmaExp_generator(&ii.d_conc, &exp, &noExplain, pg.as_ref());

        // Process the side effects of the inference info.
        // Register the new skolems from this inference. We register them here
        // (lazily), since this is the moment when we have decided to process
        // the inference.
        let termReg = self.d_termReg.get();
        for (status, sks) in &ii.d_skolems {
            for n in sks {
                termReg.registerTermAtomic(n, *status);
            }
        }
        if ii.getId() == InferenceId::STRINGS_REDUCTION {
            *p |= LemmaProperty::NEEDS_JUSTIFY;
        }
        // send phase requirements
        for (lit, pol) in &ii.d_pendingPhase {
            let ppr = self.base.base.base.rewrite(lit);
            self.addPendingPhaseRequirement(&ppr, *pol);
        }
        tlem
    }
}

impl TheoryInferenceManager for InferenceManager {
    fn TheoryInferenceManager_data(&self) -> &TheoryInferenceManager_data {
        &self.base.base
    }

    /// InferenceManagerBuffered's override.
    fn notifyInConflict(&self) {
        InferenceManagerBuffered_notifyInConflict(self)
    }
}

impl InferenceManagerBuffered for InferenceManager {
    fn InferenceManagerBuffered_data(&self) -> &InferenceManagerBuffered_data {
        &self.base
    }
}
