//! Port of src/rewriter/rewrite_db_proof_cons.{h,cpp}: the rewrite database
//! proof reconstructor.
//!
//! eikon: the notify object of the match trie (cvc5's member d_notify), which
//! holds a reference to this class, is made when it is used, by `notify()`
//! (docs/porting.md, "Conventions", the rule of `Options::d_handler`). The
//! database, which the proof manager owns, is held through a `Weak`
//! (docs/porting.md, "Mutual references"). Trace output is omitted, as in
//! the safe build.

use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::aci_norm::{getZeroElement, isACINorm, isAssoc, isAssocCommIdem};
use crate::expr::match_trie::NotifyMatch;
use crate::expr::metakind::metakind;
use crate::expr::nary_term_util::narySubstitute;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm::{hasAbstractSubterm, hasBoundVar, r#match};
use crate::expr::node_converter::NodeConverter;
use crate::expr::term_context::{TermContext, WithinPathTermContext};
use crate::proof::conv_proof_generator::{TConvCachePolicy, TConvPolicy, TConvProofGenerator};
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node_algorithm::getCongRule;
use crate::proof::proof_node_manager::ProofNodeManager;
use crate::proof::trust_id::TrustId;
use crate::rewriter::basic_rewrite_rcons::{BasicRewriteRCons, TheoryRewriteMode};
use crate::rewriter::rewrite_db::RewriteDb;
use crate::rewriter::rewrite_db_term_process::{
    IndexedOpFoldNodeConverter, RewriteDbNodeConverter,
};
use crate::rewriter::rewrite_proof_rule::RewriteProofRule;
use crate::rewriter::rewrite_proof_status::RewriteProofStatus;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::arith::arith_poly_norm::PolyNorm;
use crate::theory::evaluator::Evaluator;
use crate::theory::theory_rewriter::TheoryRewriteCtx;
use crate::util::hash::{HashMap, HashSet};
use crate::util::statistics_stats::IntStat;
use crate::{
    AlwaysAssert, Assert, CVC5_EQUAL, DebugUnhandled, Kind, ProofRewriteRule, ProofRule, Rational,
};

/// Notify class for the match trie, which is responsible for calling this
/// class to notify matches for heads of rewrite rules. It is used as a
/// callback to the match procedure in the trie maintained by this class.
struct RdpcMatchTrieNotify<'a> {
    /// Reference to the parent
    d_parent: &'a mut RewriteDbProofCons,
}

impl NotifyMatch for RdpcMatchTrieNotify<'_> {
    /// notify the parent
    fn notify(&mut self, s: Node, n: Node, vars: &mut Vec<Node>, subs: &mut Vec<Node>) -> bool {
        self.d_parent.notifyMatch(&s, &n, vars, subs)
    }
}

/// Proven info, which stores information for each equality we attempt to
/// prove, including whether we were successful and what is the maximum
/// depth we have tried if we have failed.
#[derive(Clone)]
struct ProvenInfo {
    /// The identifier of the proof rule, or fail if we failed
    d_id: RewriteProofStatus,
    /// The identifier of the DSL proof rule if d_id is DSL
    d_dslId: ProofRewriteRule,
    /// The substitution used, if successful
    d_vars: Vec<Node>,
    d_subs: Vec<Node>,
    /// The maximum depth tried for rules that have failed, where -1 indicates
    /// that the formula is unprovable at any depth.
    d_failMaxDepth: i64,
}

impl Default for ProvenInfo {
    fn default() -> Self {
        Self {
            d_id: RewriteProofStatus::FAIL,
            d_dslId: ProofRewriteRule::NONE,
            d_vars: Vec::new(),
            d_subs: Vec::new(),
            d_failMaxDepth: -1,
        }
    }
}

impl ProvenInfo {
    /// Is internal rule? these rules store children (if any) in d_vars.
    fn isInternalRule(&self) -> bool {
        self.d_id != RewriteProofStatus::DSL && self.d_id != RewriteProofStatus::THEORY_REWRITE
    }
}

/// Cached information for evaluating a term and proving its evaluation.
#[derive(Clone, Default)]
struct EvalInfo {
    /// The value of the term, or null if evaluation failed.
    d_value: Node,
    /// For bottom-up evaluation, the term with its children replaced by their
    /// values. Null if the evaluator handled the term directly.
    d_app: Node,
}

/// This class is used to reconstruct proofs of theory rewrites. It is described
/// in detail in the paper "Reconstructing Fine-Grained Proofs of Rewrites Using
/// a Domain-Specific Language", Noetzli et al FMCAD 2022.
pub struct RewriteDbProofCons {
    base: EnvObj,
    /// Basic utility for (user-independent) rewrite rule reconstruction. Handles
    /// cases that should always be reconstructed, e.g. EVALUATE, REFL,
    /// BETA_REDUCE.
    d_trrc: BasicRewriteRCons,
    /// Node converter utility
    d_rdnc: RewriteDbNodeConverter,
    /// Node converter for folding APPLY_INDEXED_SYMBOLIC, see fold below
    d_iofnc: IndexedOpFoldNodeConverter,
    /// Whether the current call to prove may involve APPLY_INDEXED_SYMBOLIC, and
    /// hence whether folding is required when constructing its proof.
    d_currFold: bool,
    /// Pointer to rewrite database
    d_db: Weak<RewriteDb>,
    /// the evaluator utility
    d_eval: Evaluator,
    /// The set of equalities we are currently proving, to avoid loops
    d_currProving: HashSet<Node>,
    /// Cache for the proven status of formulas
    d_pcache: HashMap<Node, ProvenInfo>,
    /// the evaluation cache
    d_evalCache: HashMap<Node, EvalInfo>,
    /// The true node
    d_true: Node,
    /// current target equality to prove
    d_target: Node,
    /// current recursion limit
    d_currRecLimit: i64,
    /// current step recursion limit
    d_currStepLimit: u64,
    /// Did we fail due to a resource limit in the current run?
    d_currFailResource: bool,
    /// The mode for if/when to try theory rewrites
    d_tmode: TheoryRewriteMode,
    /// current rule we are applying to fixed point
    d_currFixedPointId: ProofRewriteRule,
    /// current substitution from fixed point
    d_currFixedPointSubs: Vec<Node>,
    /// current conclusion from fixed point
    d_currFixedPointConc: Node,
    /// Total number of rewrites we were asked to prove
    d_statTotalInputs: IntStat,
    /// Total number of rewrites we tried to prove internally
    d_statTotalAttempts: IntStat,
    /// Total number of rewrites we proved successfully
    d_statTotalInputSuccess: IntStat,
}

impl RewriteDbProofCons {
    /// Fixed point limit
    // fixed point limit set to 1000
    const s_fixedPointLimit: usize = 1000;

    pub fn new(env: &Rc<Env>, db: &Rc<RewriteDb>) -> Self {
        let base = EnvObj::new(env);
        let nm = base.nodeManager();
        let d_trrc = BasicRewriteRCons::new(env);
        let d_rdnc = RewriteDbNodeConverter::new(&nm, Some(true), None, None);
        let d_iofnc = IndexedOpFoldNodeConverter::new(&nm);
        let alphaCard = base.options().borrow().strings().stringsAlphaCard;
        let d_eval = Evaluator::new(None, Some(alphaCard as u32));
        let sr = base.statisticsRegistry();
        let d_statTotalInputs = sr.registerInt("RewriteDbProofCons::totalInputs", None);
        let d_statTotalAttempts = sr.registerInt("RewriteDbProofCons::totalAttempts", None);
        let d_statTotalInputSuccess = sr.registerInt("RewriteDbProofCons::totalInputSuccess", None);
        let d_true = nm.mkConst(&true);
        Self {
            base,
            d_trrc,
            d_rdnc,
            d_iofnc,
            d_currFold: false,
            d_db: Rc::downgrade(db),
            d_eval,
            d_currProving: HashSet::default(),
            d_pcache: HashMap::default(),
            d_evalCache: HashMap::default(),
            d_true,
            d_target: Node::null(),
            d_currRecLimit: 0,
            d_currStepLimit: 0,
            d_currFailResource: false,
            // eikon: cvc5 leaves it uninitialized; proveInternal sets it
            // before it is read.
            d_tmode: TheoryRewriteMode::STANDARD,
            d_currFixedPointId: ProofRewriteRule::NONE,
            d_currFixedPointSubs: Vec::new(),
            d_currFixedPointConc: Node::null(),
            d_statTotalInputs,
            d_statTotalAttempts,
            d_statTotalInputSuccess,
        }
    }

    /// eikon: cvc5's member d_notify, made for each use since it borrows this
    /// object.
    fn notify(&mut self) -> RdpcMatchTrieNotify<'_> {
        RdpcMatchTrieNotify { d_parent: self }
    }

    fn proofNodeManager(&self) -> Rc<ProofNodeManager> {
        self.base
            .env()
            .getProofNodeManager()
            .expect("RewriteDbProofCons needs proofs")
    }

    /// Prove a = b with recursion limit recLimit and step limit stepLimit.
    /// If cdp is provided, we add a proof for this fact on it.
    ///
    /// More specifically, the strategy used by this method is:
    /// 1. Try to prove a=b via THEORY_REWRITE in context
    ///    TheoryRewriteCtx::PRE_DSL,
    /// 2. Try to prove a=b via a proof involving RARE rewrites,
    /// 3. Try to prove a'=b' via a proof involving RARE rewrites, where a' and b'
    ///    are obtained by transforming a and b via RewriteDbNodeConverter.
    /// 4. Try to prove a=b via THEORY_REWRITE in context
    ///    TheoryRewriteCtx::POST_DSL.
    /// 5. If b is not in rewritten form and a and b rewrite to the same term r,
    ///    try to prove a=r and b=r using the above steps and conclude a=b.
    ///
    /// The option --proof-granularity=dsl-rewrite-strict essentially moves step 1
    /// after step 3, that is, RARE rewrites are always preferred to
    /// THEORY_REWRITE.
    ///
    /// eikon: cdp is a reference, as its one caller (ProofPostprocessDsl)
    /// always gives one; proveEq's check that it is not null is left out.
    ///
    /// @param cdp The object to add the proof of (= a b) to.
    /// @param a The left hand side of the equality.
    /// @param b The right hand side of the equality.
    /// @param recLimit The recursion limit for this call.
    /// @param stepLimit The step limit for this call.
    /// @param tmode Determines if/when to try THEORY_REWRITE.
    /// @return true if we successfully added a proof of (= a b) to cdp
    pub fn prove(
        &mut self,
        cdp: &CDProof,
        a: &Node,
        b: &Node,
        recLimit: i64,
        stepLimit: i64,
        tmode: TheoryRewriteMode,
    ) -> bool {
        // clear the proof caches
        self.d_pcache.clear();
        // clear the evaluate cache
        self.d_evalCache.clear();
        self.d_statTotalInputs.inc();
        if self.proveInternal(cdp, a, b, recLimit, stepLimit, tmode) {
            return true;
        }
        // As a last resort, if b is not in rewritten form but a and b have the same
        // rewritten form r, we prove a = r and b = r. This handles cases where the
        // right hand side of a rewrite is not in rewritten form, e.g. an arithmetic
        // sum whose summands are ordered based on node identifiers that have since
        // changed. Note this does not recurse further since r is in rewritten form.
        let r = self.base.rewrite(b);
        if r == *b || self.base.rewrite(a) != r {
            return false;
        }
        let eqa = a.eqNode(&r);
        let eqb = b.eqNode(&r);
        if (*a != r && !self.proveInternal(cdp, a, &r, recLimit, stepLimit, tmode))
            || !self.proveInternal(cdp, b, &r, recLimit, stepLimit, tmode)
        {
            return false;
        }
        let eqbs = r.eqNode(b);
        cdp.addStep(
            &eqbs,
            ProofRule::SYMM,
            &[eqb],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        if *a != r {
            cdp.addStep(
                &a.eqNode(b),
                ProofRule::TRANS,
                &[eqa, eqbs],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        true
    }

    /// Implements steps 1-4 of prove above. Does not clear the caches of this
    /// class.
    fn proveInternal(
        &mut self,
        cdp: &CDProof,
        a: &Node,
        b: &Node,
        recLimit: i64,
        stepLimit: i64,
        tmode: TheoryRewriteMode,
    ) -> bool {
        self.d_tmode = tmode;
        let mut eq = a.eqNode(b);
        // As a heuristic, always apply CONG if we are an equality between two
        // binder terms with the same quantifier prefix or ALPHA_EQUIV if they have
        // a different prefix whose types are the same.
        if a.isClosure() {
            // Note we apply this to fixed point, which should only occur at most 2
            // times (first ALPHA_EQUIV, then CONG).
            let mut eqp;
            loop {
                eqp = self.preprocessClosureEq(cdp, &Node::from(&eq[0]), &Node::from(&eq[1]));
                if !eqp.isNull() {
                    eq = eqp.clone();
                }
                if !(!eqp.isNull() && eqp[0].isClosure()) {
                    break;
                }
            }
        }
        let mut success = false;
        // first try unconverted
        let mut eqi = Node::null();
        if self.proveEqStratified(cdp, &eq, &eq, recLimit, stepLimit, tmode) {
            success = true;
        } else {
            eqi = self.d_rdnc.convert(&eq, None);
            // if converter didn't make a difference, don't try to prove again
            if eqi != eq && self.proveEqStratified(cdp, &eq, &eqi, recLimit, stepLimit, tmode) {
                success = true;
            }
        }
        if !success {
            // Now try the "post-prove" method as a last resort. We try the unconverted
            // then the converted form of eq, if applicable.
            if self
                .d_trrc
                .postProve(cdp, &Node::from(&eq[0]), &Node::from(&eq[1]), tmode)
            {
                success = true;
            } else if eqi != eq {
                // note we run this on the folded form of eqi, which is the form of terms
                // used in proofs
                let eqif = self.fold(&eqi);
                if eqif != eq
                    && self.d_trrc.postProve(
                        cdp,
                        &Node::from(&eqif[0]),
                        &Node::from(&eqif[1]),
                        tmode,
                    )
                {
                    self.d_trrc.ensureProofForEncodeTransform(cdp, &eq, &eqif);
                    success = true;
                }
            }
        }
        success
    }

    /// Prove and store the proof of eq with internal form eqi in cdp if possible,
    /// return true if successful. Tries the basic utility and all recursion depths
    /// up to recLimit.
    ///
    /// @param cdp The object to add the proof of eq to.
    /// @param eq The equality we are trying to prove.
    /// @param eqi The internal version of the equality that may have been
    /// converted from eq using d_rdnc.
    /// @param recLimit The recursion limit for this call.
    /// @param stepLimit The step limit for this call.
    /// @param tmode Determines if/when to try THEORY_REWRITE.
    /// @return true if we successfully added a proof of (= a b) to cdp
    fn proveEqStratified(
        &mut self,
        cdp: &CDProof,
        eq: &Node,
        eqi: &Node,
        recLimit: i64,
        stepLimit: i64,
        tmode: TheoryRewriteMode,
    ) -> bool {
        // Determine whether the search below may involve indexed operators that were
        // lifted to APPLY_INDEXED_SYMBOLIC. If so, the proof we construct is for the
        // folded form of eqi, which is the form of terms used in proofs. Note that
        // lifting is the only way such terms are introduced, hence we do not have to
        // traverse eqi when it is the (unconverted) input equality. Note also that
        // this flag may additionally be set during the search below, if a RARE rule
        // that mentions an indexed operator is applied.
        self.d_currFold = (eq != eqi) && IndexedOpFoldNodeConverter::hasIndexedSymbolic(eqi);
        let mut success = false;
        // first, try the basic utility, which is run on the folded form of eqi
        let mut eqif = self.fold(eqi);
        if self
            .d_trrc
            .prove(cdp, &Node::from(&eqif[0]), &Node::from(&eqif[1]), tmode)
        {
            success = true;
        } else {
            // prove the equality
            for i in 0..=recLimit {
                if self.proveEq(cdp, eqi, i, stepLimit) {
                    success = true;
                    break;
                } else if !self.d_currFailResource {
                    // if it was not due to a resource limit, we know that we will always
                    // fail at higher recursion limit, so we abort here for the sake of
                    // performance.
                    break;
                }
            }
        }
        if success {
            // recompute, since the search above may have introduced indexed operators
            eqif = self.fold(eqi);
            // if eqi was converted, update the proof to account for this
            if *eq != eqif {
                self.d_trrc.ensureProofForEncodeTransform(cdp, eq, &eqif);
            }
            return true;
        }
        false
    }

    /// Preprocess closure equality. This is called at the beginning of prove to
    /// simplify equalities between closures. In particular we apply two possible
    /// simplifications:
    ///
    /// For (forall x P) = (forall x Q), we return P = Q, where a CONG step
    /// is added to transform this step. That is, the proof is:
    ///
    /// ```text
    /// P = Q
    /// ----------------------------- CONG
    /// (forall x. P) = (forall x. Q)
    /// ```
    ///
    /// where P = Q is left to prove.
    ///
    /// For (forall x. P) = (forall y. Q), we return
    /// (forall y. P[y/x]) = (forall y. Q). If P[y/x] is not Q, the proof is:
    ///
    /// ```text
    /// ----------------------- ALPHA_EQUIV
    /// (forall x. P) = (forall y. P[y/x])   (forall y. P[y/x]) = (forall y. Q)
    /// ----------------------------------------------------------------- TRANS
    ///  (forall x. P) = (forall y. Q)
    /// ```
    ///
    /// where (forall y. P[y/x]) = (forall y. Q) is left to prove. If P[y/x] is Q,
    /// the proof is:
    ///
    /// ```text
    /// ----------------------------- ALPHA_EQUIV
    /// (forall x. P) = (forall y. Q)
    /// ```
    ///
    /// where (forall y. Q) = (forall y. Q) is left to prove (trivially).
    ///
    /// In either case, we add a proof of (= a b) whose free assumptions are
    /// either empty (if the returned equality is reflexive), or the returned
    /// equality.
    fn preprocessClosureEq(&mut self, cdp: &CDProof, a: &Node, b: &Node) -> Node {
        // if it is a single step rewrite, do not preprocess
        let rr = self.base.env().getRewriter();
        let prid = rr.findRule(a, b, TheoryRewriteCtx::PRE_DSL);
        if prid != ProofRewriteRule::NONE {
            // a simple theory rewrite happens to solve it, do not continue
            return Node::null();
        }
        // Ensure patterns are removed by calling d_rdnc postConvert (single step),
        // which also ensures differences e.g. LAMBDA vs FUNCTION_ARRAY_CONST are
        // resolved. We do not apply convert recursively here.
        let ai = self.d_rdnc.postConvert(a);
        let bi = self.d_rdnc.postConvert(b);
        // The kinds must match.
        if ai.getKind() != bi.getKind() {
            return Node::null();
        }
        // only apply this to standard binders (those with 2 children)
        if ai.getNumChildren() != 2 || bi.getNumChildren() != 2 {
            return Node::null();
        }
        let mut eq;
        let eqConv = ai.eqNode(&bi);
        if (ai != *a || bi != *b)
            && rr.findRule(&ai, &bi, TheoryRewriteCtx::PRE_DSL) != ProofRewriteRule::NONE
        {
            // If the conversion above (e.g. removing patterns) results in an equality
            // that is solved by a simple theory rewrite, it remains to prove the
            // converted equality. For example, this is the case for variable
            // elimination on a quantified formula with patterns, where we should not
            // e.g. remove unused variables, which may be used in the pattern only.
            eq = eqConv.clone();
        } else if ai[0] == bi[0] {
            let mut cargs = Vec::new();
            let cr = getCongRule(&ai, &mut cargs);
            // remains to prove their bodies are equal
            eq = Node::from(&ai[1]).eqNode(&bi[1]);
            cdp.addStep(
                &eqConv,
                cr,
                std::slice::from_ref(&eq),
                &cargs,
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        } else if ai[0].getNumChildren() == bi[0].getNumChildren() {
            let nchild = ai[0].getNumChildren();
            let mut vars = Vec::new();
            let mut subs = Vec::new();
            let mut uvars: HashSet<Node> = HashSet::default();
            for i in 0..nchild {
                // rare corner case: don't use if duplicate variables
                if !uvars.insert(Node::from(&ai[0][i])) {
                    return Node::null();
                }
                if ai[0][i] != bi[0][i] {
                    if !CVC5_EQUAL!(ai[0][i].getType(None), bi[0][i].getType(None)) {
                        return Node::null();
                    }
                    vars.push(Node::from(&ai[0][i]));
                    subs.push(Node::from(&bi[0][i]));
                }
            }
            if vars.is_empty() {
                return Node::null();
            }
            let nm = self.base.nodeManager();
            let aeArgs = vec![
                ai.clone(),
                nm.mkNode(Kind::SEXPR, &vars),
                nm.mkNode(Kind::SEXPR, &subs),
            ];
            let pc = self.proofNodeManager().getChecker();
            let res = pc.checkDebug(ProofRule::ALPHA_EQUIV, &[], &aeArgs, &Node::null());
            if !res.isNull() {
                Assert!(res.getKind() == Kind::EQUAL);
                cdp.addStep(
                    &res,
                    ProofRule::ALPHA_EQUIV,
                    &[],
                    &aeArgs,
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                // Remains to prove that the result of applying alpha equivalence to the
                // left hand side is equal to the right hand side. This may be a
                // reflexive equality when ALPHA_EQUIV alone suffices. Note that when this
                // occurs eq is not a free assumption in cdp. Proof generation will
                // easily succeed in proving eq by REFL, but this will not be used
                // in the final proof.
                eq = Node::from(&res[1]).eqNode(&bi);
                if res != eqConv {
                    cdp.addStep(
                        &eqConv,
                        ProofRule::TRANS,
                        &[res.clone(), eq.clone()],
                        &[],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                }
            } else {
                return Node::null();
            }
        } else if ai[0].getNumChildren() > bi[0].getNumChildren() {
            // maybe unused variables on the left hand side
            let aiu = rr.rewriteViaRule(ProofRewriteRule::QUANT_UNUSED_VARS, &ai);
            if !aiu.isNull() {
                Assert!(aiu != ai);
                let eqq = ai.eqNode(&aiu);
                cdp.addTheoryRewriteStep(
                    &eqq,
                    ProofRewriteRule::QUANT_UNUSED_VARS,
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                // remains to prove the result of removing variables is equal to
                // the right hand side.
                eq = aiu.eqNode(&bi);
                cdp.addStep(
                    &eqConv,
                    ProofRule::TRANS,
                    &[eqq, eq.clone()],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                // The right hand side may also have unused variables, e.g. if it was
                // obtained by removing only some of the unused variables of the left
                // hand side, as the quantifiers rewriter does when a variable occurs
                // only in a pattern. If removing them gives the same formula, prove eq
                // by QUANT_UNUSED_VARS and symmetry.
                let biu = rr.rewriteViaRule(ProofRewriteRule::QUANT_UNUSED_VARS, &bi);
                if biu == aiu {
                    let eqqb = bi.eqNode(&biu);
                    cdp.addTheoryRewriteStep(
                        &eqqb,
                        ProofRewriteRule::QUANT_UNUSED_VARS,
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                    cdp.addStep(
                        &eq,
                        ProofRule::SYMM,
                        &[eqqb],
                        &[],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                    // nothing remains to prove
                    eq = aiu.eqNode(&aiu);
                }
            } else {
                return Node::null();
            }
        } else {
            return Node::null();
        }
        let mut transEq = Vec::new();
        if ai != *a {
            let aeq = a.eqNode(&ai);
            cdp.addStep(
                &aeq,
                ProofRule::ENCODE_EQ_INTRO,
                &[],
                std::slice::from_ref(a),
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            transEq.push(aeq);
        }
        transEq.push(eqConv);
        if bi != *b {
            let beq = b.eqNode(&bi);
            cdp.addStep(
                &beq,
                ProofRule::ENCODE_EQ_INTRO,
                &[],
                std::slice::from_ref(b),
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let beqs = bi.eqNode(b);
            cdp.addStep(
                &beqs,
                ProofRule::SYMM,
                &[beq],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            transEq.push(beqs);
        }
        if transEq.len() > 1 {
            let eqo = a.eqNode(b);
            cdp.addStep(
                &eqo,
                ProofRule::TRANS,
                &transEq,
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        eq
    }

    /// Prove and store the proof of eq with internal form eqi in cdp if possible,
    /// return true if successful. Tries a single recursion depth.
    ///
    /// @param cdp The object to add the proof of eq to.
    /// @param eqi The equality we are trying to prove.
    /// @param recLimit The recursion limit for this call.
    /// @param stepLimit The step limit for this call.
    /// @return true if we successfully added a proof of (= a b) to cdp
    fn proveEq(&mut self, cdp: &CDProof, eqi: &Node, recLimit: i64, stepLimit: i64) -> bool {
        // add one to recursion limit, since it is decremented whenever we
        // initiate the getMatches routine.
        self.d_currRecLimit = recLimit + 1;
        self.d_currStepLimit = stepLimit as u64;
        self.d_currFailResource = false;
        let mut id = RewriteProofStatus::FAIL;
        if !self.proveInternalBase(eqi, &mut id) {
            // Otherwise, we call the main prove internal method, which recurisvely
            // tries to find a matched conclusion whose conditions can be proven
            id = self.proveInternal_eqi(eqi);
        }
        // if a proof was provided, fill it in
        if id != RewriteProofStatus::FAIL {
            self.d_statTotalInputSuccess.inc();
            if !self.ensureProofInternal(cdp, eqi) {
                return false;
            }
            AlwaysAssert!(cdp.hasStep(&self.fold(eqi)), "{}", eqi.toString());
            return true;
        }
        false
    }

    /// Prove internal, which is the main entry point for proven an equality eqi.
    /// Returns the proof rule that was used to prove eqi, or
    /// RewriteProofStatus::FAIL if we failed to prove.
    ///
    /// In detail, this runs a strategy of builtin tactics and otherwise consults
    /// the rewrite rule database for the set of rewrite rules that match the
    /// left hand side of eqi.
    ///
    /// If this call is successful (i.e. the returned rule is not
    /// RewriteProofStatus::FAIL), the proven info for eqi is stored in
    /// d_pcache[eqi].
    ///
    /// Note this method depends on the current step and recursion limits
    /// d_currRecLimit/d_currStepLimit.
    fn proveInternal_eqi(&mut self, eqi: &Node) -> RewriteProofStatus {
        self.d_currProving.insert(eqi.clone());
        self.d_statTotalAttempts.inc();
        // eqi should not hold trivially and should not be cached
        // Otherwise, call the get matches routine. This will call notifyMatch below
        // for each matching rewrite rule conclusion in the database
        // decrease the recursion depth
        Assert!(eqi.getKind() == Kind::EQUAL);
        // first, try congruence if possible, which does not count towards recursion
        // limit.
        let retId = self.proveInternalViaStrategy(eqi);
        self.d_currProving.remove(eqi);
        retId
    }

    /// Prove internal via strategy, a helper method for above.
    fn proveInternalViaStrategy(&mut self, eqi: &Node) -> RewriteProofStatus {
        Assert!(eqi.getKind() == Kind::EQUAL);
        if self.proveWithRule(
            RewriteProofStatus::CONG,
            eqi,
            &[],
            &[],
            false,
            false,
            true,
            None,
        ) {
            return RewriteProofStatus::CONG;
        }
        if self.proveWithRule(
            RewriteProofStatus::CONG_EVAL,
            eqi,
            &[],
            &[],
            false,
            false,
            true,
            None,
        ) {
            return RewriteProofStatus::CONG_EVAL;
        }
        // maybe by absorb?
        if self.proveWithRule(
            RewriteProofStatus::ABSORB,
            eqi,
            &[],
            &[],
            false,
            false,
            true,
            None,
        ) {
            return RewriteProofStatus::ABSORB;
        }
        // standard normalization
        if self.proveWithRule(
            RewriteProofStatus::ACI_NORM,
            eqi,
            &[],
            &[],
            false,
            false,
            true,
            None,
        ) {
            return RewriteProofStatus::ACI_NORM;
        }
        // if arithmetic, maybe holds by arithmetic normalization?
        if self.proveWithRule(
            RewriteProofStatus::ARITH_POLY_NORM,
            eqi,
            &[],
            &[],
            false,
            false,
            true,
            None,
        ) {
            return RewriteProofStatus::ARITH_POLY_NORM;
        }
        // flattening
        if self.proveWithRule(
            RewriteProofStatus::FLATTEN,
            eqi,
            &[],
            &[],
            false,
            false,
            true,
            None,
        ) {
            return RewriteProofStatus::FLATTEN;
        }
        // Maybe holds via a THEORY_REWRITE that has been marked with
        // TheoryRewriteCtx::DSL_SUBCALL.
        if self.d_tmode == TheoryRewriteMode::STANDARD
            && self.proveWithRule(
                RewriteProofStatus::THEORY_REWRITE,
                eqi,
                &[],
                &[],
                false,
                false,
                true,
                None,
            )
        {
            return RewriteProofStatus::THEORY_REWRITE;
        }
        let prevTarget = std::mem::replace(&mut self.d_target, eqi.clone());
        let db = self.d_db.get();
        db.getMatches(&Node::from(&eqi[0]), &mut self.notify());
        self.d_target = prevTarget;
        // check if we determined the proof in the above call, which is the case
        // if we succeeded, or we are already marked as a failure at a lower depth.
        if let Some(pi) = self.d_pcache.get(eqi) {
            if pi.d_id != RewriteProofStatus::FAIL || pi.d_failMaxDepth == -1 {
                return pi.d_id;
            } else if self.d_currRecLimit <= pi.d_failMaxDepth {
                self.d_currFailResource = true;
                return pi.d_id;
            }
        }
        // if target is (= (= t1 t2) true), maybe try showing (= t1 t2); otherwise
        // try showing (= target true)
        let eqTrueId = if eqi[1] == *self.d_true {
            RewriteProofStatus::TRUE_INTRO
        } else {
            RewriteProofStatus::TRUE_ELIM
        };
        if self.proveWithRule(eqTrueId, eqi, &[], &[], false, false, true, None) {
            return eqTrueId;
        }
        // store failure, and its maximum depth
        let pi = self.d_pcache.entry(eqi.clone()).or_default();
        pi.d_id = RewriteProofStatus::FAIL;
        pi.d_failMaxDepth = self.d_currRecLimit;
        RewriteProofStatus::FAIL
    }

    /// A notification that s is equal to n * { vars -> subs }. In this context,
    /// s is the current left hand side of a term we are trying to prove and n is
    /// the head of a rewrite rule.
    ///
    /// This method attempts to prove the current equality
    ///
    /// This function should return false if we do not wish to be notified of
    /// further matches, e.g. if we successfully show a rewrite rule suffices to
    /// prove the current equality d_target.
    fn notifyMatch(&mut self, s: &Node, n: &Node, vars: &mut [Node], subs: &mut [Node]) -> bool {
        // if we reach our step limit, do not continue trying
        Assert!(self.d_target.getKind() == Kind::EQUAL);
        Assert!(s.getType(None).isComparableTo(&n.getType(None)));
        Assert!(vars.len() == subs.len());
        if self.d_currFixedPointId != ProofRewriteRule::NONE {
            let db = self.d_db.get();
            let rpr = db.getRule(self.d_currFixedPointId);
            // get the conclusion
            let mut target = rpr.getConclusion(Some(true));
            // apply substitution, which may notice vars may be out of order wrt rule
            // var list
            target = narySubstitute(&target, vars, subs);
            // it may be impossible to construct the conclusion due to null terminators
            // for approximate types, return false in this case
            if target.isNull() {
                // note that we return false here, indicating that we don't want any
                // more matches, since we have failed for the current fixed point rule.
                return false;
            }
            // We now prove with the given rule. this should only fail if there are
            // conditions on the rule which fail. Notice we never allow recursion here.
            // We also don't permit inflection matching (which regardless should not
            // apply).
            if self.proveWithRule(
                RewriteProofStatus::DSL,
                &target,
                vars,
                subs,
                false,
                false,
                false,
                Some(self.d_currFixedPointId),
            ) {
                // successfully proved, store in temporary variable
                self.d_currFixedPointConc = target;
                self.d_currFixedPointSubs = subs.to_vec();
            }
            // regardless, no further matches, due to semantics of fixed point which
            // limits to first match
            return false;
        }
        Assert!(self.d_target[0] == **s);
        let recurse = self.d_currRecLimit > 0;
        // get the rule identifiers for the conclusion
        let db = self.d_db.get();
        let ids = db.getRuleIdsForHead(n);
        Assert!(!ids.is_empty());
        // eikon: cvc5 passes d_target itself, which proveWithRule's recursive
        // calls change and restore before it reads target again.
        let target = self.d_target.clone();
        // check each rule instance, succeed if one proves
        for &id in ids {
            // try to prove target with the current rule, using inflection matching
            // and fixed point semantics
            if self.proveWithRule(
                RewriteProofStatus::DSL,
                &target,
                vars,
                subs,
                true,
                true,
                recurse,
                Some(id),
            ) {
                // if successful, we do not want to be notified of further matches
                // and return false here.
                return false;
            }
            // notice that we do not cache a failure here since we only know that the
            // current rule was not able to prove the current target
        }
        // want to keep getting notify calls
        true
    }

    /// Prove with rule, which attempts to prove the equality target using the
    /// DSL proof rule id, which may be a builtin rule or a user-provided rule.
    ///
    /// @param id The rule to consider, which may be a DSL rule given by r if DSL.
    /// @param target The equality to prove
    /// @param vars The variables (arguments) of the proof rule
    /// @param subs The substitution (instantiated arguments) of the proof rule
    /// @param doInflectMatch If true, then if we are trying to prove (= t s)
    /// and the given rule proves (= t r), then we recursively try to prove
    /// (= r s).
    /// @param doFixedPoint If true, we consider the current rule applied to fixed
    /// point
    /// @param doRecurse Whether we should attempt to prove the rule when premises
    /// are required, by making a recursive call to proveInternal.
    /// @param r The DSL rule to consider if id is DSL.
    #[allow(clippy::too_many_arguments)]
    fn proveWithRule(
        &mut self,
        id: RewriteProofStatus,
        target: &Node,
        vars: &[Node],
        subs: &[Node],
        doInflectMatch: bool,
        doFixedPoint: bool,
        doRecurse: bool,
        r: Option<ProofRewriteRule>,
    ) -> bool {
        let r = r.unwrap_or(ProofRewriteRule::NONE);
        Assert!(
            !target.isNull() && target.getKind() == Kind::EQUAL,
            "Unknown {} with rule {} {}",
            target.toString(),
            id,
            r
        );
        let mut vcs: Vec<Node> = Vec::new();
        // the implied substitution if we have a rule with free variables on RHS
        let mut impliedVs: Vec<Node> = Vec::new();
        let mut impliedSs: Vec<Node> = Vec::new();
        let mut transEq = Node::null();
        let mut pic = ProvenInfo::default();
        // whether we require decrementing the recursion limit to apply this rule
        let mut decRecLimit = true;
        if id == RewriteProofStatus::CONG {
            let nchild = target[0].getNumChildren();
            if nchild == 0
                || nchild != target[1].getNumChildren()
                || target[0].getOperator() != target[1].getOperator()
            {
                // cannot show congruence between different operators
                return false;
            }
            pic.d_id = id;
            for i in 0..nchild {
                // for closures, their first argument (the bound variable list) must be
                // equivalent, and should not be given as a child proof.
                if i == 0 && target[0].isClosure() {
                    if target[0][0] != target[1][0] {
                        return false;
                    }
                    continue;
                }
                if !target[0][i]
                    .getType(None)
                    .isComparableTo(&target[1][i].getType(None))
                {
                    // type error on children (required for certain polymorphic operators)
                    return false;
                }
                let eq = Node::from(&target[0][i]).eqNode(&target[1][i]);
                vcs.push(eq.clone());
                pic.d_vars.push(eq);
            }
            // congruence (f(a) = f(b)) <= (a = b) is treated as a "propagation", i.e.
            // it does not require decrementing the recursion limit, as a heuristic.
            decRecLimit = false;
        } else if id == RewriteProofStatus::CONG_EVAL {
            let nchild = target[0].getNumChildren();
            // evaluate the right hand side
            let r2 = self.doEvaluate(&Node::from(&target[1]));
            if nchild == 0 || r2.isNull() {
                return false;
            }
            let rr1 = self.rewriteConcrete(&Node::from(&target[0]));
            if rr1 != r2 {
                return false;
            }
            pic.d_id = id;
            // if all children rewrite to a constant, try proving equalities
            // on those children
            let mut rchildren = Vec::new();
            for i in 0..nchild {
                let rr = self.rewriteConcrete(&Node::from(&target[0][i]));
                if !rr.isConst() {
                    return false;
                }
                let eq = Node::from(&target[0][i]).eqNode(&rr);
                vcs.push(eq.clone());
                pic.d_vars.push(eq);
                rchildren.push(rr);
            }
            // must check if it truly evaluates. This can fail if the evaluator does
            // not support constant folding for the operator in question, which is the
            // case e.g. for operators that return regular expressions, datatypes,
            // sequences, sets.
            if target[0].getMetaKind() == metakind::PARAMETERIZED {
                rchildren.insert(0, target[0].getOperator());
            }
            let nm = self.base.nodeManager();
            let tappc = nm.mkNode(target[0].getKind(), &rchildren);
            if self.doEvaluate(&tappc) != r2 {
                return false;
            }
        } else if id == RewriteProofStatus::TRUE_ELIM {
            if target[1] == *self.d_true {
                // don't do for equals true, avoids unbounded recursion
                return false;
            }
            pic.d_id = id;
            let eq = target.eqNode(&self.d_true);
            vcs.push(eq.clone());
            pic.d_vars.push(eq);
        } else if id == RewriteProofStatus::TRUE_INTRO {
            if target[1] != *self.d_true || target[0].getKind() != Kind::EQUAL {
                // only works for (= (= t1 t2) true)
                return false;
            }
            pic.d_id = id;
            let eq = Node::from(&target[0]);
            vcs.push(eq.clone());
            pic.d_vars.push(eq);
            // also treated as a "propagation" heuristic
            decRecLimit = false;
        } else if id == RewriteProofStatus::ABSORB {
            let zero = getZeroElement(
                &self.base.nodeManager(),
                target[0].getKind(),
                &target[0].getType(None),
            );
            if zero != target[1] {
                return false;
            }
            if !Node::from(&target[0]).isAbsorb(&Node::from(&target[1])) {
                return false;
            }
            pic.d_id = id;
        } else if id == RewriteProofStatus::ACI_NORM {
            if !isACINorm(&Node::from(&target[0]), &Node::from(&target[1])) {
                return false;
            }
            pic.d_id = id;
        } else if id == RewriteProofStatus::ARITH_POLY_NORM {
            if target[0].getType(None).isBoolean() {
                let mut rx = Rational::default();
                let mut ry = Rational::default();
                if !PolyNorm::isArithPolyNormRel(&target[0], &target[1], &mut rx, &mut ry) {
                    return false;
                }
                let premise =
                    PolyNorm::getArithPolyNormRelPremise(&target[0], &target[1], &rx, &ry);
                let ppremise = ProvenInfo {
                    d_id: id,
                    ..ProvenInfo::default()
                };
                self.d_pcache.insert(premise.clone(), ppremise);
                pic.d_id = id;
                pic.d_vars.push(premise);
            } else {
                if !PolyNorm::isArithPolyNorm(&target[0], &target[1]) {
                    return false;
                }
                pic.d_id = id;
            }
        } else if id == RewriteProofStatus::FLATTEN {
            let an = self.doFlatten(&Node::from(&target[0]));
            if an == target[0] {
                return false;
            }
            if an != target[1] {
                transEq = an.eqNode(&target[1]);
                vcs.push(transEq.clone());
            }
            pic.d_id = id;
        } else if id == RewriteProofStatus::THEORY_REWRITE {
            let prid = self.base.env().getRewriter().findRule(
                &Node::from(&target[0]),
                &Node::from(&target[1]),
                TheoryRewriteCtx::DSL_SUBCALL,
            );
            if prid == ProofRewriteRule::NONE {
                return false;
            }
            pic.d_id = id;
            pic.d_dslId = prid;
        } else {
            Assert!(id == RewriteProofStatus::DSL);
            let db = self.d_db.get();
            let rpr = db.getRule(r);
            // If this rule mentions an indexed operator, its instances must be folded
            // when we construct the proof below, even if the current target does not
            // itself contain one, since the rule may introduce one.
            self.d_currFold = self.d_currFold || rpr.hasIndexedOperator();
            // does it conclusion match what we are trying to show?
            let conc = rpr.getConclusion(None);
            Assert!(conc.getKind() == Kind::EQUAL && target.getKind() == Kind::EQUAL);
            // get rule conclusion, which may incorporate fixed point semantics when
            // doFixedPoint is true. This stores the rule for the conclusion in pic,
            // which is either r or RewriteProofStatus::TRANS.
            let mut stgt = self.getRuleConclusion(rpr, vars, subs, &mut pic, Some(doFixedPoint));
            // check if conclusion is null
            if stgt.isNull() {
                // this is likely due to not finding a null terminator for a gradual
                // type term
                return false;
            }
            if hasBoundVar(&stgt) {
                rpr.getConditionalDefinitions(vars, subs, &mut impliedVs, &mut impliedSs);
                if !impliedVs.is_empty() {
                    // evaluate them
                    for s in impliedSs.iter_mut() {
                        *s = self.base.evaluate(s, &[], &[], true);
                    }
                    stgt = narySubstitute(&stgt, &impliedVs, &impliedSs);
                }
            }
            // inflection substitution, used if conclusion does not exactly match
            if stgt != target[1] {
                if !doInflectMatch {
                    return false;
                }
                // The conclusion term may actually change type. Note that we must rewrite
                // the terms, since they may involve operators with abstract type that
                // evaluate to terms with concrete types.
                if !self
                    .rewriteConcrete(&stgt)
                    .getType(None)
                    .isComparableTo(&self.rewriteConcrete(&Node::from(&target[1])).getType(None))
                {
                    return false;
                }
                // the missing transitivity link is a subgoal to prove
                transEq = stgt.eqNode(&target[1]);
            }
            // do its conditions hold?
            // Get the conditions, substituted { vars -> subs } and with side conditions
            // evaluated.
            if !impliedVs.is_empty() {
                let mut vsall = vars.to_vec();
                let mut subsall = subs.to_vec();
                vsall.extend(impliedVs.iter().cloned());
                subsall.extend(impliedSs.iter().cloned());
                if !rpr.getObligations(&vsall, &subsall, &mut vcs) {
                    // cannot get conditions, likely due to failed side condition
                    return false;
                }
            } else if !rpr.getObligations(vars, subs, &mut vcs) {
                // cannot get conditions, likely due to failed side condition
                return false;
            }
            // Prove transitive equality last. We choose this order since the
            // transitive equality is expected to be the hardest to prove. Also, the
            // conditions may guard instances where the RHS is not well typed (e.g.
            // bv-eq-extract-elim1,2,3).
            if !transEq.isNull() {
                vcs.push(transEq.clone());
            }
        }
        // First, check which premises are non-trivial, and if there is a trivial
        // failure. Those that are non-trivial are added to condToProve.
        let mut condToProve = Vec::new();
        for cond in &vcs {
            Assert!(cond.getKind() == Kind::EQUAL);
            // substitute to get the condition-to-prove
            let mut cid = RewriteProofStatus::FAIL;
            // check whether condition is already known to hold or not hold
            if self.proveInternalBase(cond, &mut cid) {
                if cid == RewriteProofStatus::FAIL {
                    // does not hold, we fail
                    return false;
                }
                // already holds, continue
                continue;
            }
            if !doRecurse || (decRecLimit && self.d_currRecLimit == 0) {
                self.d_currFailResource = true;
                // we can't apply recursion, return false
                return false;
            }
            // save, to check below
            condToProve.push(cond.clone());
        }
        // if we have any sub-conditions to prove, we require decrementing the
        // recursion limit
        if !condToProve.is_empty() {
            // we could only add condToProve if d_currRecLimit>0 above.
            Assert!(!decRecLimit || self.d_currRecLimit > 0);
            if decRecLimit {
                self.d_currRecLimit -= 1;
                // eikon: as in cvc5, the recursion limit is not restored when
                // the step limit is reached here.
                if self.d_currStepLimit == 0 {
                    self.d_currFailResource = true;
                    return false;
                }
                self.d_currStepLimit -= 1;
            }
            let mut recSuccess = true;
            // if no trivial failures, go back and try to recursively prove
            for cond in &condToProve {
                // recursively check if the condition holds
                let cid = self.proveInternal_eqi(cond);
                if cid == RewriteProofStatus::FAIL {
                    // print reason for failure
                    recSuccess = false;
                    break;
                }
            }
            if decRecLimit {
                self.d_currRecLimit += 1;
            }
            if !recSuccess {
                return false;
            }
        }
        // successfully found instance of rule
        // cache the success
        let mut piKey = target.clone();
        if !transEq.isNull() {
            let transEqStart = Node::from(&target[0]).eqNode(&transEq[0]);
            // proves both
            let pi = self.d_pcache.entry(target.clone()).or_default();
            pi.d_id = RewriteProofStatus::TRANS;
            pi.d_vars.clear();
            pi.d_vars.push(transEqStart.clone());
            pi.d_vars.push(transEq.clone());
            // we also prove the original
            piKey = transEqStart;
        }
        let pi = self.d_pcache.entry(piKey).or_default();
        pi.d_id = pic.d_id;
        pi.d_dslId = pic.d_dslId;
        if pic.isInternalRule() {
            pi.d_vars = pic.d_vars;
        } else {
            pi.d_vars = vars.to_vec();
            pi.d_subs = subs.to_vec();
            if !impliedVs.is_empty() {
                pi.d_vars.extend(impliedVs);
                pi.d_subs.extend(impliedSs);
            }
        }
        // success
        true
    }

    /// Prove internal base eqi via DSL rule id.
    ///
    /// The purpose of this method is to prove or disprove eqi without using
    /// recursion. If so, we store the rule used for eqi in its proven info
    /// (d_pcache[eqi]). Notice that this method returns true if eqi is
    /// proven or *disproven*, where in the latter case proven info has d_id
    /// RewriteProofStatus::FAIL.
    fn proveInternalBase(&mut self, eqi: &Node, idb: &mut RewriteProofStatus) -> bool {
        Assert!(eqi.getKind() == Kind::EQUAL);
        // if we are currently trying to prove this, fail
        if self.d_currProving.contains(eqi) {
            *idb = RewriteProofStatus::FAIL;
            return true;
        }
        // already cached?
        if let Some(pi) = self.d_pcache.get(eqi) {
            if pi.d_id != RewriteProofStatus::FAIL {
                // proof exists, return
                *idb = pi.d_id;
                return true;
            }
            if pi.d_failMaxDepth == -1 {
                *idb = pi.d_id;
                return true;
            }
            if self.d_currRecLimit <= pi.d_failMaxDepth {
                *idb = pi.d_id;
                return true;
            }
            // Will not succeed below, since we know we've already tried. Hence, we
            // are in a situation where we have yet to succeed to prove eqi for some
            // depth, but we are currently trying at a higher maximum depth.
            return false;
        }
        // reflexivity, applied potentially to non-Booleans
        if eqi[0] == eqi[1] {
            let pi = self.d_pcache.entry(eqi.clone()).or_default();
            *idb = RewriteProofStatus::REFL;
            pi.d_id = *idb;
            return true;
        }
        // non-well-typed equalities cannot be proven
        // also, variables cannot be rewritten
        if eqi.getTypeOrNull(None).isNull()
            || (eqi[0].isVar() && !eqi[0].getTypeOrNull(None).isBoolean())
        {
            let pi = self.d_pcache.entry(eqi.clone()).or_default();
            *idb = RewriteProofStatus::FAIL;
            pi.d_failMaxDepth = -1;
            pi.d_id = *idb;
            return true;
        }
        // evaluate the two sides of the equality, without help of the rewriter
        let mut ev: [Node; 2] = [Node::null(), Node::null()];
        let mut evalSuccess = true;
        for i in 0..2 {
            ev[i] = self.doEvaluate(&Node::from(&eqi[i]));
            if ev[i].isNull() {
                // does not evaluate
                // If it rewrites to false, then it is obviously infeasible. Notice that
                // rewriting is more expensive than evaluation, so we do it as a second
                // resort.
                let lhs = if i == 1 {
                    ev[0].clone()
                } else {
                    Node::from(&eqi[0])
                };
                let eq = lhs.eqNode(&eqi[1]);

                if eq.getTypeOrNull(None).isNull() {
                    let pi = self.d_pcache.entry(eqi.clone()).or_default();
                    *idb = RewriteProofStatus::FAIL;
                    pi.d_failMaxDepth = -1;
                    pi.d_id = *idb;
                    return true;
                }
                let eqr = self.rewriteConcrete(&eq);
                // definitely not true
                if eqr.isConst() && !*eqr.getConst::<bool>() {
                    let pi = self.d_pcache.entry(eqi.clone()).or_default();
                    *idb = RewriteProofStatus::FAIL;
                    pi.d_failMaxDepth = -1;
                    pi.d_id = *idb;
                    return true;
                }
                // NOTE: if eqr does not rewrite to true, it still could be true, hence
                // we fail
                evalSuccess = false;
                break;
            }
        }
        if evalSuccess {
            let pi = self.d_pcache.entry(eqi.clone()).or_default();
            // we can evaluate both sides, check to see if the values are the same
            if ev[0] == ev[1] {
                *idb = RewriteProofStatus::EVAL;
            } else {
                *idb = RewriteProofStatus::FAIL;
                // failure relies on nothing, depth is 0
                pi.d_failMaxDepth = -1;
            }
            // cache it
            pi.d_id = *idb;
            return true;
        }
        // A constant cannot be rewritten. An exception is arithmetic equalities
        // that are valid, e.g. (= 0 (- (str.len x) (str.len x))), which may arise as
        // the defining condition of a variable in a conditional rewrite rule, and
        // which can be shown e.g. by arithmetic normalization.
        if eqi[0].isConst()
            && (!eqi[0].getType(None).isRealOrInt() || self.rewriteConcrete(eqi) != self.d_true)
        {
            let pi = self.d_pcache.entry(eqi.clone()).or_default();
            *idb = RewriteProofStatus::FAIL;
            pi.d_failMaxDepth = -1;
            pi.d_id = *idb;
            return true;
        }
        // otherwise, we fail to either prove or disprove the equality
        false
    }

    /// Ensure proof for proven fact exists in cdp. This method is called on
    /// equalities eqi after they have been successfully proven by this class.
    /// Based on the information in proven infos, it constructs the formal
    /// proof of eqi, which may involve recursing to premises of rules that
    /// prove eqi. For details, see IV.B of Noetzli et al FMCAD 2022.
    ///
    /// @param cdp The proof to add the proof of eqi to
    /// @param eqi The proven equality
    fn ensureProofInternal(&mut self, cdp: &CDProof, eqi: &Node) -> bool {
        // Note that the equalities we traverse below (and which are the keys of
        // d_pcache) are in the representation used by the internal search, where
        // indexed operators may have been lifted to APPLY_INDEXED_SYMBOLIC. The
        // proof we construct is for their folded form, hence every conclusion and
        // premise passed to cdp below is wrapped in a call to fold. Note that fold
        // is the identity (and does no traversal at all) unless the current call
        // involves indexed operators, which is the common case.
        // note we could use single internal cdp to improve subproof sharing
        let nm = self.base.nodeManager();
        let mut visited: HashMap<TNode, bool> = HashMap::default();
        let mut premises: HashMap<TNode, Vec<Node>> = HashMap::default();
        let mut pfArgs: HashMap<TNode, Vec<Node>> = HashMap::default();
        let mut visit: Vec<TNode> = vec![TNode::from(eqi)];
        while let Some(cur) = visit.pop() {
            let prev = visited.get(&cur).copied();
            if prev.is_none() {
                visited.insert(cur.clone(), false);
            }
            // eikon: a copy, as this loop calls methods of this object while it
            // reads it; nothing here changes d_pcache.
            let pcur = self
                .d_pcache
                .get(&cur)
                .cloned()
                .expect("a proven equality has a proven info");
            Assert!(cur.getKind() == Kind::EQUAL);
            if prev.is_none() {
                visit.push(cur.clone());
                // may already have a proof rule from a previous call
                if cdp.hasStep(&self.fold(&Node::from(&cur))) {
                    visited.insert(cur.clone(), true);
                } else {
                    Assert!(pcur.d_id != RewriteProofStatus::FAIL);
                    if pcur.d_id == RewriteProofStatus::REFL {
                        visited.insert(cur.clone(), true);
                        // trivial proof
                        Assert!(cur[0] == cur[1]);
                        let fcur = self.fold(&Node::from(&cur));
                        cdp.addStep(
                            &fcur,
                            ProofRule::REFL,
                            &[],
                            &[Node::from(&fcur[0])],
                            false,
                            CDPOverwrite::ASSUME_ONLY,
                        );
                    } else if pcur.d_id == RewriteProofStatus::EVAL {
                        visited.insert(cur.clone(), true);
                        // NOTE: this could just evaluate the equality itself
                        Assert!(cur.getKind() == Kind::EQUAL);
                        let fcur = self.fold(&Node::from(&cur));
                        let mut transc = Vec::new();
                        for i in 0..2 {
                            let fcuri = Node::from(&fcur[i]);
                            let curv = self.doEvaluate(&fcuri);
                            if curv == fcuri {
                                continue;
                            }
                            // trivial evaluation
                            if !self.ensureProofEvaluate(cdp, &fcuri) {
                                return false;
                            }
                            let eq = fcuri.eqNode(&curv);
                            // flip orientation for second child
                            transc.push(if i == 1 { curv.eqNode(&fcuri) } else { eq });
                        }
                        if transc.len() == 2 {
                            // do transitivity if both sides evaluate
                            cdp.addStep(
                                &fcur,
                                ProofRule::TRANS,
                                &transc,
                                &[],
                                false,
                                CDPOverwrite::ASSUME_ONLY,
                            );
                        }
                    } else {
                        let ps = premises.entry(cur.clone()).or_default();
                        let pfac = pfArgs.entry(cur.clone()).or_default();
                        if pcur.isInternalRule() {
                            // premises are the steps, stored in d_vars
                            ps.extend(pcur.d_vars.iter().cloned());
                        } else {
                            Assert!(cur.getKind() == Kind::EQUAL);
                            Assert!(pcur.d_dslId != ProofRewriteRule::NONE);
                            // add the DSL proof rule we used
                            pfac.push(nm.mkConstInt(&Rational::from(pcur.d_dslId as u32)));
                            if pcur.d_id == RewriteProofStatus::DSL {
                                let db = self.d_db.get();
                                let rpr = db.getRule(pcur.d_dslId);
                                // compute premises based on the used substitution
                                // build the substitution context
                                let vs = rpr.getVarList();
                                Assert!(pcur.d_vars.len() == vs.len());
                                let mut rsubs = Vec::new();
                                // must order the variables to match order of rewrite rule
                                for v in vs {
                                    let d = pcur
                                        .d_vars
                                        .iter()
                                        .position(|x| x == v)
                                        .unwrap_or(pcur.d_vars.len());
                                    Assert!(d < pcur.d_subs.len());
                                    rsubs.push(pcur.d_subs[d].clone());
                                }
                                // Get the conditions, store into premises of cur. Note these
                                // are kept in their unfolded form, since they are the keys of
                                // d_pcache; they are folded when passed to cdp below.
                                if !rpr.getObligations(vs, &rsubs, ps) {
                                    DebugUnhandled!("failed a side condition?");
                                    return false;
                                }
                                // the arguments of the proof step are the folded substitution
                                let frsubs = self.fold_nodes(&rsubs);
                                pfac.extend(frsubs);
                            } else {
                                Assert!(pcur.d_id == RewriteProofStatus::THEORY_REWRITE);
                                pfac.push(self.fold(&Node::from(&cur)));
                            }
                        }
                        // recurse on premises
                        visit.extend(ps.iter().map(TNode::from));
                    }
                }
            } else if prev == Some(false) {
                // Now, add the proof rule. We do this after its children proofs already
                // exist.
                visited.insert(cur.clone(), true);
                Assert!(premises.contains_key(&cur));
                let ps = premises.entry(cur.clone()).or_default();
                // get the conclusion
                let mut status = pcur.d_id;
                if status == RewriteProofStatus::FLATTEN {
                    let ck = cur[0].getKind();
                    status = if ck == Kind::ADD || ck == Kind::NONLINEAR_MULT {
                        RewriteProofStatus::ARITH_POLY_NORM
                    } else {
                        RewriteProofStatus::ACI_NORM
                    };
                }
                if status == RewriteProofStatus::TRANS {
                    let conc = self.fold(&Node::from(&ps[0][0]).eqNode(&ps[ps.len() - 1][1]));
                    cdp.addStep(
                        &conc,
                        ProofRule::TRANS,
                        &self.fold_nodes(ps),
                        &[],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                } else if status == RewriteProofStatus::CONG {
                    let fcur = self.fold(&Node::from(&cur));
                    let mut fps = self.fold_nodes(ps);
                    Self::getCongPremises(&Node::from(&cur[0]), &Node::from(&fcur[0]), &mut fps);
                    // get the appropriate CONG rule
                    let mut cargs = Vec::new();
                    let cr = getCongRule(&Node::from(&fcur[0]), &mut cargs);
                    cdp.addStep(&fcur, cr, &fps, &cargs, false, CDPOverwrite::ASSUME_ONLY);
                } else if status == RewriteProofStatus::CONG_EVAL {
                    // congruence + evaluation, given we are trying to prove
                    //   (f t1 ... tn) == c
                    // This tactic checks if t1 ... tn rewrite to constants c1 ... cn.
                    // If so, we try to show subgoals
                    //   t1 == c1 ... tn == cn
                    // The final proof is a congruence step + evaluation:
                    //   (f t1 ... tn) == (f c1 ... cn) == c.
                    let fcur = self.fold(&Node::from(&cur));
                    let lhs = Node::from(&fcur[0]);
                    let mut lhsTgtc = Vec::new();
                    if cur[0].getMetaKind() == metakind::PARAMETERIZED {
                        lhsTgtc.push(cur[0].getOperator());
                    }
                    for eq in &pcur.d_vars {
                        Assert!(eq.getKind() == Kind::EQUAL);
                        lhsTgtc.push(Node::from(&eq[1]));
                    }
                    let lhsTgt = self.fold(&nm.mkNode(cur[0].getKind(), &lhsTgtc));
                    let rhs = self.doEvaluate(&Node::from(&fcur[1]));
                    if rhs.isNull() {
                        Assert!(false, "Failed to evaluate {}", fcur[1].toString());
                        return false;
                    }
                    let eq1 = lhs.eqNode(&lhsTgt);
                    let eq2 = lhsTgt.eqNode(&rhs);
                    let mut transChildren = vec![eq1.clone(), eq2];
                    let mut fps = self.fold_nodes(ps);
                    Self::getCongPremises(&Node::from(&cur[0]), &lhs, &mut fps);
                    // get the appropriate CONG rule
                    let mut cargs = Vec::new();
                    let cr = getCongRule(&Node::from(&eq1[0]), &mut cargs);
                    cdp.addStep(&eq1, cr, &fps, &cargs, false, CDPOverwrite::ASSUME_ONLY);
                    if !self.ensureProofEvaluate(cdp, &lhsTgt) {
                        return false;
                    }
                    if rhs != fcur[1] {
                        if !self.ensureProofEvaluate(cdp, &Node::from(&fcur[1])) {
                            return false;
                        }
                        transChildren.push(rhs.eqNode(&fcur[1]));
                    }
                    cdp.addStep(
                        &fcur,
                        ProofRule::TRANS,
                        &transChildren,
                        &[],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                } else if status == RewriteProofStatus::TRUE_ELIM {
                    let conc = self.fold(&Node::from(&ps[0][0]));
                    cdp.addStep(
                        &conc,
                        ProofRule::TRUE_ELIM,
                        &self.fold_nodes(ps),
                        &[],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                } else if status == RewriteProofStatus::TRUE_INTRO {
                    let conc = self.fold(&ps[0]).eqNode(&self.d_true);
                    cdp.addStep(
                        &conc,
                        ProofRule::TRUE_INTRO,
                        &self.fold_nodes(ps),
                        &[],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                } else if status == RewriteProofStatus::ABSORB {
                    let fcur = self.fold(&Node::from(&cur));
                    cdp.addStep(
                        &fcur,
                        ProofRule::ABSORB,
                        &[],
                        std::slice::from_ref(&fcur),
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                } else if status == RewriteProofStatus::ACI_NORM {
                    let fcur = self.fold(&Node::from(&cur));
                    cdp.addStep(
                        &fcur,
                        ProofRule::ACI_NORM,
                        &[],
                        std::slice::from_ref(&fcur),
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                } else if status == RewriteProofStatus::ARITH_POLY_NORM {
                    let tn = if pcur.d_vars.is_empty() {
                        cur[0].getType(None)
                    } else {
                        cur[0][0].getType(None)
                    };
                    let isBitVec = tn.isBitVector();
                    let pr = if isBitVec {
                        ProofRule::BV_POLY_NORM
                    } else {
                        ProofRule::ARITH_POLY_NORM
                    };
                    let fcur = self.fold(&Node::from(&cur));
                    if pcur.d_vars.is_empty() {
                        cdp.addStep(
                            &fcur,
                            pr,
                            &[],
                            std::slice::from_ref(&fcur),
                            false,
                            CDPOverwrite::ASSUME_ONLY,
                        );
                    } else {
                        let prr = if isBitVec {
                            ProofRule::BV_POLY_NORM_EQ
                        } else {
                            ProofRule::ARITH_POLY_NORM_REL
                        };
                        let fp = self.fold(&pcur.d_vars[0]);
                        cdp.addStep(
                            &fp,
                            pr,
                            &[],
                            std::slice::from_ref(&fp),
                            false,
                            CDPOverwrite::ASSUME_ONLY,
                        );
                        cdp.addStep(
                            &fcur,
                            prr,
                            std::slice::from_ref(&fp),
                            std::slice::from_ref(&fcur),
                            false,
                            CDPOverwrite::ASSUME_ONLY,
                        );
                    }
                } else if status == RewriteProofStatus::DSL_FIXED_POINT {
                    let db = self.d_db.get();
                    let rpr = db.getRule(pcur.d_dslId);
                    let path = rpr.getPathToContextVar();
                    // We only want to rewrite on the relevant path. So for example
                    // if our context is lambda x. (or C x), then we only apply
                    // rewrites on the path that traverses the second child of
                    // ors, recurisvely.
                    let emptyPath = path.is_empty();
                    let wptc: Rc<dyn TermContext> = Rc::new(WithinPathTermContext::new(&path));
                    // eikon: cvc5 gives cdp itself as the generator of each step
                    // below. It is lent here and not in an Rc, so the proofs of the
                    // steps, which cdp already has (they are premises, visited
                    // first), are taken from it into a local CDProof, without
                    // automatic symmetry, that is given instead. The proof nodes
                    // are the same (docs/porting.md, "Lazy proof generators").
                    let cdps = Rc::new(CDProof::new(
                        &self.proofNodeManager(),
                        None,
                        "RewriteDbProofCons::DslFixedPointSteps",
                        false,
                    ));
                    let pg: Rc<dyn ProofGenerator> = cdps.clone();
                    let tcpg = TConvProofGenerator::new(
                        &self.base.env(),
                        None,
                        Some(TConvPolicy::FIXPOINT),
                        Some(TConvCachePolicy::NEVER),
                        Some("DslFixedPointTConv"),
                        if emptyPath { None } else { Some(&wptc) },
                        None,
                    );
                    let mut tc: usize = 1;
                    for s in &pcur.d_vars {
                        // Fixed-point steps are an explicit rewrite chain. Register them as
                        // pre-rewrites so they are applied in the recorded order before
                        // child rewriting changes the current redex. Note that no RARE rule
                        // that is applied to fixed point mentions an indexed operator, hence
                        // folding the steps does not change the path computed above.
                        let fs = self.fold(s);
                        cdps.addProof(&cdp.getProofFor(&fs), CDPOverwrite::ASSUME_ONLY, false);
                        tcpg.addRewriteStep(
                            &Node::from(&fs[0]),
                            &Node::from(&fs[1]),
                            Some(&pg),
                            Some(true),
                            Some(TrustId::NONE),
                            Some(false),
                            Some(if emptyPath { 0 } else { tc as u32 }),
                        );
                        // the next rewrite should be applied at the depth that adds the
                        // length of the path.
                        tc += path.len();
                    }
                    let pfn = tcpg.getProofFor(&self.fold(&Node::from(&cur)));
                    Assert!(pfn.is_some());
                    cdp.addProof(&pfn.unwrap(), CDPOverwrite::ASSUME_ONLY, false);
                } else if status == RewriteProofStatus::DSL
                    || status == RewriteProofStatus::THEORY_REWRITE
                {
                    Assert!(pfArgs.contains_key(&cur));
                    Assert!(pcur.d_dslId != ProofRewriteRule::NONE);
                    let args = pfArgs.entry(cur.clone()).or_default();
                    if status == RewriteProofStatus::DSL {
                        // note the arguments are already the folded substitution
                        let subs = args[1..].to_vec();
                        let db = self.d_db.get();
                        let rpr = db.getRule(pcur.d_dslId);
                        let conc = self.fold(&rpr.getConclusionFor(&subs));
                        // If the conclusion still mentions an indexed operator, its
                        // indices did not evaluate to numeral constants and hence could not
                        // be folded. We do not construct a proof in this case, rather than
                        // emit a step whose conclusion has no counterpart in external proof
                        // formats. Note this is not expected to be possible, since indices
                        // are always numeral constants in the terms we lift, and side
                        // conditions of RARE rules compute indices that evaluate.
                        if self.d_currFold && IndexedOpFoldNodeConverter::hasIndexedSymbolic(&conc)
                        {
                            return false;
                        }
                        let pfr = ProofRule::DSL_REWRITE;
                        cdp.addStep(
                            &conc,
                            pfr,
                            &self.fold_nodes(ps),
                            args,
                            false,
                            CDPOverwrite::ASSUME_ONLY,
                        );
                    } else {
                        Assert!(status == RewriteProofStatus::THEORY_REWRITE);
                        let fcur = self.fold(&Node::from(&cur));
                        if fcur != cur
                            && self
                                .base
                                .env()
                                .getRewriter()
                                .rewriteViaRule(pcur.d_dslId, &Node::from(&fcur[0]))
                                != fcur[1]
                        {
                            // The theory rewrite no longer applies to the folded form of the
                            // conclusion. This should never happen in practice; we fail here
                            // instead of constructing a proof that mentions
                            // APPLY_INDEXED_SYMBOLIC.
                            return false;
                        }
                        // Use the utility, possibly to do macro expansion.
                        // We use a fresh CDProof to avoid duplicate substeps.
                        let cdpt = CDProof::new(&self.proofNodeManager(), None, "CDProof", true);
                        self.d_trrc
                            .ensureProofForTheoryRewrite(&cdpt, pcur.d_dslId, &fcur);
                        cdp.addProof(&cdpt.getProofFor(&fcur), CDPOverwrite::ASSUME_ONLY, false);
                    }
                }
            }
        }
        true
    }

    /// Return the evaluation of n, which uses local caching. This uses the
    /// evaluator, and otherwise evaluates n bottom-up, where equalities between
    /// values of any type (e.g. datatype values) are decided directly, and
    /// operators on sequence values are evaluated via the theory rewrite
    /// SEQ_EVAL_OP.
    fn doEvaluate(&mut self, n: &Node) -> Node {
        self.getEvalInfo(n).d_value
    }

    /// Return the value of n and the information needed to prove it.
    fn getEvalInfo(&mut self, n: &Node) -> EvalInfo {
        if let Some(info) = self.d_evalCache.get(n) {
            return info.clone();
        }
        // Only possible to evaluate if we rewrite to a constant. This is worthwhile
        // to check since the rewrite of n has likely already been computed, whereas
        // the evaluator below is not (globally) cached. We can do this optimization
        // only if the term does not contain abstract subterms, which should not be
        // sent to the rewriter.
        let hasAbstract = hasAbstractSubterm(n);
        if !hasAbstract {
            let nc = self.base.rewrite(n);
            if !nc.isConst() {
                return EvalInfo::default();
            }
        }
        // The evaluator cannot return a sequence value. Avoid traversing the
        // entire subterm at each level of a nested sequence operation.
        let mut ret = Node::null();
        if !n.getType(None).isSequence() {
            ret = self.d_eval.eval(n, &[], &[], None);
        }
        let mut napp = Node::null();
        if ret.isNull() && !hasAbstract {
            // The evaluator does not support all operators, e.g. those on sequences,
            // nor equalities between values of all types, e.g. datatype values. We
            // evaluate the children of n, and then evaluate the operator of n applied
            // to the resulting values. This mirrors the proof constructed in
            // ensureProofEvaluate.
            napp = self.evaluateChildren(n);
            if napp.isNull() {
                // a child does not evaluate
            } else if napp != *n {
                ret = self.doEvaluate(&napp);
            } else if n.isConst() {
                ret = n.clone();
            } else if Self::isValueEq(n) {
                ret = self.base.nodeManager().mkConst(&(n[0] == n[1]));
            } else {
                ret = self
                    .base
                    .env()
                    .getRewriter()
                    .rewriteViaRule(ProofRewriteRule::SEQ_EVAL_OP, n);
                if !ret.isNull() && !ret.isConst() {
                    ret = Node::null();
                }
            }
        }
        let info = EvalInfo {
            d_value: ret,
            d_app: napp,
        };
        self.d_evalCache.insert(n.clone(), info.clone());
        info
    }

    /// Return n with each of its children replaced by its evaluation, or null
    /// if a child does not evaluate.
    fn evaluateChildren(&mut self, n: &Node) -> Node {
        if n.getNumChildren() == 0 || n.isClosure() {
            return n.clone();
        }
        let mut children: Vec<Node> = Vec::new();
        if n.getMetaKind() == metakind::PARAMETERIZED {
            children.push(n.getOperator());
        }
        let mut childChanged = false;
        for nc in n.begin() {
            let nc = Node::from(nc);
            let v = self.doEvaluate(&nc);
            if v.isNull() {
                return v;
            }
            childChanged = childChanged || v != nc;
            children.push(v);
        }
        if childChanged {
            self.base.nodeManager().mkNode(n.getKind(), &children)
        } else {
            n.clone()
        }
    }

    /// Is n an equality between values, which doEvaluate decides directly?
    fn isValueEq(n: &Node) -> bool {
        n.getKind() == Kind::EQUAL && n[0].isConst() && n[1].isConst()
    }

    /// Add a proof of (= n v) to cdp, where v is the result of doEvaluate(n).
    /// Returns false if n does not evaluate.
    fn ensureProofEvaluate(&mut self, cdp: &CDProof, n: &Node) -> bool {
        let EvalInfo {
            d_value: v,
            d_app: napp,
        } = self.getEvalInfo(n);
        if v.isNull() {
            return false;
        }
        let eq = n.eqNode(&v);
        if v == *n {
            cdp.addStep(
                &eq,
                ProofRule::REFL,
                &[],
                std::slice::from_ref(n),
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            return true;
        }
        // A direct evaluation needs just one step.
        if napp.isNull() {
            cdp.addStep(
                &eq,
                ProofRule::EVALUATE,
                &[],
                std::slice::from_ref(n),
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            return true;
        }
        if napp != *n {
            // n = napp by congruence, and napp = v by evaluation
            let mut ps: Vec<Node> = Vec::new();
            for i in 0..n.getNumChildren() {
                self.ensureProofEvaluate(cdp, &Node::from(&n[i]));
                ps.push(n[i].eqNode(&napp[i]));
            }
            let mut cargs = Vec::new();
            let cr = getCongRule(n, &mut cargs);
            let eqc = n.eqNode(&napp);
            cdp.addStep(&eqc, cr, &ps, &cargs, false, CDPOverwrite::ASSUME_ONLY);
            self.ensureProofEvaluate(cdp, &napp);
            cdp.addStep(
                &eq,
                ProofRule::TRANS,
                &[eqc, napp.eqNode(&v)],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        } else if Self::isValueEq(n) {
            if *v.getConst::<bool>() {
                // (= c c) = true
                let eqc = Node::from(&n[0]).eqNode(&n[1]);
                cdp.addStep(
                    &eqc,
                    ProofRule::REFL,
                    &[],
                    &[Node::from(&n[0])],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                cdp.addStep(
                    &eq,
                    ProofRule::TRUE_INTRO,
                    &[eqc],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            } else {
                // (= c1 c2) = false for distinct values c1, c2
                let neq = n.notNode();
                cdp.addStep(
                    &neq,
                    ProofRule::DISTINCT_VALUES,
                    &[],
                    &[Node::from(&n[0]), Node::from(&n[1])],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                cdp.addStep(
                    &eq,
                    ProofRule::FALSE_INTRO,
                    &[neq],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            }
        } else {
            // an operator applied to sequence values
            cdp.addTheoryRewriteStep(
                &eq,
                ProofRewriteRule::SEQ_EVAL_OP,
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        true
    }

    /// Get conclusion of rewrite rule rpr under the current variable and
    /// substitution. Store the information in proven info pi. If doFixedPoint
    /// is true, apply the rule to fixed point.
    fn getRuleConclusion(
        &mut self,
        rpr: &RewriteProofRule,
        vars: &[Node],
        subs: &[Node],
        pi: &mut ProvenInfo,
        doFixedPoint: Option<bool>,
    ) -> Node {
        pi.d_id = RewriteProofStatus::DSL;
        pi.d_dslId = rpr.getId();
        let conc = rpr.getConclusion(Some(true));
        let concRhs = Node::from(&conc[1]);
        // if fixed point, we continue applying
        if doFixedPoint.unwrap_or(false) && rpr.isFixedPoint() {
            Assert!(self.d_currFixedPointId == ProofRewriteRule::NONE);
            Assert!(self.d_currFixedPointConc.isNull());
            self.d_currFixedPointId = rpr.getId();
            let context = rpr.getContext();
            Assert!(!context.isNull());
            // check if stgt also rewrites with the same rule?
            let mut continueFixedPoint;
            let mut steps: Vec<Node> = Vec::new();
            let mut stepsSubs: Vec<Vec<Node>> = Vec::new();
            // start from the source, match again to start the chain. Notice this is
            // required for uniformity since we want to successfully cache the first
            // step, independent of the target.
            let ssrc = narySubstitute(&Node::from(&conc[0]), vars, subs);
            let mut stgt = ssrc.clone();
            loop {
                continueFixedPoint = false;
                rpr.getMatches(&stgt, &mut self.notify());
                if !self.d_currFixedPointConc.isNull() {
                    // currently avoid accidental loops: arbitrarily bound to 1000
                    continueFixedPoint = steps.len() <= Self::s_fixedPointLimit;
                    Assert!(self.d_currFixedPointConc.getKind() == Kind::EQUAL);
                    stepsSubs.push(self.d_currFixedPointSubs.clone());
                    stgt = Node::from(&self.d_currFixedPointConc[1]);
                    // For example, we have now computed
                    //   (str.len (str.++ x y z)) --> (+ (str.len x) (str.len (str.++ y z)))
                    // where stgt is the RHS. We now want to continue to rewrite the right
                    // hand side, where to find the next target term to rewrite, we match
                    // the context of the rule to the RHS.
                    // In particular, given a context (+ (str.len S0) ?0), we would match
                    // ?0 to (str.len (str.++ y z)). This indicates that the user suggests
                    // that (str.len (str.++ y z)) is the term to continue to rewrite.
                    // We update stgt to this term to proceed with the loop.
                    let mut msubs: HashMap<Node, Node> = HashMap::default();
                    r#match(&Node::from(&context[1]), &stgt, &mut msubs);
                    stgt = msubs
                        .get(&context[0][0])
                        .cloned()
                        .unwrap_or_else(Node::null);
                    Assert!(!stgt.isNull());
                    steps.push(stgt.clone());
                }
                self.d_currFixedPointConc = Node::null();
                if !continueFixedPoint {
                    break;
                }
            }

            let mut prev = ssrc;
            let placeholder = Node::from(&context[0][0]);
            let body = Node::from(&context[1]);
            let mut currConc = body.clone();
            let mut rews = Vec::new();
            let size = steps.len();
            for i in 0..size {
                let stepSubs = &stepsSubs[i];
                let step = &steps[i];
                let source = narySubstitute(&Node::from(&conc[0]), vars, stepSubs);
                let mut target = narySubstitute(&body, vars, stepSubs);
                target = target.substitute(&placeholder, step, None);
                let req = source.eqNode(&target);
                rews.push(req.clone());
                // will prove this via a DSL rewrite
                let dpi = self.d_pcache.entry(req).or_default();
                dpi.d_id = pi.d_id;
                dpi.d_dslId = pi.d_dslId;
                dpi.d_vars = vars.to_vec();
                dpi.d_subs = stepSubs.clone();
                currConc = narySubstitute(&currConc, vars, stepSubs);
                let prevConc = currConc.clone();
                if i < size - 1 {
                    currConc = currConc.substitute(&placeholder, &body, None);
                }
                let stepConc = prevConc.substitute(&placeholder, step, None);
                prev = stepConc;
            }

            self.d_currFixedPointId = ProofRewriteRule::NONE;
            // add the transistivity rule here if needed
            if rews.len() >= 2 {
                pi.d_id = RewriteProofStatus::DSL_FIXED_POINT;
                // store steps in d_vars
                pi.d_vars = rews;
                // return the end of the chain, which will be used for constrained
                // matching
                return prev;
            }
        }

        narySubstitute(&concRhs, vars, subs)
    }

    /// Rewrite concrete, which returns the result of rewriting n if it contains
    /// no abstract subterms, or n itself otherwise.
    ///
    /// This method is required since the algorithm in this class often invokes
    /// the rewriter as an oracle. We operate on terms with abstract subterms
    /// in this class, and these terms should not be passed to the rewriter,
    /// since the rewriter does not properly handle abstract subterms (for
    /// instance, the BV theory rewriter assumes that all children of BV operators
    /// have concrete bitwidths).
    fn rewriteConcrete(&self, n: &Node) -> Node {
        if hasAbstractSubterm(n) {
            return n.clone();
        }
        self.base.rewrite(n)
    }

    /// Fold the applications of APPLY_INDEXED_SYMBOLIC in n to their concrete
    /// representation, e.g. the term denoting (extract 3 0 x) is folded to
    /// ((_ extract 3 0) x).
    ///
    /// The internal search of this class operates on terms where indexed
    /// operators are lifted to APPLY_INDEXED_SYMBOLIC, since this is required for
    /// matching against the left hand side of RARE rules. Such terms have no
    /// counterpart in external proof formats, so all conclusions are folded when
    /// the proof is constructed in ensureProofInternal.
    ///
    /// This method is a no-op (and does no traversal at all) when d_currFold is
    /// false, which is the case whenever the current call to prove does not
    /// involve indexed operators. This is the common case.
    fn fold(&self, n: &Node) -> Node {
        if !self.d_currFold {
            // Common case: the current call does not involve indexed operators, so
            // folding is guaranteed to be the identity. We avoid the traversal (and
            // populating the cache of d_iofnc) entirely here.
            return n.clone();
        }
        self.d_iofnc.convert(n, None)
    }

    /// Adjust the premises ps of a congruence step over n, where fn is the folded
    /// form of n. If n is an application of APPLY_INDEXED_SYMBOLIC that was folded
    /// to an ordinary application of an indexed operator, its indices are part of
    /// the operator of fn and hence are no longer arguments the congruence step is
    /// over. In this case, the premises for the indices are dropped from ps.
    /// Otherwise, this method does nothing.
    fn getCongPremises(n: &Node, r#fn: &Node, ps: &mut Vec<Node>) {
        if n.getKind() != Kind::APPLY_INDEXED_SYMBOLIC
            || r#fn.getKind() == Kind::APPLY_INDEXED_SYMBOLIC
        {
            // not an application of an indexed operator, or it was not folded
            return;
        }
        Assert!(ps.len() == n.getNumChildren());
        Assert!(ps.len() > r#fn.getNumChildren());
        // the leading premises are the (trivial) equalities between indices
        let k = ps.len() - r#fn.getNumChildren();
        ps.drain(..k);
    }

    /// Fold each node in ns, see above.
    fn fold_nodes(&self, ns: &[Node]) -> Vec<Node> {
        if !self.d_currFold {
            return ns.to_vec();
        }
        let mut ret = Vec::with_capacity(ns.len());
        for n in ns {
            ret.push(self.d_iofnc.convert(n, None));
        }
        ret
    }

    /// Return the flattening of n. For example, this returns (+ a b c) for
    /// (+ (+ a b) c). This method is used in the FLATTEN tactic.
    fn doFlatten(&self, n: &Node) -> Node {
        let k = n.getKind();
        // must be able to prove with ACI_NORM or ARITH_POLY_NORM
        if isAssocCommIdem(k) || isAssoc(k) || k == Kind::ADD || k == Kind::NONLINEAR_MULT {
            return self.base.nodeManager().flatten(n, &[]);
        }
        n.clone()
    }
}
