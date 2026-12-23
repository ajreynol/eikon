//! Port of src/rewriter/basic_rewrite_rcons.{h,cpp}: the module for basic
//! (non-DSL-dependent) automatic reconstructing proofs of THEORY_REWRITE
//! steps.
//!
//! Ported: the reconstruction itself (prove, postProve, tryRule), the
//! encoding transform, and the elaboration of the macro theory rewrites
//! MACRO_BOOL_NNF_NORM, MACRO_BOOL_EQ_CONST_EQ, MACRO_BOOL_BV_INVERT_SOLVE,
//! MACRO_BV_EQ_SOLVE,
//! MACRO_LAMBDA_CAPTURE_AVOID, MACRO_QUANT_ELIM_SHADOW,
//! MACRO_ARRAYS_NORMALIZE_OP, MACRO_DT_INST, MACRO_DT_CONS_EQ, the
//! integer relation macros
//! (MACRO_ARITH_INT_EQ_CONFLICT, MACRO_ARITH_INT_GEQ_TIGHTEN) and the
//! quantifier macros (MACRO_QUANT_MERGE_PRENEX, MACRO_QUANT_PRENEX,
//! MACRO_QUANT_PARTITION_CONNECTED_FV, MACRO_QUANT_AGG_MINISCOPE,
//! MACRO_QUANT_VAR_ELIM_EQ, MACRO_QUANT_VAR_ELIM_INEQ,
//! MACRO_QUANT_DT_VAR_EXPAND, MACRO_QUANT_MINISCOPE,
//! MACRO_QUANT_REWRITE_BODY), with the helpers they use
//! (ensureProofArithPolyNormRel, proveTransIneq, proveIneqWeaken, proveCong,
//! doTheoryRewrite).
//!
//! Trace output is omitted, as in the safe build.

use std::collections::BTreeMap;
use std::fmt;
use std::rc::Rc;

use crate::expr::aci_norm::isACINorm;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm::{getConversionConditions, hasSubterm};
use crate::expr::node_manager::NodeManager;
use crate::expr::term_context::{BoolSkeletonTermContext, TermContext, WithinKindTermContext};
use crate::proof::conv_proof_generator::{TConvCachePolicy, TConvPolicy, TConvProofGenerator};
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::Pf;
use crate::proof::proof_node_algorithm::{self, getCongRule};
use crate::proof::trust_id::TrustId;
use crate::rewriter::rewrite_db_term_process::ProofRewriteDbNodeConverter;
use crate::rewriter::rewrites::mkRewriteRuleNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::arith::arith_msum::ArithMSum;
use crate::theory::arith::arith_poly_norm::PolyNorm;
use crate::theory::arith::arith_utilities::negateKind;
use crate::theory::arith::rewriter::addition::{Sum, addToSumNoMixed, collectSum};
use crate::theory::arith::rewriter::rewrite_atom::decomposeRelation;
use crate::theory::arrays::theory_arrays_rewriter::TheoryArraysRewriter;
use crate::theory::booleans::theory_bool_rewriter::TheoryBoolRewriter;
use crate::theory::bv::macro_rewrite_elaborator::MacroRewriteElaborator;
use crate::theory::bv::theory_bv_utils::utils as bv_utils;
use crate::theory::datatypes::theory_datatypes_utils as datatypes_utils;
use crate::theory::quantifiers::quant_split::QuantDSplit;
use crate::theory::quantifiers::quantifiers_rewriter::QuantifiersRewriter;
use crate::theory::strings::macro_rewrite_elaborator::MacroRewriteElaborator as StrMacroRewriteElaborator;
use crate::theory::theory_rewriter::TheoryRewriteCtx;
use crate::util::hash::HashSet;
use crate::util::statistics_stats::HistogramStat;
use crate::{Assert, DebugUnhandled, Kind, ProofRewriteRule, ProofRule, Rational};

/// Mode for if/when to try THEORY_REWRITE.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum TheoryRewriteMode {
    /// Attempt to use the theory rewrites based on their TheoryRewriteCtx setting.
    STANDARD,
    /// Only resort to theory rewrites after trying RARE rewrites.
    RESORT,
    /// Do not try theory rewrites.
    NEVER,
}

/// Print a TheoryRewriteMode to an output stream
impl fmt::Display for TheoryRewriteMode {
    fn fmt(&self, os: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TheoryRewriteMode::STANDARD => write!(os, "STANDARD"),
            TheoryRewriteMode::RESORT => write!(os, "RESORT"),
            TheoryRewriteMode::NEVER => write!(os, "NEVER"),
        }
    }
}

/// The module for basic (non-DSL-dependent) automatic reconstructing proofs of
/// THEORY_REWRITE steps. It handles special cases that are independent
/// of the user-provided DSL rules, including EVALUATE, REFL, BETA_REDUCE.
pub struct BasicRewriteRCons {
    base: EnvObj,
    /// Counts number of proof nodes for each kind of THEORY_REWRITE that were
    /// expanded in macro elimination by this class.
    d_theoryRewriteMacroExpand: HistogramStat<ProofRewriteRule>,
    /// The BV rewrite elaborator
    d_bvRewElab: MacroRewriteElaborator,
    /// The strings rewrite elaborator
    d_strRewElab: StrMacroRewriteElaborator,
}

impl BasicRewriteRCons {
    pub fn new(env: &Rc<Env>) -> Self {
        let base = EnvObj::new(env);
        let d_theoryRewriteMacroExpand = base
            .statisticsRegistry()
            .registerHistogram::<ProofRewriteRule>("BasicRewriteRCons::macroExpandCount", None);
        let d_bvRewElab = MacroRewriteElaborator::new(env);
        let d_strRewElab = StrMacroRewriteElaborator::new(env);
        Self {
            base,
            d_theoryRewriteMacroExpand,
            d_bvRewElab,
            d_strRewElab,
        }
    }

    fn env(&self) -> Rc<Env> {
        self.base.env()
    }

    /// Try to prove (= a b), where a ---> b was a theory rewrite from theory
    /// tid with the given method. If this method returns true, then a proof
    /// of (= a b) was added to cdp.
    /// @param cdp The proof to add to.
    /// @param a The left hand side of the equality.
    /// @param b The left hand side of the equality.
    /// @param tmode Determines if/when to try THEORY_REWRITE.
    /// @return true if we successfully added a proof of (= a b) to cdp.
    pub fn prove(&self, cdp: &CDProof, a: &Node, b: &Node, tmode: TheoryRewriteMode) -> bool {
        let eq = a.eqNode(&TNode::from(b));
        // this probably should never happen
        if eq[0] == eq[1] {
            cdp.addStep(
                &eq,
                ProofRule::REFL,
                &[],
                &[Node::from(&eq[0])],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            return true;
        }
        // first, check that maybe its just an evaluation step
        if self.tryRule(cdp, &eq, ProofRule::EVALUATE, &[Node::from(&eq[0])], true) {
            return true;
        }

        // if (= (= c1 c2) false) where c1, c2 are distinct values
        if a.getKind() == Kind::EQUAL
            && a[0].isConst()
            && a[1].isConst()
            && b.isConst()
            && !*b.getConst::<bool>()
        {
            let neq = Node::from(&a[0]).eqNode(&a[1]).notNode();
            cdp.addStep(
                &neq,
                ProofRule::DISTINCT_VALUES,
                &[],
                &[Node::from(&a[0]), Node::from(&a[1])],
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
            return true;
        }

        // try theory rewrite (pre-rare)
        tmode == TheoryRewriteMode::STANDARD
            && self.tryTheoryRewrite(cdp, &eq, TheoryRewriteCtx::PRE_DSL)
    }

    /// There are theory rewrites which cannot be expressed in RARE rules. In this
    /// case we need to use proof rules which are not written in RARE. It is only
    /// used as a last resort method so this is executed only when other rules
    /// fail.
    /// @param cdp The proof to add to.
    /// @param a The left hand side of the equality.
    /// @param b The left hand side of the equality.
    /// @param tmode Determines if/when to try THEORY_REWRITE.
    /// @return true if we successfully added a proof of (= a b) to cdp.
    pub fn postProve(&self, cdp: &CDProof, a: &Node, b: &Node, tmode: TheoryRewriteMode) -> bool {
        let eq = a.eqNode(&TNode::from(b));
        // try theory rewrite (post-rare), which may try both pre and post if
        // the proof-granularity mode is dsl-rewrite-strict.
        let mut success = false;
        if tmode == TheoryRewriteMode::RESORT
            && self.tryTheoryRewrite(cdp, &eq, TheoryRewriteCtx::PRE_DSL)
        {
            success = true;
        }
        if !success
            && tmode != TheoryRewriteMode::NEVER
            && self.tryTheoryRewrite(cdp, &eq, TheoryRewriteCtx::POST_DSL)
        {
            success = true;
        }
        success
    }

    /// Try rule r, return true if eq could be proven by r with arguments args.
    /// If this method returns true, a proof of eq was added to cdp.
    /// If addStep is true, we add the proof to cdp. Otherwise, the caller is
    /// responsible for adding the proof.
    fn tryRule(
        &self,
        cdp: &CDProof,
        eq: &Node,
        r: ProofRule,
        args: &[Node],
        addStep: bool,
    ) -> bool {
        let pc = self.proofNodeManager().getChecker();
        // do not provide expected, as this will always succeed if proof checking
        // is disabled
        let res = pc.checkDebug(r, &[], args, &Node::null());
        if !res.isNull() && res == *eq {
            if addStep {
                cdp.addStep(eq, r, &[], args, false, CDPOverwrite::ASSUME_ONLY);
            }
            return true;
        }
        false
    }

    /// Add to cdp a proof of eq from free asumption eqi, where eqi is the result
    /// of term conversion via RewriteDbNodeConverter.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The original equality.
    /// @param eqi The equality after conversion.
    pub fn ensureProofForEncodeTransform(&self, cdp: &CDProof, eq: &Node, eqi: &Node) {
        let rdnc = ProofRewriteDbNodeConverter::new(&self.env());
        let pfn = rdnc
            .convert(eq)
            .expect("the RARE term conversion has a proof");
        let equiv = eq.eqNode(&TNode::from(eqi));
        Assert!(pfn.getResult() == equiv);
        cdp.addProof(&pfn, CDPOverwrite::ASSUME_ONLY, false);
        let equivs = eqi.eqNode(&TNode::from(eq));
        cdp.addStep(
            &equivs,
            ProofRule::SYMM,
            &[equiv],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdp.addStep(
            eq,
            ProofRule::EQ_RESOLVE,
            &[eqi.clone(), equivs],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
    }

    /// Ensure we have a proof for theory rewrite id of eq in cdp. This typically
    /// adds a single THEORY_REWRITE step to cdp. However, for rules with prefix
    /// MACRO_, we perform elaboration.
    /// @param cdp The proof to add to.
    /// @param id The theory rewrite that proves eq.
    /// @param eq The conclusion of the theory rewrite.
    pub fn ensureProofForTheoryRewrite(&self, cdp: &CDProof, id: ProofRewriteRule, eq: &Node) {
        let mut handledMacro = false;
        use ProofRewriteRule as P;
        match id {
            P::MACRO_BOOL_NNF_NORM => {
                if self.ensureProofMacroBoolNnfNorm(cdp, eq) {
                    handledMacro = true;
                }
            }
            P::MACRO_BOOL_EQ_CONST_EQ => {
                if self.ensureProofMacroBoolEqConstEq(cdp, eq) {
                    handledMacro = true;
                }
            }
            P::MACRO_BOOL_BV_INVERT_SOLVE => {
                if self.ensureProofMacroBoolBvInvertSolve(cdp, eq) {
                    handledMacro = true;
                }
            }
            P::MACRO_ARITH_INT_EQ_CONFLICT | P::MACRO_ARITH_INT_GEQ_TIGHTEN => {
                if self.ensureProofMacroArithIntRelation(cdp, eq) {
                    handledMacro = true;
                }
            }
            P::MACRO_DT_CONS_EQ => {
                if self.ensureProofMacroDtConsEq(cdp, eq) {
                    handledMacro = true;
                }
            }
            P::MACRO_DT_INST => {
                if self.ensureProofMacroDtInst(cdp, eq) {
                    handledMacro = true;
                }
            }
            P::MACRO_ARITH_STRING_PRED_ENTAIL
            | P::MACRO_RE_INTER_UNION_INCLUSION
            | P::MACRO_RE_INTER_UNION_CONST_ELIM
            | P::MACRO_SUBSTR_STRIP_SYM_LENGTH
            | P::MACRO_STR_INDEXOF_STRIP_SYM_LENGTH
            | P::MACRO_STR_INDEXOF_STRIP_CONST_PREFIX
            | P::MACRO_STR_CTN_CONST_SPLIT
            | P::MACRO_STR_EQ_LEN_UNIFY_PREFIX
            | P::MACRO_STR_EQ_LEN_UNIFY
            | P::MACRO_STR_STRIP_ENDPOINTS
            | P::MACRO_STR_SPLIT_CTN
            | P::MACRO_STR_COMPONENT_CTN
            | P::MACRO_STR_COMPONENT_NCTN
            | P::MACRO_STR_CONST_NCTN_CONCAT
            | P::MACRO_STR_IN_RE_INCLUSION => {
                handledMacro = self.d_strRewElab.ensureProofFor(cdp, id, eq);
            }
            P::MACRO_QUANT_MERGE_PRENEX => {
                if self.ensureProofMacroQuantMergePrenex(cdp, eq) {
                    handledMacro = true;
                }
            }
            P::MACRO_QUANT_PRENEX => {
                if self.ensureProofMacroQuantPrenex(cdp, eq) {
                    handledMacro = true;
                }
            }
            P::MACRO_QUANT_PARTITION_CONNECTED_FV => {
                if self.ensureProofMacroQuantPartitionConnectedFv(cdp, eq) {
                    handledMacro = true;
                }
            }
            P::MACRO_QUANT_AGG_MINISCOPE => {
                if self.ensureProofMacroQuantAggMiniscope(cdp, eq) {
                    handledMacro = true;
                }
            }
            P::MACRO_QUANT_VAR_ELIM_EQ => {
                if self.ensureProofMacroQuantVarElimEq(cdp, eq) {
                    handledMacro = true;
                }
            }
            P::MACRO_QUANT_VAR_ELIM_INEQ => {
                if self.ensureProofMacroQuantVarElimIneq(cdp, eq) {
                    handledMacro = true;
                }
            }
            P::MACRO_QUANT_DT_VAR_EXPAND => {
                if self.ensureProofMacroDtVarExpand(cdp, eq) {
                    handledMacro = true;
                }
            }
            P::MACRO_QUANT_MINISCOPE => {
                if self.ensureProofMacroQuantMiniscope(cdp, eq) {
                    handledMacro = true;
                }
            }
            P::MACRO_QUANT_REWRITE_BODY => {
                if self.ensureProofMacroQuantRewriteBody(cdp, eq) {
                    handledMacro = true;
                }
            }
            P::MACRO_BV_EQ_SOLVE => {
                if self.ensureProofMacroBvEqSolve(cdp, eq) {
                    handledMacro = true;
                }
            }
            P::MACRO_LAMBDA_CAPTURE_AVOID | P::MACRO_QUANT_ELIM_SHADOW => {
                if self.ensureProofMacroElimShadow(cdp, eq) {
                    handledMacro = true;
                }
            }
            P::MACRO_ARRAYS_NORMALIZE_OP => {
                if self.ensureProofMacroArraysNormalizeOp(cdp, eq) {
                    handledMacro = true;
                }
            }
            P::MACRO_BV_EXTRACT_CONCAT
            | P::MACRO_BV_OR_SIMPLIFY
            | P::MACRO_BV_AND_SIMPLIFY
            | P::MACRO_BV_XOR_SIMPLIFY
            | P::MACRO_BV_AND_OR_XOR_CONCAT_PULLUP
            | P::MACRO_BV_MULT_SLT_MULT
            | P::MACRO_BV_CONCAT_EXTRACT_MERGE
            | P::MACRO_BV_CONCAT_CONSTANT_MERGE => {
                handledMacro = self.d_bvRewElab.ensureProofFor(cdp, id, eq);
            }
            _ => {}
        }
        if handledMacro {
            self.d_theoryRewriteMacroExpand.add(id);
            return;
        }
        // default, just add the rewrite
        let args = [
            self.base
                .nodeManager()
                .mkConstInt(&Rational::from(id as u32)),
            eq.clone(),
        ];
        // always overwrite, in case we partially completed a proof in a macro method
        // above
        cdp.addStep(
            eq,
            ProofRule::THEORY_REWRITE,
            &[],
            &args,
            false,
            CDPOverwrite::ALWAYS,
        );
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_BOOL_NNF_NORM.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The rewrite proven by ProofRewriteRule::MACRO_BOOL_NNF_NORM.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofMacroBoolNnfNorm(&self, cdp: &CDProof, eq: &Node) -> bool {
        // Call the utility again with proof tracking and construct the term
        // conversion proof. This proof itself may have trust steps in it.
        // Rewrites should only be applied for terms in the Boolean skeleton, hence
        // we use BoolSkeletonTermContext here.
        let bstc: Rc<dyn TermContext> = Rc::new(BoolSkeletonTermContext::new());
        let tcpg = TConvProofGenerator::new(
            &self.env(),
            None,
            Some(TConvPolicy::FIXPOINT),
            Some(TConvCachePolicy::NEVER),
            Some("MacroNnfNormTConv"),
            Some(&bstc),
            None,
        );
        let _nr = TheoryBoolRewriter::computeNnfNorm(
            &self.base.nodeManager(),
            &Node::from(&eq[0]),
            Some(&tcpg),
        );
        let pfn = tcpg
            .getProofFor(eq)
            .expect("the NNF conversion has a proof");
        cdp.addProof(&pfn, CDPOverwrite::ASSUME_ONLY, false);
        true
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO__BOOL_EQ_CONST_EQ.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The rewrite proven by ProofRewriteRule::MACRO__BOOL_EQ_CONST_EQ.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofMacroBoolEqConstEq(&self, cdp: &CDProof, eq: &Node) -> bool {
        Assert!(eq[0].getKind() == Kind::EQUAL);
        Assert!(eq[0][0].getKind() == Kind::EQUAL && eq[0][1].getKind() == Kind::EQUAL);
        if eq[0][0] == eq[0][1] {
            // true case is handled by RARE rule eq-refl
            cdp.addTrustedStep(
                eq,
                TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            return true;
        }
        // orient the equalities properly
        let mut premises = Vec::new();
        for i in 0..2 {
            // flip if constant is on the left side
            if eq[0][i][0].isConst() {
                let sym = Node::from(&eq[0][i][1]).eqNode(&eq[0][i][0]);
                let eqq = Node::from(&eq[0][i]).eqNode(&TNode::from(&sym));
                // will prove equality between equality and flipped form
                cdp.addTrustedStep(
                    &eqq,
                    TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
                    &[],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                premises.push(eqq);
            } else {
                premises.push(Node::null());
            }
        }
        let equiv1 = self.proveCong(cdp, &Node::from(&eq[0]), &premises);
        if equiv1[0] == equiv1[1] {
            // no flipping was necessary, should be RARE rule eq-cond-deq
            cdp.addTrustedStep(
                eq,
                TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            return true;
        }
        let equiv2 = Node::from(&equiv1[1]).eqNode(&eq[1]);
        // should be proven by RARE rule eq-cond-deq
        cdp.addTrustedStep(
            &equiv2,
            TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
            &[],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdp.addStep(
            eq,
            ProofRule::TRANS,
            &[equiv1, equiv2],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        true
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_BOOL_BV_INVERT_SOLVE.
    fn ensureProofMacroBoolBvInvertSolve(&self, cdp: &CDProof, eq: &Node) -> bool {
        Assert!(eq[0].getKind() == Kind::EQUAL);
        Assert!(eq[0][0].getKind() == Kind::EQUAL && eq[0][1].getKind() == Kind::EQUAL);
        // Use the same disallowed kinds as the rewrite (see rewriteViaRule for
        // MACRO_BOOL_BV_INVERT_SOLVE), so that proof reconstruction matches the
        // solving that was actually performed by the rewrite.
        let mut disallowedKinds = HashSet::default();
        disallowedKinds.insert(Kind::BITVECTOR_CONCAT);
        TheoryBoolRewriter::getBvInvertSolve(
            &self.base.nodeManager(),
            &Node::from(&eq[0][0]),
            &Node::from(&eq[0][1][0]),
            &mut disallowedKinds,
            Some(cdp),
        );
        // finish proof
        cdp.addStep(
            eq,
            ProofRule::TRUE_INTRO,
            &[Node::from(&eq[0])],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        true
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_ARITH_INT_EQ_CONFLICT or
    /// ProofRewriteRule::MACRO_ARITH_INT_GEQ_TIGHTEN.
    fn ensureProofMacroArithIntRelation(&self, cdp: &CDProof, eq: &Node) -> bool {
        Assert!(eq.getKind() == Kind::EQUAL);
        let nm = self.base.nodeManager();
        let rk = eq[0].getKind();
        Assert!(rk == Kind::EQUAL || rk == Kind::GEQ);
        let mut rewRel = Node::from(&eq[0]);
        let mut transEq: Vec<Node> = Vec::new();
        if rewRel[0].getType(None).isInteger() && rk == Kind::EQUAL {
            // if we are starting from an integer equality, we should convert
            // to a real equality first to ensure the ARITH_POLY_NORM_REL step
            // will work below.
            let rer = nm.mkNode(
                rk,
                (
                    &nm.mkNode(Kind::TO_REAL, &rewRel[0]),
                    &nm.mkNode(Kind::TO_REAL, &rewRel[1]),
                ),
            );
            let eqq = rewRel.eqNode(&rer);
            cdp.addTrustedStep(
                &eqq,
                TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            transEq.push(eqq);
            rewRel = rer;
        }
        // construct the setup equality
        let p = decomposeRelation(&nm, &Node::from(&rewRel[0]), &Node::from(&rewRel[1]));
        Assert!(p.1.isConst());
        Assert!(!p.1.getConst::<Rational>().isIntegral());
        let mut iterm = p.0.clone();
        if p.0.getType(None).isReal() {
            let mut sum = Sum::default();
            addToSumNoMixed(&mut sum, &TNode::from(&p.0), Some(false));
            iterm = collectSum(&nm, &sum);
        }
        let rewLhs = nm.mkNode(Kind::TO_REAL, &iterm);
        let rew = nm.mkNode(rk, (&rewLhs, &p.1));
        let eqq = rewRel.eqNode(&rew);
        transEq.push(eqq.clone());
        // should be able to show the equivalence by ARITH_POLY_NORM_REL
        if !self.ensureProofArithPolyNormRel(cdp, &eqq) {
            return false;
        }
        let mut tgt = Node::from(&eq[1]);
        // if GEQ, we rewrite the right hand side to match the RARE rule
        // arith-int-geq-tighten verbatim
        if rk == Kind::GEQ {
            // Use the integer term to match arith-int-geq-tighten and avoid
            // reintroducing mixed arithmetic after subtype elimination.
            let cceil = nm.mkConstInt(&Rational::from(p.1.getConst::<Rational>().ceiling()));
            tgt = nm.mkNode(rk, (&iterm, &cceil));
        }
        // the last step can be shown by the RARE rules
        // arith-int-eq-conflict or arith-int-geq-tighten
        let eqq = rew.eqNode(&tgt);
        cdp.addTrustedStep(
            &eqq,
            TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
            &[],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        transEq.push(eqq);
        if tgt != eq[1] {
            let eqq = tgt.eqNode(&eq[1]);
            cdp.addTrustedStep(
                &eqq,
                TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            transEq.push(eqq);
        }
        // connect with transitive
        cdp.addStep(
            eq,
            ProofRule::TRANS,
            &transEq,
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        true
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_DT_INST.
    fn ensureProofMacroDtInst(&self, cdp: &CDProof, eq: &Node) -> bool {
        Assert!(eq.getKind() == Kind::EQUAL);
        // MACRO_DT_INST is only used for non-tuple datatypes, since tuples do
        // not use testers. It proves rewrites of the form, in SMT-LIB syntax:
        //   (= ((_ is C) t) (= t (C (sel_1 t) ... (sel_n t))))
        // e.g. (= ((_ is cons) x) (= x (cons (head x) (tail x)))). This is
        // exactly the conclusion of DT_INST, where the premise is the tester
        // ((_ is C) t). We fail if eq does not have this form. In particular,
        // the tuple form of DT_INST, i.e. (= true (= t (tuple ((_
        // tuple.select 0) t) ...))), is not a rewrite of a tester and is not
        // handled here.
        if eq[0].getKind() != Kind::APPLY_TESTER
            || datatypes_utils::mkDtInst(&Node::from(&eq[0]), &Node::from(&eq[0][0])) != *eq
        {
            return false;
        }
        cdp.addStep(
            eq,
            ProofRule::DT_INST,
            &[],
            std::slice::from_ref(eq),
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        true
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_DT_CONS_EQ.
    fn ensureProofMacroDtConsEq(&self, cdp: &CDProof, eq: &Node) -> bool {
        Assert!(eq.getKind() == Kind::EQUAL);
        let tcpg = TConvProofGenerator::new(&self.env(), None, None, None, None, None, None);
        let rr = self.env().getRewriter();
        let nm = self.base.nodeManager();
        if eq[1].isConst() {
            // DT_CONS_EQ_CLASH may suffice if it is purely datatypes
            let curRew = rr.rewriteViaRule(ProofRewriteRule::DT_CONS_EQ_CLASH, &Node::from(&eq[0]));
            if curRew == eq[1] {
                cdp.addTheoryRewriteStep(
                    eq,
                    ProofRewriteRule::DT_CONS_EQ_CLASH,
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                return true;
            }
            Assert!(eq[0].getKind() == Kind::EQUAL);
            // otherwise, we require proving the non-datatype constants are
            // distinct
            let mut path: Vec<usize> = Vec::new();
            let mut rew: Vec<Node> = Vec::new();
            datatypes_utils::checkClash_path(
                &Node::from(&eq[0][0]),
                &Node::from(&eq[0][1]),
                &mut rew,
                true,
                &mut path,
            );
            let mut currEq = Node::from(&eq[0]);
            let falsen = nm.mkConst(&false);
            let npath = path.len();
            for i in 0..npath {
                // e.g C(t1...tn)=C(s1...sn) = (and (t1=s1) ... (tn=sn))
                let currConj = rr.rewriteViaRule(ProofRewriteRule::DT_CONS_EQ, &currEq);
                Assert!(!currConj.isNull());
                tcpg.addTheoryRewriteStep(
                    &currEq,
                    &currConj,
                    ProofRewriteRule::DT_CONS_EQ,
                    None,
                    None,
                );
                let p = path[npath - i - 1];
                Assert!(p < currEq[0].getNumChildren());
                Assert!(p < currEq[1].getNumChildren());
                if currConj.getKind() == Kind::AND {
                    // (and (t1=s1) ... false .... (tn=sn)) = false
                    // should be proven by a RARE rule.
                    let mut cc: Vec<Node> = currConj.begin().map(Node::from).collect();
                    cc[p] = falsen.clone();
                    let currConjf = nm.mkAnd(&cc);
                    tcpg.addRewriteStep(
                        &currConjf,
                        &falsen,
                        None,
                        Some(false),
                        Some(TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE),
                        None,
                        None,
                    );
                }
                // recurse
                currEq = currEq[0][p].eqNode(&currEq[1][p]);
            }
            // base case, we have a conflicting value.
            // should be proven by evaluation or by an ad-hoc rewrite.
            Assert!(currEq[0].isConst() && currEq[1].isConst() && currEq[0] != currEq[1]);
            tcpg.addRewriteStep(
                &currEq,
                &falsen,
                None,
                Some(false),
                Some(TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE),
                None,
                None,
            );
        } else {
            let mut visited: HashSet<Node> = HashSet::default();
            let mut visit: Vec<Node> = vec![Node::from(&eq[0])];
            while let Some(cur) = visit.pop() {
                if !visited.insert(cur.clone()) {
                    continue;
                }
                if cur.getKind() == Kind::EQUAL {
                    // if a reflexive component, it rewrites to true
                    if cur[0] == cur[1] {
                        let truen = nm.mkConst(&true);
                        tcpg.addRewriteStep(
                            &cur,
                            &truen,
                            None,
                            Some(true),
                            Some(TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE),
                            None,
                            None,
                        );
                        continue;
                    }
                    let curRew = rr.rewriteViaRule(ProofRewriteRule::DT_CONS_EQ, &cur);
                    if !curRew.isNull() {
                        tcpg.addTheoryRewriteStep(
                            &cur,
                            &curRew,
                            ProofRewriteRule::DT_CONS_EQ,
                            Some(true),
                            None,
                        );
                        visit.push(curRew);
                    }
                } else {
                    // traverse AND
                    Assert!(cur.getKind() == Kind::AND);
                    visit.extend(cur.begin().map(Node::from));
                }
            }
        }
        // get proof for rewriting, which should expand equalities
        let pfn: Pf = tcpg.getProofForRewriting(&Node::from(&eq[0]));
        let res = pfn.getResult();
        Assert!(res.getKind() == Kind::EQUAL);
        // the right hand side should rewrite to the other side
        let rhs = Node::from(&res[1]);
        if rhs == eq[1] {
            // no rewrite needed, e.g. one step
            cdp.addProof(&pfn, CDPOverwrite::ASSUME_ONLY, false);
            return true;
        }
        // should rewrite via ACI_NORM
        if !isACINorm(&rhs, &Node::from(&eq[1])) {
            DebugUnhandled!();
            return false;
        }
        // use ACI_NORM
        cdp.addProof(&pfn, CDPOverwrite::ASSUME_ONLY, false);
        let eqa = rhs.eqNode(&eq[1]);
        cdp.addStep(
            &eqa,
            ProofRule::ACI_NORM,
            &[],
            std::slice::from_ref(&eqa),
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdp.addStep(
            eq,
            ProofRule::TRANS,
            &[res, eqa.clone()],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        true
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_QUANT_MERGE_PRENEX.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The rewrite proven by
    /// ProofRewriteRule::MACRO_QUANT_MERGE_PRENEX.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofMacroQuantMergePrenex(&self, cdp: &CDProof, eq: &Node) -> bool {
        let rr = self.env().getRewriter();
        let mut qm = rr.rewriteViaRule(ProofRewriteRule::QUANT_MERGE_PRENEX, &Node::from(&eq[0]));
        let mut transEq: Vec<Node> = Vec::new();
        if !qm.isNull() {
            let equiv = eq[0].eqNode(&qm);
            cdp.addTheoryRewriteStep(
                &equiv,
                ProofRewriteRule::QUANT_MERGE_PRENEX,
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            transEq.push(equiv);
        } else {
            qm = Node::from(&eq[0]);
        }
        if qm == eq[1] {
            return true;
        }
        // if variables were duplicated, remove them with QUANT_UNUSED_VARS
        let qmu = rr.rewriteViaRule(ProofRewriteRule::QUANT_UNUSED_VARS, &qm);
        if qmu.isNull() {
            DebugUnhandled!();
            return false;
        }
        let equiv2 = qm.eqNode(&qmu);
        cdp.addTheoryRewriteStep(
            &equiv2,
            ProofRewriteRule::QUANT_UNUSED_VARS,
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        transEq.push(equiv2);
        if qmu != eq[1] {
            // May be we removed too many variables, in this case we do the same
            // removal for the opposite side, which should give the same result.
            let qmu2 = rr.rewriteViaRule(ProofRewriteRule::QUANT_UNUSED_VARS, &Node::from(&eq[1]));
            if qmu2 != qmu {
                DebugUnhandled!();
                return false;
            }
            let equiv3 = eq[1].eqNode(&qmu2);
            cdp.addTheoryRewriteStep(
                &equiv3,
                ProofRewriteRule::QUANT_UNUSED_VARS,
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let equiv3s = qmu2.eqNode(&eq[1]);
            cdp.addStep(
                &equiv3s,
                ProofRule::SYMM,
                &[equiv3],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            transEq.push(equiv3s);
        }
        if transEq.len() > 1 {
            cdp.addStep(
                eq,
                ProofRule::TRANS,
                &transEq,
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        true
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_QUANT_PRENEX.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The rewrite proven by
    /// ProofRewriteRule::MACRO_QUANT_PRENEX.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofMacroQuantPrenex(&self, cdp: &CDProof, eq: &Node) -> bool {
        let nm = self.base.nodeManager();
        Assert!(eq[0].getKind() == Kind::FORALL);
        Assert!(eq[1].getKind() == Kind::FORALL);
        let body1 = Node::from(&eq[0][1]);
        let mut body2 = Node::from(&eq[1][1]);
        // take the prenexed variables
        let nvars1 = eq[0][0].getNumChildren();
        let newVars: Vec<Node> = eq[1][0].begin().skip(nvars1).map(Node::from).collect();
        Assert!(!newVars.is_empty());
        let bvl = nm.mkNode(Kind::BOUND_VAR_LIST, &newVars);
        body2 = nm.mkNode(Kind::FORALL, (bvl, body2));
        let beq = body1.eqNode(&body2);
        // We set up the elaboration as follows:
        //
        // F = forall Y. G
        // ------------------------------- CONG ------------------------ MERGE_PRENEX
        // forall X. F = forall X. forall Y. G   forall X. forall Y. G = forall XY. G
        // --------------------------------------------------------------- TRANS
        // forall X. F = forall XY. G
        //
        // where the free assumption can be proven by miniscoping. Note that the
        // instantiation attributes of forall X. F, if any, are carried by the
        // CONG step and dropped by the MERGE_PRENEX step.
        let eqq = proof_node_algorithm::proveCong(
            &self.env(),
            cdp,
            &Node::from(&eq[0]),
            &[Node::null(), beq.clone()],
        );
        if eqq.isNull() {
            return false;
        }
        let umergeq = Node::from(&eqq[1]);
        let rr = self.env().getRewriter();
        let mergeq = rr.rewriteViaRule(ProofRewriteRule::QUANT_MERGE_PRENEX, &umergeq);
        if mergeq != eq[1] {
            return false;
        }
        let eqq2 = umergeq.eqNode(&mergeq);
        cdp.addTheoryRewriteStep(
            &eqq2,
            ProofRewriteRule::QUANT_MERGE_PRENEX,
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdp.addStep(
            eq,
            ProofRule::TRANS,
            &[eqq, eqq2],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        // add the symmetry of the equality to the process vector, we will recursively
        // prove it via miniscoping steps below.
        let eqqrs = body2.eqNode(&body1);
        let mut toProcess: Vec<Node> = vec![eqqrs.clone()];
        let mut processed: HashSet<Node> = HashSet::default();
        // Adds a proof of eqc, an equality between quantified formulas that are
        // equivalent up to renaming variables. The right hand side may additionally
        // have unused variables and instantiation attributes, which were dropped when
        // prenexing.
        let addAlphaEquivSubgoal = |eqc: &Node| {
            let buv = rr.rewriteViaRule(ProofRewriteRule::QUANT_UNUSED_VARS, &Node::from(&eqc[1]));
            if buv.isNull() || buv.getKind() != Kind::FORALL {
                // just add subgoal, likely alpha equivalence
                cdp.addTrustedStep(
                    eqc,
                    TrustId::MACRO_THEORY_REWRITE_RCONS,
                    &[],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                return;
            }
            let eqa = eqc[0].eqNode(&buv);
            cdp.addTrustedStep(
                &eqa,
                TrustId::MACRO_THEORY_REWRITE_RCONS,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let equv = eqc[1].eqNode(&buv);
            cdp.addTheoryRewriteStep(
                &equv,
                ProofRewriteRule::QUANT_UNUSED_VARS,
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let equvs = buv.eqNode(&eqc[1]);
            cdp.addStep(
                &equvs,
                ProofRule::SYMM,
                &[equv],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            cdp.addStep(
                eqc,
                ProofRule::TRANS,
                &[eqa, equvs],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        };
        while let Some(currEq) = toProcess.pop() {
            if !processed.insert(currEq.clone()) {
                continue;
            }
            if currEq[0].getKind() == Kind::FORALL && currEq[1].getKind() == Kind::FORALL {
                // This is the case when we prenexed a quantified formula directly,
                // e.g. forall X. forall Y. G, where the outer one has attributes.
                addAlphaEquivSubgoal(&currEq);
                continue;
            }
            if currEq[0].getKind() != Kind::FORALL {
                return false;
            }
            let bk = currEq[0][1].getKind();
            let prr = if bk == Kind::ITE {
                ProofRewriteRule::QUANT_MINISCOPE_ITE
            } else if bk == Kind::OR {
                ProofRewriteRule::QUANT_MINISCOPE_OR
            } else {
                ProofRewriteRule::QUANT_MINISCOPE_AND
            };
            let mut body2ms = rr.rewriteViaRule(prr, &Node::from(&currEq[0]));
            let eqqm;
            if body2ms.isNull() {
                // May have to remove unused variables. This is in rare cases where
                // we simultaneously prenex variables from different branches of an ITE.
                let ceuv =
                    rr.rewriteViaRule(ProofRewriteRule::QUANT_UNUSED_VARS, &Node::from(&currEq[0]));
                if !ceuv.isNull() {
                    body2ms = rr.rewriteViaRule(prr, &ceuv);
                }
                if body2ms.isNull() {
                    return false;
                }
                let eqce = currEq[0].eqNode(&ceuv);
                cdp.addTheoryRewriteStep(
                    &eqce,
                    ProofRewriteRule::QUANT_UNUSED_VARS,
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                let eqqm1 = ceuv.eqNode(&body2ms);
                cdp.addTheoryRewriteStep(&eqqm1, prr, false, CDPOverwrite::ASSUME_ONLY);
                eqqm = currEq[0].eqNode(&body2ms);
                cdp.addStep(
                    &eqqm,
                    ProofRule::TRANS,
                    &[eqce, eqqm1],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            } else {
                eqqm = currEq[0].eqNode(&body2ms);
                cdp.addTheoryRewriteStep(&eqqm, prr, false, CDPOverwrite::ASSUME_ONLY);
            }
            if body2ms != currEq[1] {
                if body2ms.getKind() != currEq[1].getKind()
                    || body2ms.getNumChildren() != currEq[1].getNumChildren()
                {
                    return false;
                }
                // We may have used alpha equivalence to rename variables, thus we
                // introduce a CONG step where children that are disequal are given as
                // subgoals.
                let mut cpremises = Vec::new();
                for i in 0..body2ms.getNumChildren() {
                    let eqc = body2ms[i].eqNode(&currEq[1][i]);
                    cpremises.push(eqc.clone());
                    if eqc[0] == eqc[1] {
                        cdp.addStep(
                            &eqc,
                            ProofRule::REFL,
                            &[],
                            &[Node::from(&eqc[0])],
                            false,
                            CDPOverwrite::ASSUME_ONLY,
                        );
                        continue;
                    }
                    if eqc[1].getKind() == Kind::FORALL {
                        addAlphaEquivSubgoal(&eqc);
                        continue;
                    }
                    // maybe the result of QUANT_UNUSED_VARS?
                    let buv = rr
                        .rewriteViaRule(ProofRewriteRule::QUANT_UNUSED_VARS, &Node::from(&eqc[0]));
                    if buv == eqc[1] {
                        cdp.addTheoryRewriteStep(
                            &eqc,
                            ProofRewriteRule::QUANT_UNUSED_VARS,
                            false,
                            CDPOverwrite::ASSUME_ONLY,
                        );
                        continue;
                    }
                    // otherwise recursely prove
                    toProcess.push(eqc);
                }
                let mut cargs = Vec::new();
                let cr = getCongRule(&body2ms, &mut cargs);
                let eqqb = body2ms.eqNode(&currEq[1]);
                cdp.addStep(
                    &eqqb,
                    cr,
                    &cpremises,
                    &cargs,
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                cdp.addStep(
                    &currEq,
                    ProofRule::TRANS,
                    &[eqqm, eqqb],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            }
        }
        cdp.addStep(
            &beq,
            ProofRule::SYMM,
            &[eqqrs],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        true
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_QUANT_PARTITION_CONNECTED_FV.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The rewrite proven by
    /// ProofRewriteRule::MACRO_QUANT_PARTITION_CONNECTED_FV.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofMacroQuantPartitionConnectedFv(&self, cdp: &CDProof, eq: &Node) -> bool {
        let nm = self.base.nodeManager();
        let mut q = Node::from(&eq[0]);
        Assert!(q.getKind() == Kind::FORALL);
        let origBody = Node::from(&q[1]);
        let mut newBodyDisj: Vec<Node> = Vec::new();
        Assert!(eq[1].getKind() == Kind::OR);
        let mut newVars: Vec<Node> = Vec::new();
        for d in eq[1].begin() {
            if d.getKind() == Kind::FORALL {
                // Corner case: if a nested quantified formula, it may have no relation
                // to the original, in which case we treat it as a standalone literal.
                // We use hasSubterm to check for this.
                if !hasSubterm(&origBody, d, None) {
                    newBodyDisj.push(Node::from(&d[1]));
                    for v in d[0].begin() {
                        if !newVars.iter().any(|nv| *nv == *v) {
                            newVars.push(Node::from(v));
                        } else {
                            // variable was repeated
                            DebugUnhandled!();
                            return false;
                        }
                    }
                    continue;
                }
            }
            // handle the case where there are no variables from the original
            newBodyDisj.push(Node::from(d));
        }
        let mut transEq: Vec<Node> = Vec::new();
        // To prove (forall X F) = (forall X1 F1) or ... or (forall Xn Fn),
        // we first remove variables and reorder to ensure that X = X1 ... Xn.
        if newVars.len() < q[0].getNumChildren() {
            let rr = self.env().getRewriter();
            let uq = rr.rewriteViaRule(ProofRewriteRule::QUANT_UNUSED_VARS, &q);
            if uq.isNull() {
                return false;
            }
            let eqqu = q.eqNode(&uq);
            if !cdp.addTheoryRewriteStep(
                &eqqu,
                ProofRewriteRule::QUANT_UNUSED_VARS,
                false,
                CDPOverwrite::ASSUME_ONLY,
            ) {
                DebugUnhandled!();
                return false;
            }
            transEq.push(eqqu);
            q = uq;
        }
        let newVarList = nm.mkNode(Kind::BOUND_VAR_LIST, &newVars);
        if newVarList != q[0] {
            let rq = nm.mkNode(Kind::FORALL, (newVarList, q[1].clone()));
            let eqqr = q.eqNode(&rq);
            if !cdp.addStep(
                &eqqr,
                ProofRule::QUANT_VAR_REORDERING,
                &[],
                std::slice::from_ref(&eqqr),
                false,
                CDPOverwrite::ASSUME_ONLY,
            ) {
                DebugUnhandled!();
                return false;
            }
            transEq.push(eqqr);
            q = rq;
        }
        let newBody = nm.mkOr(&newBodyDisj);
        let eqb = origBody.eqNode(&newBody);
        // We now prove
        //   (forall X F) = (forall X F1 or ... or Fn)
        if !cdp.addStep(
            &eqb,
            ProofRule::ACI_NORM,
            &[],
            std::slice::from_ref(&eqb),
            false,
            CDPOverwrite::ASSUME_ONLY,
        ) {
            DebugUnhandled!();
            return false;
        }
        let newQuant = nm.mkNode(Kind::FORALL, (q[0].clone(), newBody));
        let mut cargs = Vec::new();
        let cr = getCongRule(&q, &mut cargs);
        let eqq = q.eqNode(&newQuant);
        cdp.addStep(&eqq, cr, &[eqb], &cargs, false, CDPOverwrite::ASSUME_ONLY);
        transEq.push(eqq);
        let eqq2 = newQuant.eqNode(&eq[1]);
        // Then prove
        //   (forall X F1 or ... or Fn) = (forall X1 F1) or ... or (forall Xn Fn)
        // via ProofRewriteRule::QUANT_MINISCOPE_OR.
        if !cdp.addTheoryRewriteStep(
            &eqq2,
            ProofRewriteRule::QUANT_MINISCOPE_OR,
            false,
            CDPOverwrite::ASSUME_ONLY,
        ) {
            DebugUnhandled!();
            return false;
        }
        transEq.push(eqq2);
        cdp.addStep(
            eq,
            ProofRule::TRANS,
            &transEq,
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        true
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_QUANT_AGG_MINISCOPE.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The rewrite proven by
    /// ProofRewriteRule::MACRO_QUANT_AGG_MINISCOPE.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofMacroQuantAggMiniscope(&self, cdp: &CDProof, eq: &Node) -> bool {
        Assert!(eq[0].getKind() == Kind::FORALL);
        let res = self.proveQuantAggMiniscope(cdp, &Node::from(&eq[0]));
        if res != eq[1] {
            DebugUnhandled!(
                "Failed ensureProofMacroQuantAggMiniscope {}, got {}",
                eq.toString(),
                res.toString()
            );
            return false;
        }
        true
    }

    /// Helper for ensureProofMacroQuantAggMiniscope. Let q be a quantified
    /// formula (forall X F), possibly with an annotation, and let R be the result
    /// of aggressive miniscoping on it. If a split is computed for q by
    /// QuantifiersRewriter::getAggressiveMiniscopeSplit, with variables
    /// Y, X1, X2 and disjuncts L, F1, F2 of F, this adds to cdp the proof:
    ///
    ///  ------------ QUANT_VAR_REORDERING
    ///  (= q Q1)         (= Q1 Q2)          (= Q2 R)
    ///  -------------------------------------------- TRANS
    ///                    (= q R)
    ///
    /// where Q1 is (forall (Y X1 X2) F), Q2 is (forall Y (forall (X1 X2) F)),
    /// (= Q1 Q2) is proven by QUANT_MERGE_PRENEX and SYMM, and (= Q2 R) is
    /// proven by CONG from (= B K'), which is proven by:
    ///
    ///  -------- ACI_NORM
    ///  (= F F')                                     P1         P2
    ///  -------- CONG  -------- QUANT_MINISCOPE_OR  ---------  ---------
    ///  (= B B')       (= B' K)                     (= M1 R1)  (= M2 R2)
    ///                                              -------------------- CONG
    ///                                                    (= K K')
    ///  ---------------------------------------------------------------- TRANS
    ///                             (= B K')
    ///
    /// where B is (forall (X1 X2) F), B' is (forall (X1 X2) F'), F' is
    /// (or L (or F1) (or F2)), Mi is (forall Xi (or Fi)), K is (or L M1 M2),
    /// K' is (or L R1 R2), and Pi is the proof of (= Mi Ri) added by a recursive
    /// call to this method. Steps that are reflexive are omitted, the
    /// quantification on Y is omitted if Y is empty, and M2, R2 are omitted if
    /// X2 is empty. If no split is computed, q is returned and no proof is
    /// added.
    ///
    /// @param cdp The proof to add to.
    /// @param q The quantified formula.
    /// @return The result R of aggressive miniscoping on q, or null if we failed
    /// to add a proof of (= q R).
    fn proveQuantAggMiniscope(&self, cdp: &CDProof, q: &Node) -> Node {
        let nm = self.base.nodeManager();
        let rr = self.env().getRewriter();
        let qrew = QuantifiersRewriter::new(&nm, &self.env().getOptions());
        let args: Vec<Node> = q[0].begin().map(Node::from).collect();
        let body = Node::from(&q[1]);
        let (mut qvsh, mut qlitsh, mut qvl1, mut qlit1, mut qvl2, mut qlit2) = (
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        if !qrew.getAggressiveMiniscopeSplit(
            &args,
            &body,
            &mut qvsh,
            &mut qlitsh,
            &mut qvl1,
            &mut qlit1,
            &mut qvl2,
            &mut qlit2,
        ) {
            return q.clone();
        }
        let mut transEq: Vec<Node> = Vec::new();
        // reorder the variables to Y X1 X2, which also drops the annotation of q
        let mut rvars: Vec<Node> = qvsh.clone();
        rvars.extend(qvl1.iter().cloned());
        rvars.extend(qvl2.iter().cloned());
        let rq = nm.mkNode(
            Kind::FORALL,
            (nm.mkNode(Kind::BOUND_VAR_LIST, &rvars), body.clone()),
        );
        if rq != *q {
            let eqr = q.eqNode(&rq);
            if !cdp.addStep(
                &eqr,
                ProofRule::QUANT_VAR_REORDERING,
                &[],
                std::slice::from_ref(&eqr),
                false,
                CDPOverwrite::ASSUME_ONLY,
            ) {
                DebugUnhandled!();
                return Node::null();
            }
            transEq.push(eqr);
        }
        let mut ivars: Vec<Node> = qvl1.clone();
        ivars.extend(qvl2.iter().cloned());
        let ibvl = nm.mkNode(Kind::BOUND_VAR_LIST, &ivars);
        let iq = nm.mkNode(Kind::FORALL, (&ibvl, &body));
        let mut sbvl = Node::null();
        if !qvsh.is_empty() {
            // (forall Y (forall X1X2 F)) = (forall (Y X1 X2) F) by QUANT_MERGE_PRENEX
            sbvl = nm.mkNode(Kind::BOUND_VAR_LIST, &qvsh);
            let nq = nm.mkNode(Kind::FORALL, (&sbvl, &iq));
            let eqm = nq.eqNode(&rq);
            if rr.rewriteViaRule(ProofRewriteRule::QUANT_MERGE_PRENEX, &nq) != rq {
                DebugUnhandled!();
                return Node::null();
            }
            cdp.addTheoryRewriteStep(
                &eqm,
                ProofRewriteRule::QUANT_MERGE_PRENEX,
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let eqms = rq.eqNode(&nq);
            cdp.addStep(
                &eqms,
                ProofRule::SYMM,
                &[eqm],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            transEq.push(eqms);
        }
        // prove (forall X1X2 F) = (or L R1 R2)
        let mut itransEq: Vec<Node> = Vec::new();
        let mut ndisj: Vec<Node> = qlitsh.clone();
        let mut mdisj: Vec<Node> = qlitsh.clone();
        let pvars: [&Vec<Node>; 2] = [&qvl1, &qvl2];
        let plits: [&Vec<Node>; 2] = [&qlit1, &qlit2];
        for (pvar, plit) in pvars.into_iter().zip(plits) {
            if plit.is_empty() {
                continue;
            }
            let n = if plit.len() == 1 {
                plit[0].clone()
            } else {
                nm.mkNode(Kind::OR, plit)
            };
            ndisj.push(n.clone());
            let bvl = nm.mkNode(Kind::BOUND_VAR_LIST, pvar);
            mdisj.push(nm.mkNode(Kind::FORALL, (bvl, n)));
        }
        let nbody = nm.mkNode(Kind::OR, &ndisj);
        let mut niq = iq.clone();
        if nbody != body {
            let eqb = body.eqNode(&nbody);
            if !cdp.addStep(
                &eqb,
                ProofRule::ACI_NORM,
                &[],
                std::slice::from_ref(&eqb),
                false,
                CDPOverwrite::ASSUME_ONLY,
            ) {
                DebugUnhandled!();
                return Node::null();
            }
            niq = nm.mkNode(Kind::FORALL, (&ibvl, &nbody));
            let mut cargs = Vec::new();
            let cr = getCongRule(&iq, &mut cargs);
            let eqi = iq.eqNode(&niq);
            cdp.addStep(&eqi, cr, &[eqb], &cargs, false, CDPOverwrite::ASSUME_ONLY);
            itransEq.push(eqi);
        }
        let mq = nm.mkNode(Kind::OR, &mdisj);
        if rr.rewriteViaRule(ProofRewriteRule::QUANT_MINISCOPE_OR, &niq) != mq {
            DebugUnhandled!();
            return Node::null();
        }
        let eqmq = niq.eqNode(&mq);
        cdp.addTheoryRewriteStep(
            &eqmq,
            ProofRewriteRule::QUANT_MINISCOPE_OR,
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        itransEq.push(eqmq);
        // recursively miniscope the disjuncts M1 and M2
        let mut premises: Vec<Node> = Vec::new();
        let mut rdisj: Vec<Node> = Vec::new();
        for (i, d) in mdisj.iter().enumerate() {
            let mut r = d.clone();
            if i >= qlitsh.len() {
                r = self.proveQuantAggMiniscope(cdp, d);
                if r.isNull() {
                    return r;
                }
            }
            let eqd = d.eqNode(&r);
            if r == *d {
                cdp.addStep(
                    &eqd,
                    ProofRule::REFL,
                    &[],
                    std::slice::from_ref(d),
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            }
            premises.push(eqd);
            rdisj.push(r);
        }
        let mut res = nm.mkNode(Kind::OR, &rdisj);
        if res != mq {
            let mut cargs = Vec::new();
            let cr = getCongRule(&mq, &mut cargs);
            let eqc = mq.eqNode(&res);
            cdp.addStep(
                &eqc,
                cr,
                &premises,
                &cargs,
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            itransEq.push(eqc);
        }
        let ieq = iq.eqNode(&res);
        if itransEq.len() > 1 {
            cdp.addStep(
                &ieq,
                ProofRule::TRANS,
                &itransEq,
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        if !qvsh.is_empty() {
            // conclude (forall Y (forall X1X2 F)) = (forall Y (or L R1 R2))
            let nq = nm.mkNode(Kind::FORALL, (&sbvl, &iq));
            res = nm.mkNode(Kind::FORALL, (&sbvl, &res));
            let mut cargs = Vec::new();
            let cr = getCongRule(&nq, &mut cargs);
            let eqc = nq.eqNode(&res);
            cdp.addStep(&eqc, cr, &[ieq], &cargs, false, CDPOverwrite::ASSUME_ONLY);
            transEq.push(eqc);
        } else {
            transEq.push(ieq);
        }
        if transEq.len() > 1 {
            cdp.addStep(
                &q.eqNode(&res),
                ProofRule::TRANS,
                &transEq,
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        res
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_QUANT_VAR_ELIM_EQ.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The rewrite proven by
    /// ProofRewriteRule::MACRO_QUANT_VAR_ELIM_EQ.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofMacroQuantVarElimEq(&self, cdp: &CDProof, eq: &Node) -> bool {
        let q = Node::from(&eq[0]);
        Assert!(q.getKind() == Kind::FORALL);
        let mut args: Vec<Node> = q[0].begin().map(Node::from).collect();
        let mut vars: Vec<Node> = Vec::new();
        let mut subs: Vec<Node> = Vec::new();
        let mut lits: Vec<Node> = Vec::new();
        let nm = self.base.nodeManager();
        let qrew = QuantifiersRewriter::new(&nm, &self.env().getOptions());
        if !qrew.getVarElim(
            &Node::from(&q[1]),
            &mut args,
            &mut vars,
            &mut subs,
            &mut lits,
            Some(cdp),
        ) {
            // if we fail here, the variable elimination may have corresponded
            // to one where proofs cannot be replayed, e.g. if varElimEntEq is true.
            return false;
        }
        if args.len() != q[0].getNumChildren() - 1 {
            // should have eliminated exactly one variable
            DebugUnhandled!();
            return false;
        }
        Assert!(vars.len() == 1);
        // From call to getVarElim, we have a proof of lits[0] = (vars[0] = subs[0]).
        // merge prenex in reverse to handle the other irrelevant variables first
        let body1;
        let body2;
        if eq[1].getKind() == Kind::FORALL {
            body1 = nm.mkNode(
                Kind::FORALL,
                (nm.mkNode(Kind::BOUND_VAR_LIST, &vars[0]), q[1].clone()),
            );
            let mut transEq: Vec<Node> = Vec::new();
            let unmergeQ = nm.mkNode(Kind::FORALL, (eq[1][0].clone(), body1.clone()));
            let mergeQ;
            let q0v = &q[0];
            if vars[0] != q0v[q0v.getNumChildren() - 1] {
                // use reordering if the eliminated variable is not the last one
                let mut mvars: Vec<Node> = eq[1][0].begin().map(Node::from).collect();
                mvars.push(vars[0].clone());
                mergeQ = nm.mkNode(
                    Kind::FORALL,
                    (nm.mkNode(Kind::BOUND_VAR_LIST, &mvars), q[1].clone()),
                );
                let eqq = q.eqNode(&mergeQ);
                cdp.addStep(
                    &eqq,
                    ProofRule::QUANT_VAR_REORDERING,
                    &[],
                    std::slice::from_ref(&eqq),
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                transEq.push(eqq);
            } else {
                mergeQ = q.clone();
            }
            let eqq2s = unmergeQ.eqNode(&mergeQ);
            cdp.addTheoryRewriteStep(
                &eqq2s,
                ProofRewriteRule::QUANT_MERGE_PRENEX,
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let eqq2 = mergeQ.eqNode(&unmergeQ);
            cdp.addStep(
                &eqq2,
                ProofRule::SYMM,
                &[eqq2s],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            transEq.push(eqq2);
            body2 = Node::from(&eq[1][1]);
            let mut cargs = Vec::new();
            let cr = getCongRule(&unmergeQ, &mut cargs);
            let beq = body1.eqNode(&body2);
            let eqq3 = unmergeQ.eqNode(&eq[1]);
            cdp.addStep(&eqq3, cr, &[beq], &cargs, false, CDPOverwrite::ASSUME_ONLY);
            transEq.push(eqq3);
            cdp.addStep(
                eq,
                ProofRule::TRANS,
                &transEq,
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        } else {
            body1 = Node::from(&eq[0]);
            body2 = Node::from(&eq[1]);
        }
        // we now have proven forall Y1 x Y2. F = forall Y1 Y2. F *sigma is a
        // consequence of forall x. F = F * sigma, now prove the latter equality.
        Assert!(body1.getKind() == Kind::FORALL);
        let eqLit = vars[0].eqNode(&subs[0]).notNode();
        let lit = lits[0].negate();
        // add a copy of the equality literal and prove it is redundant with ACI_NORM
        let mut disj: Vec<Node> = vec![lit.clone()];
        if body1[1].getKind() == Kind::OR {
            disj.extend(body1[1].begin().map(Node::from));
        } else {
            disj.push(Node::from(&body1[1]));
        }
        let body1r = nm.mkOr(&disj);
        disj[0] = eqLit.clone();
        let body1re = nm.mkOr(&disj);
        let mut transEqBody: Vec<Node> = Vec::new();
        let mut eqBody = body1[1].eqNode(&body1r);
        cdp.addStep(
            &eqBody,
            ProofRule::ACI_NORM,
            &[],
            std::slice::from_ref(&eqBody),
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        transEqBody.push(eqBody.clone());
        if eqLit != lit {
            let litdn = lits[0].notNode();
            // prove congruence over NOT
            let mut litEquiv = litdn[0].eqNode(&eqLit[0]);
            self.proveCong(cdp, &litdn, &[litEquiv]);
            litEquiv = litdn.eqNode(&eqLit);
            // handle double negation
            if litdn != lit {
                let eqdn = lit.eqNode(&litdn);
                cdp.addTrustedStep(
                    &eqdn,
                    TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
                    &[],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                let litEquiv2 = lit.eqNode(&eqLit);
                cdp.addStep(
                    &litEquiv2,
                    ProofRule::TRANS,
                    &[eqdn, litEquiv],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                litEquiv = litEquiv2;
            }
            // prove congruence over OR
            self.proveCong(cdp, &body1r, &[litEquiv]);
            let eqbr = body1r.eqNode(&body1re);
            transEqBody.push(eqbr);
            eqBody = body1[1].eqNode(&body1re);
        }
        if transEqBody.len() > 1 {
            cdp.addStep(
                &eqBody,
                ProofRule::TRANS,
                &transEqBody,
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        // We've now proven that (or (not (= x t)) F) is equivalent to F, we can
        // forall x. F =
        // forall x. (or (not (= x t)) F) =
        // F * { x -> t }
        // where the latter equality is proven by QUANT_VAR_ELIM_EQ.
        let mut finalTransEq: Vec<Node> = Vec::new();
        let mut cargs = Vec::new();
        let cr = getCongRule(&body1, &mut cargs);
        let body1p = nm.mkNode(Kind::FORALL, (body1[0].clone(), body1re));
        let mut eqq = body1.eqNode(&body1p);
        cdp.addStep(
            &eqq,
            cr,
            &[eqBody],
            &cargs,
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        finalTransEq.push(eqq);
        eqq = body1p.eqNode(&body2);
        if !self.doTheoryRewrite(cdp, &eqq, ProofRewriteRule::QUANT_VAR_ELIM_EQ) {
            return false;
        }
        finalTransEq.push(eqq);
        let beq = body1.eqNode(&body2);
        cdp.addStep(
            &beq,
            ProofRule::TRANS,
            &finalTransEq,
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        true
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_QUANT_VAR_ELIM_INEQ.
    ///
    /// The variable x is eliminated by introducing a guard (not (= x t)), where
    /// t is a term that falsifies all literals containing x, and then applying
    /// ProofRewriteRule::QUANT_VAR_ELIM_EQ. The proof does not introduce
    /// assumptions, since the quantified formula may contain free variables.
    ///
    /// Below, RCONS denotes a trusted step with id
    /// TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE, which is later justified by
    /// RARE reconstruction, and QUANT_MINISCOPE_AND, QUANT_MINISCOPE_OR,
    /// QUANT_VAR_ELIM_EQ and QUANT_MERGE_PRENEX denote ProofRule::THEORY_REWRITE
    /// steps for the corresponding ProofRewriteRule.
    ///
    /// Single variable case. Here eq is (= Q0 false), where Q0 is
    /// (forall ((x T)) (or L1 ... Lk)), whose body is just L1 if k = 1. If k > 1,
    /// a proof P_norm of (= Q0 Q) is first built by congruence over RCONS steps,
    /// where Q is (forall ((x T)) F), F is (=> (and N1 ... Nk) false), and each
    /// Ni is (not Li) normalized to a bound or disequality on x. If k = 1, Q is
    /// Q0 and F is L1. With g := (= x t), I := F{x->t}, and
    ///
    /// ```text
    ///   C  := (and (not g) g)        D1 := (or (not g) F)    D2 := (or g F)
    ///   Q1 := (forall ((x T)) D1)    Q2 := (forall ((x T)) D2)
    ///   Q' := (forall ((x T)) (and D1 D2))
    ///   A  := (and Q1 Q2)            A' := (and false Q2)
    /// ```
    ///
    /// the proof of (= Q false) is
    ///
    /// ```text
    ///     P1        P2        P3         P4
    ///  --------  --------  --------  ------------
    ///  (= Q Q')  (= Q' A)  (= A A')  (= A' false)
    ///  -------------------------------------------- TRANS
    ///                  (= Q false)
    /// ```
    ///
    /// which, if k > 1, is combined with P_norm via TRANS to conclude eq. The
    /// subproofs are
    ///
    /// ```text
    ///  P1:
    ///  ----------- RCONS  ------- REFL
    ///  (= C false)        (= F F)
    ///  -------------------------- NARY_CONG  ------------------ ACI_NORM
    ///  (= (or C F) (or false F))             (= (or false F) F)
    ///  -------------------------------------------------------- TRANS
    ///               (= (or C F) F)
    ///             ---------------- SYMM  ------------------------ RCONS
    ///              (= F (or C F))        (= (or C F) (and D1 D2))
    ///             ----------------------------------------------- TRANS
    ///                            (= F (and D1 D2))
    ///                           ------------------- CONG
    ///                                (= Q Q')
    ///
    ///  P2: -------- QUANT_MINISCOPE_AND      P4: ------------ ABSORB
    ///      (= Q' A)                              (= A' false)
    ///
    ///  P3:                           P_false
    ///  -------- QUANT_VAR_ELIM_EQ  -----------
    ///  (= Q1 I)                    (= I false)
    ///  --------------------------------------- TRANS  --------- REFL
    ///                (= Q1 false)                     (= Q2 Q2)
    ///  -------------------------------------------------------- NARY_CONG
    ///                          (= A A')
    /// ```
    ///
    /// where P_false is a single RCONS step if k = 1. Otherwise I is (=> N false)
    /// with N := (and N1{x->t} ... Nk{x->t}), and P_false is
    ///
    /// ```text
    ///   P_N1 ... P_Nk
    ///  --------------- AND_INTRO
    ///         N
    ///  --------------- TRUE_INTRO  --------------- REFL
    ///    (= N true)                (= false false)
    ///  ------------------------------------------- CONG  ------------- EVALUATE
    ///                (= I IMP)                           (= IMP false)
    ///  ----------------------------------------------------------------- TRANS
    ///                             (= I false)
    /// ```
    ///
    /// where IMP := (=> true false), and each P_Ni proves Ni{x->t} from RCONS
    /// steps on the ite structure of t, combined via proveTransIneq and
    /// proveIneqWeaken.
    ///
    /// Multiple variable case. Here eq is (= L R) with L := (forall Z G) and
    /// R := (forall Y K), where x is the first variable of Z not in Y, K is the
    /// disjunction of the literals of G kept in R (false if none), and E is the
    /// disjunction of the remaining literals of G. With H := (forall ((x T)) G),
    /// the proof of (= H K) is
    ///
    /// ```text
    ///     M1        M2         M3         M4
    ///  --------  ---------  ---------  --------
    ///  (= H H1)  (= H1 EK)  (= EK FK)  (= FK K)
    ///  ---------------------------------------- TRANS
    ///                  (= H K)
    /// ```
    ///
    /// where H1 := (forall ((x T)) (or E K)), HE := (forall ((x T)) E),
    /// EK := (or HE K), FK := (or false K), and
    ///
    /// ```text
    ///  M1: -------------- ACI_NORM     M3:   P_base
    ///      (= G (or E K))                 ------------  ------- REFL
    ///      -------------- CONG            (= HE false)  (= K K)
    ///         (= H H1)                    --------------------- NARY_CONG
    ///                                           (= EK FK)
    ///
    ///  M2: --------- QUANT_MINISCOPE_OR  M4: -------- RCONS
    ///      (= H1 EK)                         (= FK K)
    /// ```
    ///
    /// Here P_base is the proof of (= HE false) given by the single variable
    /// case. The variables Y are free in HE, hence that proof must not introduce
    /// assumptions. M1 is omitted if G is (or E K). If no literal of G is kept,
    /// then K is false, E is G and HE is H, so P_base already proves (= H K) and
    /// the TRANS step above is not recorded, since CDProof does not overwrite an
    /// existing proof. Finally, with HY := (forall Y H) and H' the result of
    /// merging the quantifier prefixes of HY, eq is concluded by
    ///
    /// ```text
    ///                                 --------- QUANT_MERGE_PRENEX
    ///                                 (= HY H')       (= H K)
    ///  -------- QUANT_VAR_REORDERING  --------- SYMM  --------- CONG
    ///  (= L H')                       (= H' HY)       (= HY R)
    ///  -------------------------------------------------------- TRANS
    ///                          (= L R)
    /// ```
    ///
    /// where the QUANT_VAR_REORDERING step is omitted if L is H'.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The rewrite proven by
    /// ProofRewriteRule::MACRO_QUANT_VAR_ELIM_INEQ.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofMacroQuantVarElimIneq(&self, cdp: &CDProof, eq: &Node) -> bool {
        // get info on the right hand side
        let mut varsRhs: HashSet<Node> = HashSet::default();
        let mut litsRhs: Vec<Node> = Vec::new();
        let mut body = Node::from(&eq[1]);
        if eq[1].getKind() == Kind::FORALL {
            varsRhs.extend(eq[1][0].begin().map(Node::from));
            body = Node::from(&eq[1][1]);
        }
        if body.getKind() == Kind::OR {
            litsRhs.extend(body.begin().map(Node::from));
        } else if !body.isConst() {
            litsRhs.push(body.clone());
        }
        // determine the variable that was eliminated
        Assert!(eq[0].getKind() == Kind::FORALL);
        let mut elimVar = Node::null();
        for v in eq[0][0].begin() {
            let v = Node::from(v);
            if !varsRhs.contains(&v) {
                elimVar = v;
                break;
            }
        }
        if elimVar.isNull() {
            return false;
        }
        let mut elimLits: Vec<Node> = Vec::new();
        let mut keepLits: Vec<Node> = Vec::new();
        if eq[0][1].getKind() == Kind::OR {
            for lit in eq[0][1].begin() {
                let lit = Node::from(lit);
                if !litsRhs.contains(&lit) {
                    elimLits.push(lit);
                } else {
                    keepLits.push(lit);
                }
            }
        } else {
            Assert!(litsRhs.is_empty());
            elimLits.push(Node::from(&eq[0][1]));
        }
        Assert!(!elimLits.is_empty());
        let nm = self.base.nodeManager();
        let nvars = eq[0][0].getNumChildren();
        if nvars > 1 || !keepLits.is_empty() {
            // We first prove (forall x F) = G, where x is the eliminated variable and
            // G is the disjunction of the kept literals, by miniscoping and a
            // recursive call to this method. If there are other variables Y, we then
            // add them back. Note that keepLits may be empty, e.g. for
            // forall xy. x > y ---> forall y. false
            let bvle = nm.mkNode(Kind::BOUND_VAR_LIST, &elimVar);
            let kdisj = nm.mkOr(&keepLits);
            let edisj = nm.mkOr(&elimLits);
            let lhsq = nm.mkNode(Kind::FORALL, (bvle.clone(), eq[0][1].clone()));
            let por = nm.mkNode(Kind::OR, (edisj, kdisj));
            let mut transEq: Vec<Node> = Vec::new();
            let mut lhsqg = lhsq.clone();
            if eq[0][1] != por {
                let equiv = eq[0][1].eqNode(&por);
                if !isACINorm(&Node::from(&eq[0][1]), &por) {
                    return false;
                }
                cdp.addStep(
                    &equiv,
                    ProofRule::ACI_NORM,
                    &[],
                    std::slice::from_ref(&equiv),
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                let rhsq = nm.mkNode(Kind::FORALL, (bvle, por));
                let equivc = lhsq.eqNode(&rhsq);
                let mut cargs = Vec::new();
                let cr = getCongRule(&lhsq, &mut cargs);
                cdp.addStep(
                    &equivc,
                    cr,
                    &[equiv],
                    &cargs,
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                transEq.push(equivc);
                lhsqg = rhsq;
            }
            let rr = self.env().getRewriter();
            let mq = rr.rewriteViaRule(ProofRewriteRule::QUANT_MINISCOPE_OR, &lhsqg);
            if mq.isNull() {
                return false;
            }
            Assert!(mq != lhsqg);
            let mut equiv = lhsqg.eqNode(&mq);
            cdp.addTheoryRewriteStep(
                &equiv,
                ProofRewriteRule::QUANT_MINISCOPE_OR,
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            transEq.push(equiv);
            if mq.getKind() != Kind::OR || mq.getNumChildren() != 2 {
                return false;
            }
            let qvi = rr.rewriteViaRule(
                ProofRewriteRule::MACRO_QUANT_VAR_ELIM_INEQ,
                &Node::from(&mq[0]),
            );
            if qvi.isNull() || !qvi.isConst() {
                return false;
            }
            Assert!(!*qvi.getConst::<bool>());
            let cpremises = [mq[0].eqNode(&qvi), mq[1].eqNode(&mq[1])];
            // immediately call this method again, which should not make any further
            // recursive call.
            if !self.ensureProofMacroQuantVarElimIneq(cdp, &cpremises[0]) {
                return false;
            }
            cdp.addStep(
                &cpremises[1],
                ProofRule::REFL,
                &[],
                &[Node::from(&mq[1])],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let mqf = nm.mkNode(Kind::OR, (qvi, mq[1].clone()));
            let mut cargs = Vec::new();
            let mut cr = getCongRule(&mq, &mut cargs);
            equiv = mq.eqNode(&mqf);
            cdp.addStep(
                &equiv,
                cr,
                &cpremises,
                &cargs,
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            transEq.push(equiv);
            equiv = mqf.eqNode(&mq[1]);
            cdp.addTrustedStep(
                &equiv,
                TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            transEq.push(equiv);
            let eqBody = lhsq.eqNode(&mq[1]);
            cdp.addStep(
                &eqBody,
                ProofRule::TRANS,
                &transEq,
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            if nvars == 1 {
                // no other variables, e.g. forall x. (x > y or P) ---> P
                return eqBody == *eq;
            }
            transEq.clear();
            Assert!(eq[1].getKind() == Kind::FORALL);

            // now add back outermost variables
            let bcLhs = nm.mkNode(Kind::FORALL, (eq[1][0].clone(), eqBody[0].clone()));
            let bcLhsm = rr.rewriteViaRule(ProofRewriteRule::QUANT_MERGE_PRENEX, &bcLhs);
            if bcLhsm != eq[0] {
                // likely reorder?
                equiv = eq[0].eqNode(&bcLhsm);
                if !cdp.addStep(
                    &equiv,
                    ProofRule::QUANT_VAR_REORDERING,
                    &[],
                    std::slice::from_ref(&equiv),
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                ) {
                    return false;
                }
                transEq.push(equiv);
            }
            equiv = bcLhs.eqNode(&bcLhsm);
            cdp.addTheoryRewriteStep(
                &equiv,
                ProofRewriteRule::QUANT_MERGE_PRENEX,
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            // eikon: cvc5 gives this SYMM step its own conclusion as premise
            // (see "A symmetry step is its own premise" in docs/cvc5-changes.md);
            // the premise here is the step above. CDProof has the conclusion
            // already, by symmetry of that step, so either way nothing is added.
            let equivs = bcLhsm.eqNode(&bcLhs);
            cdp.addStep(
                &equivs,
                ProofRule::SYMM,
                &[equiv],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            transEq.push(equivs);
            let bcRhs = nm.mkNode(Kind::FORALL, (eq[1][0].clone(), eqBody[1].clone()));
            if bcRhs != eq[1] {
                return false;
            }
            cargs.clear();
            cr = getCongRule(&bcLhs, &mut cargs);
            equiv = bcLhs.eqNode(&bcRhs);
            cdp.addStep(
                &equiv,
                cr,
                &[eqBody],
                &cargs,
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            transEq.push(equiv);
            cdp.addStep(
                eq,
                ProofRule::TRANS,
                &transEq,
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            return true;
        }
        // in the single variable case with no kept literals, the quantified formula
        // is equivalent to false
        let falsen = nm.mkConst(&false);
        if eq[1] != falsen {
            return false;
        }

        // find the instantiation term
        let mut normLits: Vec<Node> = Vec::new();
        let mut isUpper = true;
        let mut isUpperSet = false;
        let tcpg = TConvProofGenerator::new(&self.env(), None, None, None, None, None, None);
        let mut negLits: Vec<Node> = Vec::new();
        for lit in &elimLits {
            let negLit = lit.negate();
            negLits.push(negLit.clone());
            let pol = lit.getKind() != Kind::NOT;
            let atom = if pol {
                lit.clone()
            } else {
                Node::from(&lit[0])
            };
            // isolate
            let mut msum: BTreeMap<Node, Node> = BTreeMap::new();
            if !ArithMSum::getMonomialSumLit(&atom, &mut msum) {
                return false;
            }
            // store that this literal is upper/lower bound for itm->first
            let mut k = atom.getKind();
            let mut veq_c = Node::null();
            let mut val = Node::null();
            let ires = ArithMSum::isolate(&elimVar, &msum, &mut veq_c, &mut val, k);
            if ires == 0 || !veq_c.isNull() {
                return false;
            }
            // do not rewrite here, which can reintroduce mixed arithmetic
            let nlit = if k == Kind::GEQ {
                let isUpperCurr = pol == (ires == 1);
                if isUpperSet && isUpper != isUpperCurr {
                    return false;
                }
                isUpper = isUpperCurr;
                isUpperSet = true;
                if ires < 0 {
                    k = Kind::LEQ;
                }
                if pol {
                    k = negateKind(k);
                }
                nm.mkNode(k, (elimVar.clone(), val))
            } else {
                Assert!(k == Kind::EQUAL && pol);
                nm.mkNode(Kind::EQUAL, (elimVar.clone(), val)).notNode()
            };
            normLits.push(nlit.clone());
            if negLit != nlit {
                // should be provable by REFL or ARITH_POLY_NORM_REL
                tcpg.addRewriteStep(
                    &negLit,
                    &nlit,
                    None,
                    Some(false),
                    Some(TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE),
                    None,
                    None,
                );
            }
        }
        let eqnorm;
        let qnorm;
        // In the following, we update (or ~L1 ... ~Ln) to (=> (and L1 ... Ln) false)
        // and then prove (and L1 ... Ln). This makes it easier to match to existing
        // rules.
        // not necessary if single literal
        if normLits.len() > 1 {
            let negBody = eq[0][1].negate();
            let negPremise = nm.mkAnd(&negLits);
            if negBody != negPremise {
                // by de-morgan
                tcpg.addRewriteStep(
                    &negBody,
                    &negPremise,
                    None,
                    Some(true),
                    Some(TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE),
                    None,
                    None,
                );
            }
            let negRew = nm.mkNode(Kind::IMPLIES, (negBody, falsen.clone()));
            // F = (=> (not F) false)
            tcpg.addRewriteStep(
                &Node::from(&eq[0][1]),
                &negRew,
                None,
                Some(true),
                Some(TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE),
                None,
                None,
            );
            let pfn: Pf = tcpg.getProofForRewriting(&Node::from(&eq[0]));
            eqnorm = pfn.getResult();
            qnorm = Node::from(&eqnorm[1]);
            cdp.addProof(&pfn, CDPOverwrite::ASSUME_ONLY, false);
        } else {
            eqnorm = Node::null();
            qnorm = Node::from(&eq[0]);
        }
        // Now have upper set. note if all disequalities we don't care about the
        // value of isUpper
        normLits.reverse();
        // make the max or min of all terms based on isUpper
        let mut iterm = Node::null();
        Assert!(qnorm[0].getNumChildren() == 1);
        let qvarType = qnorm[0][0].getType(None);
        for nl in &normLits {
            let atom = if nl.getKind() == Kind::NOT {
                Node::from(&nl[0])
            } else {
                nl.clone()
            };
            let k = atom.getKind();
            let mut itc = Node::from(&atom[1]);
            // ensure types are correct, meaning we require inserting a cast to real
            if qvarType != itc.getType(None) {
                if qvarType.isReal() && itc.getType(None).isInteger() {
                    itc = nm.mkNode(Kind::TO_REAL, &itc);
                } else {
                    Assert!(
                        false,
                        "Can't cast {} to {}",
                        itc.toString(),
                        qvarType.toString()
                    );
                }
            }
            if k != Kind::GEQ && k != Kind::LEQ {
                // do not rewrite here, which can reintroduce mixed arithmetic
                let one = NodeManager::mkConstRealOrInt_type(
                    &itc.getType(None),
                    &Rational::from(if isUpper { -1 } else { 1 }),
                );
                itc = nm.mkNode(Kind::ADD, (itc, one));
            }
            if iterm.isNull() {
                iterm = itc;
            } else {
                let cond = nm.mkNode(
                    if isUpper { Kind::LT } else { Kind::GEQ },
                    (itc.clone(), iterm.clone()),
                );
                iterm = nm.mkNode(Kind::ITE, (cond, itc, iterm));
            }
        }
        // We now prove (= qnorm false), where qnorm is (forall ((x T)) F), without
        // introducing assumptions. Note that we may not assume qnorm and refute it,
        // since qnorm may contain free variables, e.g. when called on the inner
        // quantified formula in the multiple variable case above. Instead, letting
        // g be (= x iterm), we prove:
        //   (forall ((x T)) F)
        //   = (forall ((x T)) (and (or (not g) F) (or g F)))  by CONG
        //   = (and (forall ((x T)) (or (not g) F))
        //          (forall ((x T)) (or g F)))                 by QUANT_MINISCOPE_AND
        //   = (and F{x->iterm} (forall ((x T)) (or g F)))     by QUANT_VAR_ELIM_EQ
        //   = (and false (forall ((x T)) (or g F)))           by CONG
        //   = false                                           by ABSORB
        // where the body is split via
        //   F = (or false F) = (or (and (not g) g) F)
        //     = (and (or (not g) F) (or g F))
        // and F{x->iterm} is shown to be false below.
        let x = Node::from(&qnorm[0][0]);
        let fbody = Node::from(&qnorm[1]);
        let g = x.eqNode(&iterm);
        let gconf = nm.mkNode(Kind::AND, (g.notNode(), g.clone()));
        let fsplit = nm.mkNode(Kind::OR, (gconf.clone(), fbody.clone()));
        let fsplitf = nm.mkNode(Kind::OR, (falsen.clone(), fbody.clone()));
        let d1 = nm.mkNode(Kind::OR, (g.notNode(), fbody.clone()));
        let d2 = nm.mkNode(Kind::OR, (g, fbody.clone()));
        let dconj = nm.mkNode(Kind::AND, (d1.clone(), d2.clone()));
        // (= (and (not g) g) false), by bool-and-conf2
        let eqConf = gconf.eqNode(&falsen);
        cdp.addTrustedStep(
            &eqConf,
            TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
            &[],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        // (= (or (and (not g) g) F) (or false F))
        let eqRefl = fbody.eqNode(&fbody);
        cdp.addStep(
            &eqRefl,
            ProofRule::REFL,
            &[],
            std::slice::from_ref(&fbody),
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        let eqSplitf = fsplit.eqNode(&fsplitf);
        let mut cargs = Vec::new();
        let mut cr = getCongRule(&fsplit, &mut cargs);
        cdp.addStep(
            &eqSplitf,
            cr,
            &[eqConf, eqRefl],
            &cargs,
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        // (= (or false F) F)
        let eqAci = fsplitf.eqNode(&fbody);
        if !isACINorm(&fsplitf, &fbody) {
            return false;
        }
        cdp.addStep(
            &eqAci,
            ProofRule::ACI_NORM,
            &[],
            std::slice::from_ref(&eqAci),
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        let eqSplit = fsplit.eqNode(&fbody);
        cdp.addStep(
            &eqSplit,
            ProofRule::TRANS,
            &[eqSplitf, eqAci],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        let eqSplitSymm = fbody.eqNode(&fsplit);
        cdp.addStep(
            &eqSplitSymm,
            ProofRule::SYMM,
            &[eqSplit],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        // (= (or (and (not g) g) F) (and (or (not g) F) (or g F))), by
        // bool-or-and-distrib
        let eqDistrib = fsplit.eqNode(&dconj);
        cdp.addTrustedStep(
            &eqDistrib,
            TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
            &[],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        let eqBody = fbody.eqNode(&dconj);
        cdp.addStep(
            &eqBody,
            ProofRule::TRANS,
            &[eqSplitSymm, eqDistrib],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        // (= qnorm (forall ((x T)) (and (or (not g) F) (or g F))))
        let mut transEq: Vec<Node> = Vec::new();
        let qsplit = nm.mkNode(Kind::FORALL, (qnorm[0].clone(), dconj));
        let mut equiv = qnorm.eqNode(&qsplit);
        cargs.clear();
        cr = getCongRule(&qnorm, &mut cargs);
        cdp.addStep(
            &equiv,
            cr,
            &[eqBody],
            &cargs,
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        transEq.push(equiv);
        // miniscope
        let rr = self.env().getRewriter();
        let q1 = nm.mkNode(Kind::FORALL, (qnorm[0].clone(), d1));
        let q2 = nm.mkNode(Kind::FORALL, (qnorm[0].clone(), d2));
        let qmini = nm.mkNode(Kind::AND, (q1.clone(), q2.clone()));
        if rr.rewriteViaRule(ProofRewriteRule::QUANT_MINISCOPE_AND, &qsplit) != qmini {
            return false;
        }
        equiv = qsplit.eqNode(&qmini);
        cdp.addTheoryRewriteStep(
            &equiv,
            ProofRewriteRule::QUANT_MINISCOPE_AND,
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        transEq.push(equiv);
        // (= (forall ((x T)) (or (not g) F)) F{x->iterm})
        let inst = rr.rewriteViaRule(ProofRewriteRule::QUANT_VAR_ELIM_EQ, &q1);
        if inst.isNull() {
            return false;
        }
        let eqInst = q1.eqNode(&inst);
        cdp.addTheoryRewriteStep(
            &eqInst,
            ProofRewriteRule::QUANT_VAR_ELIM_EQ,
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        // (= F{x->iterm} false)
        let ief = inst.eqNode(&falsen);
        if normLits.len() > 1 {
            Assert!(inst.getKind() == Kind::IMPLIES && inst[1] == falsen);
            Assert!(inst[0].getKind() == Kind::AND);
            let ipremises: Vec<Node> = inst[0].begin().map(Node::from).collect();
            let mut currTerm = iterm.clone();
            // always have proven iterm >= currTerm
            let mut src = Node::null();
            let mut index = 0;
            loop {
                let mut next = Node::null();
                if index + 1 < ipremises.len() {
                    Assert!(currTerm.getKind() == Kind::ITE);
                    let bk = if isUpper { Kind::LEQ } else { Kind::GEQ };
                    let p1 = nm.mkNode(bk, (currTerm.clone(), currTerm[1].clone()));
                    let p2 = nm.mkNode(bk, (currTerm.clone(), currTerm[2].clone()));
                    cdp.addTrustedStep(
                        &p1,
                        TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
                        &[],
                        &[],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                    cdp.addTrustedStep(
                        &p2,
                        TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
                        &[],
                        &[],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                    if currTerm != iterm {
                        Assert!(!src.isNull());
                        // must prove iterm <= currTerm[2], for proving transitivity to the
                        // next literals
                        next = self.proveTransIneq(cdp, &src, &p2);
                        // must prove iterm <= currTerm[1], for proving the current literal
                        // below
                        src = self.proveTransIneq(cdp, &src, &p1);
                    } else {
                        src = p1;
                        next = p2;
                    }
                    currTerm = Node::from(&currTerm[2]);
                }
                // otherwise, the base term: src should already be set and entail
                // the target below
                // prove
                let tgt = &ipremises[index];
                index += 1;
                Assert!(!src.isNull());
                // if this fails, tgt would be an open assumption of the proof
                if src != *tgt && !self.proveIneqWeaken(cdp, &src, tgt) {
                    return false;
                }
                src = next;
                if src.isNull() {
                    break;
                }
            }
            cdp.addStep(
                &Node::from(&inst[0]),
                ProofRule::AND_INTRO,
                &ipremises,
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            // (=> (and ...) false) = (=> true false) = false
            let truen = nm.mkConst(&true);
            let eqPrem = inst[0].eqNode(&truen);
            cdp.addStep(
                &eqPrem,
                ProofRule::TRUE_INTRO,
                &[Node::from(&inst[0])],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let eqFalse = falsen.eqNode(&falsen);
            cdp.addStep(
                &eqFalse,
                ProofRule::REFL,
                &[],
                std::slice::from_ref(&falsen),
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let implt = nm.mkNode(Kind::IMPLIES, (truen, falsen.clone()));
            let eqImpl = inst.eqNode(&implt);
            cargs.clear();
            cr = getCongRule(&inst, &mut cargs);
            cdp.addStep(
                &eqImpl,
                cr,
                &[eqPrem, eqFalse],
                &cargs,
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let eqEval = implt.eqNode(&falsen);
            cdp.addStep(
                &eqEval,
                ProofRule::EVALUATE,
                &[],
                &[implt],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            cdp.addStep(
                &ief,
                ProofRule::TRANS,
                &[eqImpl, eqEval],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        } else {
            cdp.addTrustedStep(
                &ief,
                TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        // (= (forall ((x T)) (or (not g) F)) false)
        let eqq1f = q1.eqNode(&falsen);
        cdp.addStep(
            &eqq1f,
            ProofRule::TRANS,
            &[eqInst, ief],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        // (= (and (forall ((x T)) (or (not g) F)) (forall ((x T)) (or g F)))
        //    (and false (forall ((x T)) (or g F))))
        let eqq2 = q2.eqNode(&q2);
        cdp.addStep(
            &eqq2,
            ProofRule::REFL,
            &[],
            std::slice::from_ref(&q2),
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        let qabs = nm.mkNode(Kind::AND, (falsen.clone(), q2));
        equiv = qmini.eqNode(&qabs);
        cargs.clear();
        cr = getCongRule(&qmini, &mut cargs);
        cdp.addStep(
            &equiv,
            cr,
            &[eqq1f, eqq2],
            &cargs,
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        transEq.push(equiv);
        // (= (and false (forall ((x T)) (or g F))) false)
        equiv = qabs.eqNode(&falsen);
        cdp.addStep(
            &equiv,
            ProofRule::ABSORB,
            &[],
            std::slice::from_ref(&equiv),
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        transEq.push(equiv);
        let qneqf = qnorm.eqNode(&falsen);
        cdp.addStep(
            &qneqf,
            ProofRule::TRANS,
            &transEq,
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        Assert!(eq[1] == falsen);
        if !eqnorm.isNull() {
            cdp.addStep(
                eq,
                ProofRule::TRANS,
                &[eqnorm, qneqf],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        } else {
            Assert!(qneqf == *eq);
        }
        true
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_QUANT_DT_VAR_EXPAND.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The rewrite proven by
    /// ProofRewriteRule::MACRO_QUANT_DT_VAR_EXPAND.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofMacroDtVarExpand(&self, cdp: &CDProof, eq: &Node) -> bool {
        // just need to find the index
        let mut index = 0;
        let qn = QuantifiersRewriter::computeDtVarExpand(
            &self.base.nodeManager(),
            &Node::from(&eq[0]),
            &mut index,
        );
        if qn == eq[1] {
            // use the utility to get the proof
            let pfn = QuantDSplit::getQuantDtSplitProof(&self.env(), &Node::from(&eq[0]), index)
                .expect("the split of a datatype variable has a proof");
            Assert!(pfn.getResult() == *eq);
            cdp.addProof(&pfn, CDPOverwrite::ASSUME_ONLY, false);
            return true;
        }
        false
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_QUANT_MINISCOPE.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The rewrite proven by
    /// ProofRewriteRule::MACRO_QUANT_MINISCOPE.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofMacroQuantMiniscope(&self, cdp: &CDProof, eq: &Node) -> bool {
        let q = Node::from(&eq[0]);
        Assert!(q.getKind() == Kind::FORALL);
        let nm = self.base.nodeManager();
        let bk = q[1].getKind();
        Assert!(bk == Kind::AND || bk == Kind::ITE);
        let prr = if bk == Kind::AND {
            ProofRewriteRule::QUANT_MINISCOPE_AND
        } else {
            ProofRewriteRule::QUANT_MINISCOPE_ITE
        };
        let rr = self.env().getRewriter();
        let mq = rr.rewriteViaRule(prr, &q);
        let equiv = q.eqNode(&mq);
        cdp.addTheoryRewriteStep(&equiv, prr, false, CDPOverwrite::ASSUME_ONLY);
        if mq == eq[1] {
            return true;
        }
        if mq.getNumChildren() != eq[1].getNumChildren() {
            DebugUnhandled!(
                "Unexpected input ensureProofMacroQuantMiniscope {}",
                eq.toString()
            );
            return false;
        }
        let pc = self.proofNodeManager().getChecker();
        let equiv2 = mq.eqNode(&eq[1]);
        let mut premises: Vec<Node> = Vec::new();
        // each conjunct is either equal to the corresponding conjunct, the
        // result of dropping all variables from the corresponding conjunct, or
        // is alpha equivalent to the corresponding conjunct.
        for i in 0..mq.getNumChildren() {
            let eqc = mq[i].eqNode(&eq[1][i]);
            premises.push(eqc.clone());
            if mq[i] == eq[1][i] {
                cdp.addStep(
                    &eqc,
                    ProofRule::REFL,
                    &[],
                    &[Node::from(&mq[i])],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                continue;
            }
            Assert!(mq[i].getKind() == Kind::FORALL);
            if mq[i][1] == eq[1][i] {
                let mqc =
                    rr.rewriteViaRule(ProofRewriteRule::QUANT_UNUSED_VARS, &Node::from(&mq[i]));
                if mqc == eq[1][i] {
                    cdp.addTheoryRewriteStep(
                        &eqc,
                        ProofRewriteRule::QUANT_UNUSED_VARS,
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                    continue;
                }
            } else if eq[1][i].getKind() == Kind::FORALL {
                let v1: Vec<Node> = mq[i][0].begin().map(Node::from).collect();
                let v2: Vec<Node> = eq[1][i][0].begin().map(Node::from).collect();
                let aeArgs = [
                    Node::from(&mq[i]),
                    nm.mkNode(Kind::SEXPR, &v1),
                    nm.mkNode(Kind::SEXPR, &v2),
                ];
                let res = pc.checkDebug(ProofRule::ALPHA_EQUIV, &[], &aeArgs, &Node::null());
                if !res.isNull() && res[1] == eq[1][i] {
                    cdp.addStep(
                        &res,
                        ProofRule::ALPHA_EQUIV,
                        &[],
                        &aeArgs,
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                    continue;
                }
            }
            DebugUnhandled!("Failed ensureProofMacroQuantMiniscope {}", eq.toString());
            return false;
        }
        // add the CONG step to conclude AND or ITE terms are equal
        let mut cargs = Vec::new();
        let cr = getCongRule(&mq, &mut cargs);
        cdp.addStep(
            &equiv2,
            cr,
            &premises,
            &cargs,
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        // transitive
        cdp.addStep(
            eq,
            ProofRule::TRANS,
            &[equiv, equiv2],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        true
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_QUANT_REWRITE_BODY.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The rewrite proven by
    /// ProofRewriteRule::MACRO_QUANT_REWRITE_BODY.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofMacroQuantRewriteBody(&self, cdp: &CDProof, eq: &Node) -> bool {
        // Call the utility again with proof tracking and construct the term
        // conversion proof. This proof itself may have trust steps in it.
        // We ensure the proof generator does not rewrite in the pattern list using a
        // term context.
        let wktc: Rc<dyn TermContext> =
            Rc::new(WithinKindTermContext::new(Kind::INST_PATTERN_LIST));
        let tcpg = TConvProofGenerator::new(
            &self.env(),
            None,
            Some(TConvPolicy::ONCE),
            Some(TConvCachePolicy::NEVER),
            Some("EnsureProofMacroQuantRewrite"),
            Some(&wktc),
            None,
        );
        let qrew = QuantifiersRewriter::new(&self.base.nodeManager(), &self.env().getOptions());
        let qr = qrew.computeRewriteBody(&Node::from(&eq[0]), Some(&tcpg));
        if qr != eq[1] {
            DebugUnhandled!(
                "Failed to rewrite {} to {} != {}",
                eq[0].toString(),
                qr.toString(),
                eq[1].toString()
            );
            return false;
        }
        let pfn = tcpg
            .getProofFor(eq)
            .expect("the rewrite of the body has a proof");
        cdp.addProof(&pfn, CDPOverwrite::ASSUME_ONLY, false);
        true
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_BV_EQ_SOLVE.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The rewrite proven by
    /// ProofRewriteRule::MACRO_BV_EQ_SOLVE.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofMacroBvEqSolve(&self, cdp: &CDProof, eq: &Node) -> bool {
        let nm = self.base.nodeManager();
        let ns = nm.mkNode(Kind::BITVECTOR_SUB, (&eq[0][0], &eq[0][1]));
        let nsn = PolyNorm::getPolyNorm(&ns);
        let zero = bv_utils::mkZero(&nm, nsn.getType(None).getBitVectorSize());
        let eqn = nsn.eqNode(&TNode::from(&zero));
        let equiv = Node::from(&eq[0]).eqNode(&TNode::from(&eqn));
        if !self.ensureProofArithPolyNormRel(cdp, &equiv) {
            return false;
        }
        let equiv2 = eqn.eqNode(&eq[1]);
        if !cdp.addStep(
            &equiv2,
            ProofRule::EVALUATE,
            &[],
            std::slice::from_ref(&eqn),
            false,
            CDPOverwrite::ASSUME_ONLY,
        ) {
            return false;
        }
        cdp.addStep(
            eq,
            ProofRule::TRANS,
            &[equiv, equiv2],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        true
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_LAMBDA_CAPTURE_AVOID or
    /// ProofRewriteRule::MACRO_QUANT_ELIM_SHADOW. This rule uses the conversion
    /// utility to generate small step rewrites to justify the overall rewrite.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The rewrite proven by
    /// ProofRewriteRule::MACRO_LAMBDA_CAPTURE_AVOID or
    /// ProofRewriteRule::MACRO_QUANT_ELIM_SHADOW.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofMacroElimShadow(&self, cdp: &CDProof, eq: &Node) -> bool {
        // Get equalities between subterms that are disequal in LHS/RHS. These will
        // be added as rewrite steps below.
        let mut matchConds = Vec::new();
        getConversionConditions(
            &Node::from(&eq[0]),
            &Node::from(&eq[1]),
            &mut matchConds,
            true,
        );
        // use conversion proof, must rewrite ops
        let tcpg = TConvProofGenerator::new(
            &self.env(),
            None,
            Some(TConvPolicy::ONCE),
            Some(TConvCachePolicy::NEVER),
            Some("MacroLambdaAppElimShadow"),
            None,
            Some(true),
        );
        for mc in &matchConds {
            // the step should be shown by alpha-equivalance
            tcpg.addRewriteStep(
                &Node::from(&mc[0]),
                &Node::from(&mc[1]),
                None,
                Some(true),
                Some(TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE),
                None,
                None,
            );
        }
        let pfn: Pf = tcpg.getProofForRewriting(&Node::from(&eq[0]));
        let res = pfn.getResult();
        if res[1] == eq[1] {
            cdp.addProof(&pfn, CDPOverwrite::ASSUME_ONLY, false);
            return true;
        }
        DebugUnhandled!();
        false
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_ARRAYS_NORMALIZE_OP.
    fn ensureProofMacroArraysNormalizeOp(&self, cdp: &CDProof, eq: &Node) -> bool {
        let tcpg = TConvProofGenerator::new(
            &self.env(),
            None,
            Some(TConvPolicy::FIXPOINT),
            None,
            None,
            None,
            None,
        );
        let arew =
            TheoryArraysRewriter::new(&self.base.nodeManager(), Some(&self.env().getRewriter()));
        let _nr = arew.computeNormalizeOp(&Node::from(&eq[0]), Some(&tcpg));
        let pfn: Pf = tcpg.getProofForRewriting(&Node::from(&eq[0]));
        if pfn.getResult() == *eq {
            cdp.addProof(&pfn, CDPOverwrite::ASSUME_ONLY, false);
            return true;
        }
        DebugUnhandled!();
        false
    }

    /// @param cdp The proof to add to.
    /// @param eq The rewrite that can be proven by ProofRule::ARITH_POLY_NORM_REL.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofArithPolyNormRel(&self, cdp: &CDProof, eq: &Node) -> bool {
        let mut rx = Rational::default();
        let mut ry = Rational::default();
        if !PolyNorm::isArithPolyNormRel(&eq[0], &eq[1], &mut rx, &mut ry) {
            return false;
        }
        let premise = PolyNorm::getArithPolyNormRelPremise(&eq[0], &eq[1], &rx, &ry);
        let isBv = eq[0][0].getType(None).isBitVector();
        let rule = if isBv {
            ProofRule::BV_POLY_NORM
        } else {
            ProofRule::ARITH_POLY_NORM
        };
        if !cdp.addStep(
            &premise,
            rule,
            &[],
            std::slice::from_ref(&premise),
            false,
            CDPOverwrite::ASSUME_ONLY,
        ) {
            return false;
        }
        let rrule = if isBv {
            ProofRule::BV_POLY_NORM_EQ
        } else {
            ProofRule::ARITH_POLY_NORM_REL
        };
        cdp.addStep(
            eq,
            rrule,
            std::slice::from_ref(&premise),
            std::slice::from_ref(eq),
            false,
            CDPOverwrite::ASSUME_ONLY,
        )
    }

    /// Given a <= b and b <= c as free assumptions, proves a <= c. Adds the
    /// necessary proof steps to cdp.
    /// @param cdp The proof to add to.
    /// @param leq1 The first inequality.
    /// @param leq2 The second inequality.
    /// @return the proven inequality.
    fn proveTransIneq(&self, cdp: &CDProof, leq1: &Node, leq2: &Node) -> Node {
        Assert!(leq1.getKind() == Kind::LEQ || leq1.getKind() == Kind::GEQ);
        Assert!(leq1.getKind() == leq2.getKind());
        Assert!(leq1[1] == leq2[0]);
        let isLeq = leq1.getKind() == Kind::LEQ;
        let nm = self.base.nodeManager();
        // always want this conclusion
        let conc = nm.mkNode(leq1.getKind(), (leq1[0].clone(), leq2[1].clone()));
        // must flip
        let mut leq1n = leq1.clone();
        if !isLeq {
            leq1n = nm.mkNode(Kind::LEQ, (leq1[1].clone(), leq1[0].clone()));
            let eq1 = leq1.eqNode(&leq1n);
            cdp.addTrustedStep(
                &eq1,
                TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            cdp.addStep(
                &leq1n,
                ProofRule::EQ_RESOLVE,
                &[leq1.clone(), eq1],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        let negOne =
            NodeManager::mkConstRealOrInt_type(&leq2[1].getType(None), &Rational::from(-1));
        let leq2n = nm.mkNode(
            Kind::LEQ,
            (
                nm.mkNode(
                    Kind::MULT,
                    (negOne.clone(), leq2[if isLeq { 1 } else { 0 }].clone()),
                ),
                nm.mkNode(
                    Kind::MULT,
                    (negOne, leq2[if isLeq { 0 } else { 1 }].clone()),
                ),
            ),
        );
        let eq2 = leq2.eqNode(&leq2n);
        cdp.addTrustedStep(
            &eq2,
            TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
            &[],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdp.addStep(
            &leq2n,
            ProofRule::EQ_RESOLVE,
            &[leq2.clone(), eq2],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );

        // sum the inequalities
        let pc = self.proofNodeManager().getChecker();
        let sumPremises = [leq1n, leq2n];
        let sumLeq = pc.checkDebug(ProofRule::ARITH_SUM_UB, &sumPremises, &[], &Node::null());
        Assert!(!sumLeq.isNull());
        Assert!(sumLeq != conc);
        cdp.addStep(
            &sumLeq,
            ProofRule::ARITH_SUM_UB,
            &sumPremises,
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );

        let eqc = sumLeq.eqNode(&conc);
        cdp.addTrustedStep(
            &eqc,
            TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
            &[],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdp.addStep(
            &conc,
            ProofRule::EQ_RESOLVE,
            &[sumLeq, eqc],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        conc
    }

    /// Given an (non-strict) inequality src as a free assumption, prove
    /// strict inequality or disequality tgt.
    /// @param cdp The proof to add to.
    /// @param src The non-strict inequality.
    /// @param tgt The target to prove.
    /// @return true if tgt was successfully proven from src.
    fn proveIneqWeaken(&self, cdp: &CDProof, src: &Node, tgt: &Node) -> bool {
        Assert!(src.getKind() == Kind::LEQ || src.getKind() == Kind::GEQ);
        let nm = self.base.nodeManager();
        if tgt.getKind() == Kind::LT || tgt.getKind() == Kind::GT {
            // normalize the inequality
            let mut srcn = src.clone();
            if src.getKind() == Kind::GEQ {
                srcn = nm.mkNode(Kind::LEQ, (src[1].clone(), src[0].clone()));
                let eq = src.eqNode(&srcn);
                cdp.addTrustedStep(
                    &eq,
                    TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
                    &[],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                cdp.addStep(
                    &srcn,
                    ProofRule::EQ_RESOLVE,
                    &[src.clone(), eq],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            }
            let tn = srcn[0].getType(None);
            let wineq = nm.mkNode(
                Kind::LT,
                (
                    NodeManager::mkConstRealOrInt_type(&tn, &Rational::from(0)),
                    NodeManager::mkConstRealOrInt_type(&tn, &Rational::from(1)),
                ),
            );
            cdp.addTrustedStep(
                &wineq,
                TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let pc = self.proofNodeManager().getChecker();
            let sumPremises = [srcn, wineq];
            let sumLeq = pc.checkDebug(ProofRule::ARITH_SUM_UB, &sumPremises, &[], &Node::null());
            Assert!(!sumLeq.isNull());
            cdp.addStep(
                &sumLeq,
                ProofRule::ARITH_SUM_UB,
                &sumPremises,
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            // should be equivalent
            let eq = sumLeq.eqNode(tgt);
            cdp.addTrustedStep(
                &eq,
                TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            cdp.addStep(
                tgt,
                ProofRule::EQ_RESOLVE,
                &[sumLeq, eq],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        } else if tgt.getKind() == Kind::NOT
            && tgt[0].getKind() == Kind::EQUAL
            && tgt[0][0] == src[0]
        {
            // We prove (not (= s v)) from (<= s c) where c < v, without assuming
            // (= s v), since s and v may contain free variables. We first prove
            // (< s v), and then:
            //   (= s v) = (and (>= s v) (<= s v)) = (and false (<= s v)) = false
            // where (= (>= s v) false) follows from (< s v). The case of (>= s c)
            // where v < c is symmetric, using (> s v) to show (= (<= s v) false).
            let s = Node::from(&tgt[0][0]);
            let v = Node::from(&tgt[0][1]);
            let isLeq = src.getKind() == Kind::LEQ;
            let strict = nm.mkNode(
                if isLeq { Kind::LT } else { Kind::GT },
                (s.clone(), v.clone()),
            );
            if !self.proveIneqWeaken(cdp, src, &strict) {
                return false;
            }
            let falsen = nm.mkConst(&false);
            let geq = nm.mkNode(Kind::GEQ, (s.clone(), v.clone()));
            let leq = nm.mkNode(Kind::LEQ, (s, v));
            // the conjunct that is falsified by strict
            let flit = if isLeq { geq.clone() } else { leq.clone() };
            // (= strict (not flit)), by arith-elim-lt or arith-elim-gt
            let eqStrict = strict.eqNode(&flit.notNode());
            cdp.addTrustedStep(
                &eqStrict,
                TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            cdp.addStep(
                &flit.notNode(),
                ProofRule::EQ_RESOLVE,
                &[strict, eqStrict],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let eqFlit = flit.eqNode(&falsen);
            cdp.addStep(
                &eqFlit,
                ProofRule::FALSE_INTRO,
                &[flit.notNode()],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            // (= (= s v) (and (>= s v) (<= s v))), by arith-eq-elim-real/int
            let conj = nm.mkNode(Kind::AND, (geq.clone(), leq.clone()));
            let eqElim = tgt[0].eqNode(&conj);
            cdp.addTrustedStep(
                &eqElim,
                TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            // (= (and (>= s v) (<= s v)) (and ... false ...))
            let olit = if isLeq { leq.clone() } else { geq.clone() };
            let eqOlit = olit.eqNode(&olit);
            cdp.addStep(
                &eqOlit,
                ProofRule::REFL,
                &[],
                &[olit],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let conjf = if isLeq {
                nm.mkNode(Kind::AND, (falsen.clone(), leq))
            } else {
                nm.mkNode(Kind::AND, (geq, falsen.clone()))
            };
            let eqConj = conj.eqNode(&conjf);
            let mut cargs = Vec::new();
            let cr = getCongRule(&conj, &mut cargs);
            let cpremises = if isLeq {
                [eqFlit, eqOlit]
            } else {
                [eqOlit, eqFlit]
            };
            cdp.addStep(
                &eqConj,
                cr,
                &cpremises,
                &cargs,
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            // (= (and ... false ...) false)
            let eqAbs = conjf.eqNode(&falsen);
            cdp.addStep(
                &eqAbs,
                ProofRule::ABSORB,
                &[],
                std::slice::from_ref(&eqAbs),
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let eqf = tgt[0].eqNode(&falsen);
            cdp.addStep(
                &eqf,
                ProofRule::TRANS,
                &[eqElim, eqConj, eqAbs],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            cdp.addStep(
                tgt,
                ProofRule::FALSE_ELIM,
                &[eqf],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        } else {
            return false;
        }
        true
    }

    /// Prove congruence for left hand side term n.
    /// If n is a term of the form (f t1 ... tn), this proves
    ///  (= (f t1 ... sn) (f s1 .... sn))
    /// where si is different from ti iff premises[i] is the equality (= ti si).
    /// Note that we permit providing null premises[i] in which case si is ti
    /// and we prove (= ti ti) by REFL. For example, given
    ///   n = (f b a c) and premises = { null, a=b, null }
    /// we prove:
    ///   ----- REFL        ---- REFL
    ///   b = b      a = b  c = c
    ///   ------------------------ CONG
    ///   (f b a c) = (f b b c)
    fn proveCong(&self, cdp: &CDProof, n: &Node, premises: &[Node]) -> Node {
        let mut cpremises = premises.to_vec();
        let mut cargs = Vec::new();
        let cr = getCongRule(n, &mut cargs);
        cpremises.resize(n.getNumChildren(), Node::null());
        // add REFL if a premise is not provided
        for (i, cp) in cpremises.iter_mut().enumerate() {
            if cp.isNull() {
                let refl = Node::from(&n[i]).eqNode(&n[i]);
                cdp.addStep(
                    &refl,
                    ProofRule::REFL,
                    &[],
                    &[Node::from(&n[i])],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                *cp = refl;
            }
        }
        let pc = self.proofNodeManager().getChecker();
        let eq = pc.checkDebug(cr, &cpremises, &cargs, &Node::null());
        if !eq.isNull() {
            cdp.addStep(
                &eq,
                cr,
                &cpremises,
                &cargs,
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        eq
    }

    /// Try THEORY_REWRITE with theory::TheoryRewriteCtx ctx.
    fn tryTheoryRewrite(&self, cdp: &CDProof, eq: &Node, ctx: TheoryRewriteCtx) -> bool {
        Assert!(eq.getKind() == Kind::EQUAL);
        let prid = self
            .env()
            .getRewriter()
            .findRule(&Node::from(&eq[0]), &Node::from(&eq[1]), ctx);
        if prid != ProofRewriteRule::NONE {
            // Do not add the step in the call to tryStep, instead we add it via
            // ensureProofForTheoryRewrite.
            if self.tryRule(
                cdp,
                eq,
                ProofRule::THEORY_REWRITE,
                &[
                    mkRewriteRuleNode(&self.base.nodeManager(), prid),
                    eq.clone(),
                ],
                false,
            ) {
                // Theory rewrites may require macro expansion
                self.ensureProofForTheoryRewrite(cdp, prid, eq);
                return true;
            }
        }
        false
    }

    /// Try a specific theory rewrite to prove eq. Return true if successful.
    fn doTheoryRewrite(&self, cdp: &CDProof, eq: &Node, r: ProofRewriteRule) -> bool {
        let er = self
            .env()
            .getRewriter()
            .rewriteViaRule(r, &Node::from(&eq[0]));
        if er == eq[1] {
            cdp.addTheoryRewriteStep(eq, r, false, CDPOverwrite::ASSUME_ONLY);
            return true;
        }
        false
    }

    fn proofNodeManager(&self) -> Rc<crate::proof::proof_node_manager::ProofNodeManager> {
        self.env()
            .getProofNodeManager()
            .expect("BasicRewriteRCons needs proofs")
    }
}
