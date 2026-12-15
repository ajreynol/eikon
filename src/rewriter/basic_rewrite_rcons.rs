//! Port of src/rewriter/basic_rewrite_rcons.{h,cpp}: the module for basic
//! (non-DSL-dependent) automatic reconstructing proofs of THEORY_REWRITE
//! steps.
//!
//! Ported: the reconstruction itself (prove, postProve, tryRule), the
//! encoding transform, and the elaboration of the macro theory rewrites
//! MACRO_BOOL_NNF_NORM, MACRO_BOOL_EQ_CONST_EQ, MACRO_BV_EQ_SOLVE,
//! MACRO_LAMBDA_CAPTURE_AVOID, MACRO_QUANT_ELIM_SHADOW,
//! MACRO_ARRAYS_NORMALIZE_OP, MACRO_DT_INST, MACRO_DT_CONS_EQ and the
//! integer relation macros
//! (MACRO_ARITH_INT_EQ_CONFLICT, MACRO_ARITH_INT_GEQ_TIGHTEN), with the
//! helpers they use
//! (ensureProofArithPolyNormRel, proveCong).
//!
//! Not yet ported, and stopping with `Unimplemented!` when reached: the
//! elaboration of the other macro rewrites, of Booleans (BV invert solve)
//! and quantifiers, which wait for proof
//! production in the utilities they call; proveTransIneq and proveIneqWeaken,
//! which only the quantifier elimination of inequalities uses; and the
//! strings macro rewrite elaborator (theory/strings/macro_rewrite_elaborator),
//! so the member d_strRewElab is absent.
//!
//! Left out: proveSymm and proveDualImplication, which nothing calls (see
//! "Code that nothing reaches" in docs/cvc5-changes.md). Trace output is
//! omitted, as in the safe build.

use std::fmt;
use std::rc::Rc;

use crate::expr::aci_norm::isACINorm;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm::getConversionConditions;
use crate::expr::term_context::{BoolSkeletonTermContext, TermContext};
use crate::proof::conv_proof_generator::{TConvCachePolicy, TConvPolicy, TConvProofGenerator};
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::Pf;
use crate::proof::proof_node_algorithm::getCongRule;
use crate::proof::trust_id::TrustId;
use crate::rewriter::rewrite_db_term_process::ProofRewriteDbNodeConverter;
use crate::rewriter::rewrites::mkRewriteRuleNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::arith::arith_poly_norm::PolyNorm;
use crate::theory::arith::rewriter::addition::{Sum, addToSumNoMixed, collectSum};
use crate::theory::arith::rewriter::rewrite_atom::decomposeRelation;
use crate::theory::arrays::theory_arrays_rewriter::TheoryArraysRewriter;
use crate::theory::booleans::theory_bool_rewriter::TheoryBoolRewriter;
use crate::theory::bv::macro_rewrite_elaborator::MacroRewriteElaborator;
use crate::theory::bv::theory_bv_utils::utils as bv_utils;
use crate::theory::datatypes::theory_datatypes_utils as datatypes_utils;
use crate::theory::theory_rewriter::TheoryRewriteCtx;
use crate::util::hash::HashSet;
use crate::util::statistics_stats::HistogramStat;
use crate::{Assert, DebugUnhandled, Kind, ProofRewriteRule, ProofRule, Rational, Unimplemented};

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
}

impl BasicRewriteRCons {
    pub fn new(env: &Rc<Env>) -> Self {
        let base = EnvObj::new(env);
        let d_theoryRewriteMacroExpand = base
            .statisticsRegistry()
            .registerHistogram::<ProofRewriteRule>("BasicRewriteRCons::macroExpandCount", None);
        let d_bvRewElab = MacroRewriteElaborator::new(env);
        Self {
            base,
            d_theoryRewriteMacroExpand,
            d_bvRewElab,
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
            | P::MACRO_STR_CONST_NCTN_CONCAT
            | P::MACRO_STR_IN_RE_INCLUSION => {
                Unimplemented!(
                    "BasicRewriteRCons: the strings macro rewrite elaborator (for {id}) is not yet ported"
                );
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
    fn ensureProofMacroBoolBvInvertSolve(&self, _cdp: &CDProof, _eq: &Node) -> bool {
        Unimplemented!(
            "BasicRewriteRCons: the elaboration of MACRO_BOOL_BV_INVERT_SOLVE is not yet ported"
        )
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
    fn ensureProofMacroQuantMergePrenex(&self, _cdp: &CDProof, _eq: &Node) -> bool {
        Unimplemented!(
            "BasicRewriteRCons: the elaboration of MACRO_QUANT_MERGE_PRENEX is not yet ported"
        )
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_QUANT_PRENEX.
    fn ensureProofMacroQuantPrenex(&self, _cdp: &CDProof, _eq: &Node) -> bool {
        Unimplemented!("BasicRewriteRCons: the elaboration of MACRO_QUANT_PRENEX is not yet ported")
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_QUANT_PARTITION_CONNECTED_FV.
    fn ensureProofMacroQuantPartitionConnectedFv(&self, _cdp: &CDProof, _eq: &Node) -> bool {
        Unimplemented!(
            "BasicRewriteRCons: the elaboration of MACRO_QUANT_PARTITION_CONNECTED_FV is not yet ported"
        )
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_QUANT_VAR_ELIM_EQ.
    fn ensureProofMacroQuantVarElimEq(&self, _cdp: &CDProof, _eq: &Node) -> bool {
        Unimplemented!(
            "BasicRewriteRCons: the elaboration of MACRO_QUANT_VAR_ELIM_EQ is not yet ported"
        )
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_QUANT_VAR_ELIM_INEQ.
    fn ensureProofMacroQuantVarElimIneq(&self, _cdp: &CDProof, _eq: &Node) -> bool {
        Unimplemented!(
            "BasicRewriteRCons: the elaboration of MACRO_QUANT_VAR_ELIM_INEQ is not yet ported"
        )
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_QUANT_DT_VAR_EXPAND.
    fn ensureProofMacroDtVarExpand(&self, _cdp: &CDProof, _eq: &Node) -> bool {
        Unimplemented!(
            "BasicRewriteRCons: the elaboration of MACRO_QUANT_DT_VAR_EXPAND is not yet ported"
        )
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_QUANT_MINISCOPE.
    fn ensureProofMacroQuantMiniscope(&self, _cdp: &CDProof, _eq: &Node) -> bool {
        Unimplemented!(
            "BasicRewriteRCons: the elaboration of MACRO_QUANT_MINISCOPE is not yet ported"
        )
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_QUANT_REWRITE_BODY.
    fn ensureProofMacroQuantRewriteBody(&self, _cdp: &CDProof, _eq: &Node) -> bool {
        Unimplemented!(
            "BasicRewriteRCons: the elaboration of MACRO_QUANT_REWRITE_BODY is not yet ported"
        )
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
    ///
    /// eikon: its caller, the elaboration of MACRO_QUANT_VAR_ELIM_INEQ, is not
    /// yet ported.
    #[allow(dead_code)]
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
