//! Port of src/theory/strings/macro_rewrite_elaborator.{h,cpp}.
//!
//! Methods for elaborating MACRO_STR_* and related string proof rewrites.
//!
//! Nothing is left out for safe mode: the elaborator reads no option. Trace
//! output is omitted, as in the safe build. cvc5 makes its local proofs with
//! `CDProof cdp(d_env)` and its term conversion proof generators with
//! `TConvProofGenerator tcpg(d_env, nullptr)`; eikon's take the proof node
//! manager and the default arguments explicitly, through the helpers
//! mkCDProof and mkTConvProofGenerator below.

use std::collections::BTreeMap;
use std::rc::Rc;

use crate::expr::aci_norm::isACINorm;
use crate::expr::nary_term_util::narySubstitute;
use crate::expr::node::Node;
use crate::expr::node_converter::NodeConverter;
use crate::proof::conv_proof_generator::TConvProofGenerator;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node_algorithm::{getCongRule, proveCong};
use crate::proof::proof_node_manager::ProofNodeManager;
use crate::proof::trust_id::TrustId;
use crate::rewriter::rewrite_db_term_process::{
    ProofRewriteDbNodeConverter, RewriteDbNodeConverter,
};
use crate::rewriter::rewrites::mkRewriteRuleNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::arith::arith_poly_norm::PolyNorm;
use crate::theory::arith::arith_proof_utilities::expandMacroSumUb;
use crate::theory::strings::arith_entail::ArithEntail;
use crate::theory::strings::regexp_entail::RegExpEntail;
use crate::theory::strings::rewrites::Rewrite;
use crate::theory::strings::sequences_rewriter::SequencesRewriter;
use crate::theory::strings::strings_entail::StringsEntail;
use crate::theory::strings::theory_strings_utils::utils;
use crate::theory::strings::word::Word;
use crate::util::string::String;
use crate::{AlwaysAssert, Assert, DebugUnhandled, Kind, ProofRewriteRule, ProofRule, Rational};

/// Methods for elaborating string-specific macro proof rewrites. This class is
/// called during RARE proof reconstruction.
pub struct MacroRewriteElaborator {
    base: EnvObj,
}

impl MacroRewriteElaborator {
    /// Constructor
    pub fn new(env: &Rc<Env>) -> Self {
        Self {
            base: EnvObj::new(env),
        }
    }

    /// eikon: the proof node manager, which cvc5 reaches through
    /// `d_env.getProofNodeManager()`.
    fn proofNodeManager(&self) -> Rc<ProofNodeManager> {
        self.base
            .env()
            .getProofNodeManager()
            .expect("MacroRewriteElaborator needs proofs")
    }

    /// eikon: a proof as cvc5's `CDProof cdp(d_env)` makes it, with the
    /// default arguments.
    fn mkCDProof(&self) -> CDProof {
        CDProof::new(&self.proofNodeManager(), None, "CDProof", true)
    }

    /// eikon: a term conversion proof generator as cvc5's
    /// `tcpg(d_env, nullptr)` makes it, with the default arguments.
    fn mkTConvProofGenerator(&self) -> TConvProofGenerator {
        TConvProofGenerator::new(&self.base.env(), None, None, None, None, None, None)
    }

    /// Elaborate a rewrite eq that was proven by a string-related macro rewrite
    /// rule.
    ///
    /// @param cdp The proof to add to.
    /// @param id The (macro) rewrite id that proved the rewrite.
    /// @param eq The rewrite proven.
    /// @return true if added a closed proof of eq to cdp.
    pub fn ensureProofFor(&self, cdp: &CDProof, id: ProofRewriteRule, eq: &Node) -> bool {
        Assert!(eq.getKind() == Kind::EQUAL);
        match id {
            ProofRewriteRule::MACRO_ARITH_STRING_PRED_ENTAIL => {
                self.ensureProofForArithStringPredEntail(cdp, eq)
            }
            ProofRewriteRule::MACRO_RE_INTER_UNION_INCLUSION => {
                self.ensureProofForReInterUnionInclusion(cdp, eq)
            }
            ProofRewriteRule::MACRO_RE_INTER_UNION_CONST_ELIM => {
                self.ensureProofForReInterUnionConstElim(cdp, eq)
            }
            ProofRewriteRule::MACRO_SUBSTR_STRIP_SYM_LENGTH => {
                self.ensureProofForSubstrStripSymLength(cdp, eq)
            }
            ProofRewriteRule::MACRO_STR_INDEXOF_STRIP_SYM_LENGTH => {
                self.ensureProofForStrIndexofStripSymLength(cdp, eq)
            }
            ProofRewriteRule::MACRO_STR_INDEXOF_STRIP_CONST_PREFIX => {
                self.ensureProofForStrIndexofStripConstPrefix(cdp, eq)
            }
            ProofRewriteRule::MACRO_STR_CTN_CONST_SPLIT => {
                self.ensureProofForStrCtnConstSplit(cdp, eq)
            }
            ProofRewriteRule::MACRO_STR_EQ_LEN_UNIFY_PREFIX => {
                self.ensureProofForStrEqLenUnifyPrefix(cdp, eq)
            }
            ProofRewriteRule::MACRO_STR_EQ_LEN_UNIFY => self.ensureProofForStrEqLenUnify(cdp, eq),
            ProofRewriteRule::MACRO_STR_STRIP_ENDPOINTS | ProofRewriteRule::MACRO_STR_SPLIT_CTN => {
                self.ensureProofForOverlap(id, cdp, eq)
            }
            ProofRewriteRule::MACRO_STR_COMPONENT_CTN => {
                self.ensureProofForStrComponentCtn(cdp, eq)
            }
            ProofRewriteRule::MACRO_STR_COMPONENT_NCTN => {
                self.ensureProofForStrComponentNctn(cdp, eq)
            }
            ProofRewriteRule::MACRO_STR_CONST_NCTN_CONCAT => {
                self.ensureProofForStrConstNCtnConcat(cdp, eq)
            }
            ProofRewriteRule::MACRO_STR_IN_RE_INCLUSION => {
                self.ensureProofForStrInReInclusion(cdp, eq)
            }
            _ => false,
        }
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_ARITH_STRING_PRED_ENTAIL.
    ///
    /// This takes an equality of the form (r t1 t2) = c, where r is an arithmetic
    /// relation and c is a Boolean constant. This elaboration consists of several
    /// steps, roughly in five steps:
    /// - Normalize the relation r to >= or =.
    /// - Unfold str.len applications in t1 and t2.
    /// - Normalize the relation to one comparing with zero, e.g. (- t1 t2) >= 0.
    /// - Find an approximation for e.g. (- t1 t2) based on Noetzli et al CAV
    ///   2019, using ProofRewriteRule::ARITH_STRING_PRED_SAFE_APPROX.
    /// - Prove the approximation using
    ///   ProofRewriteRule::ARITH_STRING_PRED_ENTAIL.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The rewrite proven by
    /// ProofRewriteRule::MACRO_ARITH_STRING_PRED_ENTAIL.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofForArithStringPredEntail(&self, cdp: &CDProof, eq: &Node) -> bool {
        Assert!(eq.getKind() == Kind::EQUAL);
        let nm = self.base.nodeManager();
        let ae = ArithEntail::new(&nm, None, None);
        let mut lhs = Node::from(&eq[0]);
        let mut eqi = eq.clone();
        // First normalize LT/GT/LEQ to GEQ.
        if lhs.getKind() != Kind::EQUAL && lhs.getKind() != Kind::GEQ {
            let lhsn = ae.normalizeGeq(&lhs);
            let eqLhs = lhs.eqNode(&lhsn);
            cdp.addTrustedStep(
                &eqLhs,
                TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            eqi = lhsn.eqNode(&eq[1]);
            cdp.addStep(
                eq,
                ProofRule::TRANS,
                &[eqLhs.clone(), eqi.clone()],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        // Then do basic length intro, which rewrites (str.len (str.++ x y))
        // to (+ (str.len x) (str.len y)).
        let tcpg = self.mkTConvProofGenerator();
        let eqii = ae.rewriteLengthIntro(&eqi, Some(&tcpg));
        if eqii != eqi {
            let equiv = eqi.eqNode(&eqii);
            let pfn = tcpg
                .getProofFor(&equiv)
                .expect("the length introduction has a proof");
            cdp.addProof(&pfn, CDPOverwrite::ASSUME_ONLY, false);
            let equivs = eqii.eqNode(&eqi);
            cdp.addStep(
                &equivs,
                ProofRule::SYMM,
                std::slice::from_ref(&equiv),
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            cdp.addStep(
                &eqi,
                ProofRule::EQ_RESOLVE,
                &[eqii.clone(), equivs.clone()],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            // now, must prove eqii
        }
        lhs = Node::from(&eqii[0]);
        let mut exp = Node::null();
        let ret = ae.rewritePredViaEntailment_exp(&lhs, &mut exp, Some(true));
        Assert!(ret == eqii[1]);
        // if trivially true equality
        if exp.isNull() {
            // explanation true if we are an equality that is trivially true
            Assert!(eqii[0].getKind() == Kind::EQUAL);
            let eqii0 = Node::from(&eqii[0]);
            if eqii[0][0] == eqii[0][1] {
                cdp.addStep(
                    &eqii0,
                    ProofRule::REFL,
                    &[],
                    &[Node::from(&eqii[0][0])],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            } else {
                Assert!(PolyNorm::isArithPolyNorm(&eqii[0][0], &eqii[0][1]));
                // prove via ARITH_POLY_NORM.
                cdp.addStep(
                    &eqii0,
                    ProofRule::ARITH_POLY_NORM,
                    &[],
                    std::slice::from_ref(&eqii0),
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            }
            cdp.addStep(
                &eqii,
                ProofRule::TRUE_INTRO,
                std::slice::from_ref(&eqii0),
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            return true;
        }
        let expRew = ae.rewriteArith(&mut exp.clone());
        let zero = nm.mkConstInt(&Rational::from(0));
        let geq = nm.mkNode(Kind::GEQ, (&expRew, &zero));
        let approx = ae.findApprox(&expRew, Some(true));
        if approx.isNull() {
            DebugUnhandled!();
            return false;
        }
        let truen = nm.mkConst(&true);
        let approxRew = ae.rewriteArith(&mut approx.clone());
        let approxGeq = nm.mkNode(Kind::GEQ, (&approx, &zero));
        let approxRewGeq = nm.mkNode(Kind::GEQ, (&approxRew, &zero));
        let mut transEq: Vec<Node> = Vec::new();
        if expRew != approx {
            let aeq = geq.eqNode(&approxGeq);
            cdp.addTheoryRewriteStep(
                &aeq,
                ProofRewriteRule::ARITH_STRING_PRED_SAFE_APPROX,
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            transEq.push(aeq);
        }
        if approx != approxRew {
            let areq = approxGeq.eqNode(&approxRewGeq);
            if !self.ensureProofForArithPolyNormRel(cdp, &areq) {
                DebugUnhandled!();
                return false;
            }
            transEq.push(areq);
        }
        let mut teq = approxRewGeq.eqNode(&truen);
        let ev = self.base.evaluate(&approxRewGeq, &[], &[], false);
        if ev == truen {
            cdp.addStep(
                &teq,
                ProofRule::EVALUATE,
                &[],
                std::slice::from_ref(&approxRewGeq),
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        } else {
            cdp.addTheoryRewriteStep(
                &teq,
                ProofRewriteRule::ARITH_STRING_PRED_ENTAIL,
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        transEq.push(teq.clone());
        if transEq.len() > 1 {
            teq = geq.eqNode(&truen);
            cdp.addStep(
                &teq,
                ProofRule::TRANS,
                &transEq,
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }

        if lhs == expRew {
            return true;
        }
        if !*ret.getConst::<bool>() {
            cdp.addStep(
                &geq,
                ProofRule::TRUE_ELIM,
                std::slice::from_ref(&teq),
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            Assert!(exp.getKind() == Kind::SUB);
            let posTerm = if exp[0].getKind() == Kind::SUB {
                Node::from(&exp[0][0])
            } else {
                Node::from(&exp[0])
            };
            Assert!(posTerm == lhs[0] || posTerm == lhs[1]);
            let isLhs = posTerm == lhs[0];
            let children = vec![geq.clone(), lhs.clone()];
            // Must flip signs to ensure it is <=, as required by
            // MACRO_ARITH_SCALE_SUM_UB. This rule sums inequalities based on the
            // coefficients in args.
            let args = vec![
                nm.mkConstInt(&Rational::from(-1)),
                nm.mkConstInt(&Rational::from(if isLhs { 1 } else { -1 })),
            ];
            let sumBound = expandMacroSumUb(&nm, &children, &args, cdp);
            if sumBound.isNull() {
                DebugUnhandled!();
                return false;
            }
            Assert!(sumBound.getNumChildren() == 2);
            let py = nm.mkNode(Kind::SUB, (&sumBound[0], &sumBound[1]));
            let pn = PolyNorm::mkPolyNorm(&py);
            let mut pyr = Rational::default();
            if !pn.isConstant(&mut pyr) {
                DebugUnhandled!();
                return false;
            }
            let cpred = nm.mkNode(sumBound.getKind(), (nm.mkConstInt(&pyr), &zero));
            let peq = sumBound.eqNode(&cpred);
            if !self.ensureProofForArithPolyNormRel(cdp, &peq) {
                DebugUnhandled!();
                return false;
            }
            let cceq = cpred.eqNode(&ret);
            cdp.addStep(
                &cceq,
                ProofRule::EVALUATE,
                &[],
                std::slice::from_ref(&cpred),
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let sumEqFalse = sumBound.eqNode(&ret);
            cdp.addStep(
                &sumEqFalse,
                ProofRule::TRANS,
                &[peq.clone(), cceq.clone()],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let notSum = sumBound.notNode();
            cdp.addStep(
                &notSum,
                ProofRule::FALSE_ELIM,
                std::slice::from_ref(&sumEqFalse),
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            cdp.addStep(
                &ret,
                ProofRule::CONTRA,
                &[sumBound.clone(), notSum.clone()],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let notLhs = lhs.notNode();
            cdp.addStep(
                &notLhs,
                ProofRule::SCOPE,
                std::slice::from_ref(&ret),
                std::slice::from_ref(&lhs),
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            cdp.addStep(
                &eqii,
                ProofRule::FALSE_INTRO,
                std::slice::from_ref(&notLhs),
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        } else {
            Assert!(lhs.getKind() == Kind::GEQ);
            let peq = lhs.eqNode(&geq);
            if !self.ensureProofForArithPolyNormRel(cdp, &peq) {
                DebugUnhandled!();
                return false;
            }
            cdp.addStep(
                &eqii,
                ProofRule::TRANS,
                &[peq.clone(), teq.clone()],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        true
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_RE_INTER_UNION_INCLUSION.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The rewrite proven by
    /// ProofRewriteRule::MACRO_RE_INTER_UNION_INCLUSION.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofForReInterUnionInclusion(&self, cdp: &CDProof, eq: &Node) -> bool {
        let nm = self.base.nodeManager();
        let mut diff: Vec<Node> = Vec::new();
        let mut rem: Vec<Node> = Vec::new();
        let k = eq[0].getKind();
        if k == eq[1].getKind() {
            let mut i1 = 1;
            for i in 0..eq[0].getNumChildren() {
                if i1 >= eq[1].getNumChildren() || eq[0][i] != eq[1][i1] {
                    diff.push(Node::from(&eq[0][i]));
                } else {
                    i1 += 1;
                }
            }
            rem.extend(eq[1].begin().skip(1).map(Node::from));
        } else {
            diff.extend(eq[0].begin().map(Node::from));
        }
        if diff.len() != 2 {
            DebugUnhandled!();
            return false;
        }
        if diff[0].getKind() == Kind::REGEXP_COMPLEMENT {
            diff.swap(0, 1);
        }
        let d = nm.mkNode(k, &diff);
        let rule = if k == Kind::REGEXP_INTER {
            ProofRewriteRule::RE_INTER_INCLUSION
        } else {
            ProofRewriteRule::RE_UNION_INCLUSION
        };
        let rr = self.base.env().getRewriter();
        let ret = rr.rewriteViaRule(rule, &d);
        if ret.isNull() || (ret != eq[1] && ret != eq[1][0]) {
            DebugUnhandled!();
            return false;
        }
        let equiv = d.eqNode(&ret);
        // For a singleton language, prove disjointness by evaluating
        // membership of the whole word. The structural inclusion test in CPC
        // flattens a multi-character word before comparing it with the other
        // language.
        if k != Kind::REGEXP_INTER
            || d[0].getKind() != Kind::STRING_TO_REGEXP
            || !d[0][0].isConst()
            || !self.addDslRewriteStep(
                cdp,
                &equiv,
                ProofRewriteRule::RE_INTER_CSTRING_NEG,
                &[
                    Node::from(&d[1]),
                    nm.mkNode(Kind::SEXPR, Vec::<Node>::new()),
                    Node::from(&d[0][0]),
                ],
            )
        {
            cdp.addTheoryRewriteStep(&equiv, rule, false, CDPOverwrite::ASSUME_ONLY);
        }
        let mut r = d.clone();
        if !rem.is_empty() {
            let remr = if rem.len() == 1 {
                rem[0].clone()
            } else {
                nm.mkNode(k, &rem)
            };
            r = nm.mkNode(k, (&d, &remr));
        }
        let mut transEq: Vec<Node> = Vec::new();
        if eq[0] != r {
            let eqa = eq[0].eqNode(&r);
            if !cdp.addStep(
                &eqa,
                ProofRule::ACI_NORM,
                &[],
                std::slice::from_ref(&eqa),
                false,
                CDPOverwrite::ASSUME_ONLY,
            ) {
                DebugUnhandled!();
                return false;
            }
            transEq.push(eqa);
        }
        if rem.is_empty() {
            transEq.push(equiv);
        } else {
            let mut cargs: Vec<Node> = Vec::new();
            let cr = getCongRule(&r, &mut cargs);
            let refl = r[1].eqNode(&r[1]);
            cdp.addStep(
                &refl,
                ProofRule::REFL,
                &[],
                &[Node::from(&r[1])],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let rkret = nm.mkNode(k, (&ret, &r[1]));
            let rret = r.eqNode(&rkret);
            cdp.addStep(
                &rret,
                cr,
                &[equiv.clone(), refl.clone()],
                &cargs,
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            transEq.push(rret);
            if rkret != eq[1] {
                let eqt = rkret.eqNode(&eq[1]);
                cdp.addTrustedStep(
                    &eqt,
                    TrustId::MACRO_THEORY_REWRITE_RCONS,
                    &[],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                transEq.push(eqt);
            }
        }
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
    /// ProofRewriteRule::MACRO_RE_INTER_UNION_CONST_ELIM.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The rewrite proven by
    /// ProofRewriteRule::MACRO_RE_INTER_UNION_CONST_ELIM.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofForReInterUnionConstElim(&self, cdp: &CDProof, eq: &Node) -> bool {
        let nm = self.base.nodeManager();
        let k = eq[0].getKind();
        Assert!(k == Kind::REGEXP_INTER || k == Kind::REGEXP_UNION);
        if k == Kind::REGEXP_INTER && eq[1].getKind() == Kind::REGEXP_NONE {
            // The intersection contains (str.to_re c) and a constant regex r such
            // that c is not in r. Since the other members may not be constant, we
            // prove:
            //   (re.inter ... (str.to_re c) ... r ...)
            //   = (re.inter (re.inter (str.to_re c) r) R)  by ACI_NORM
            //   = (re.inter re.none R)                     by congruence, where
            //     (re.inter (str.to_re c) r) = re.none is by re-inter-cstring-neg
            //   = re.none                                  by ABSORB
            // where R is the intersection of the remaining members.
            let mut c = Node::null();
            let mut r = Node::null();
            for cc in &eq[0] {
                if cc.getKind() != Kind::STRING_TO_REGEXP || !cc[0].isConst() {
                    continue;
                }
                let s = cc[0].getConst::<String>().clone();
                for rc in &eq[0] {
                    if rc != cc
                        && RegExpEntail::isConstRegExp(rc)
                        && !RegExpEntail::testConstStringInRegExp(&s, rc)
                    {
                        c = Node::from(cc);
                        r = Node::from(rc);
                        break;
                    }
                }
                if !c.isNull() {
                    break;
                }
            }
            if c.isNull() {
                return false;
            }
            let cr = nm.mkNode(Kind::REGEXP_INTER, (&c, &r));
            let crEq = cr.eqNode(&eq[1]);
            cdp.addTrustedStep(
                &crEq,
                TrustId::MACRO_THEORY_REWRITE_RCONS,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let mut rest: Vec<Node> = Vec::new();
            let mut removedC = false;
            let mut removedR = false;
            for cc in &eq[0] {
                if !removedC && *cc == c {
                    removedC = true;
                    continue;
                }
                if !removedR && *cc == r {
                    removedR = true;
                    continue;
                }
                rest.push(Node::from(cc));
            }
            if rest.is_empty() {
                if eq[0] != cr {
                    let eqa = eq[0].eqNode(&cr);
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
                        &[eqa.clone(), crEq.clone()],
                        &[],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                }
                return true;
            }
            let remr = if rest.len() == 1 {
                rest[0].clone()
            } else {
                nm.mkNode(k, &rest)
            };
            let lhs = nm.mkNode(k, (&cr, &remr));
            let eqa = eq[0].eqNode(&lhs);
            cdp.addStep(
                &eqa,
                ProofRule::ACI_NORM,
                &[],
                std::slice::from_ref(&eqa),
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let mut cargs: Vec<Node> = Vec::new();
            let congRule = getCongRule(&lhs, &mut cargs);
            let refl = remr.eqNode(&remr);
            cdp.addStep(
                &refl,
                ProofRule::REFL,
                &[],
                std::slice::from_ref(&remr),
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let noneRem = nm.mkNode(k, (&eq[1], &remr));
            let eqc = lhs.eqNode(&noneRem);
            cdp.addStep(
                &eqc,
                congRule,
                &[crEq.clone(), refl.clone()],
                &cargs,
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let eqn = noneRem.eqNode(&eq[1]);
            cdp.addStep(
                &eqn,
                ProofRule::ABSORB,
                &[],
                std::slice::from_ref(&eqn),
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            cdp.addStep(
                eq,
                ProofRule::TRANS,
                &[eqa.clone(), eqc.clone(), eqn.clone()],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            return true;
        }
        if k == Kind::REGEXP_INTER && eq[1].getKind() != Kind::REGEXP_INTER {
            // the result is a single (str.to_re c), which is handled by
            // re-inter-cstring, after ensuring the relevant constant is first.
            let tgt = Node::from(&eq[1]);
            Assert!(tgt.getKind() == Kind::STRING_TO_REGEXP);
            if tgt != eq[0][0] {
                let mut newChildren: Vec<Node> = Vec::new();
                newChildren.push(tgt.clone());
                newChildren.extend(eq[0].begin().map(Node::from));
                let rnew = nm.mkNode(Kind::REGEXP_INTER, &newChildren);
                let eq1 = eq[0].eqNode(&rnew);
                let eq2 = rnew.eqNode(&eq[1]);
                cdp.addStep(
                    &eq1,
                    ProofRule::ACI_NORM,
                    &[],
                    std::slice::from_ref(&eq1),
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                cdp.addTrustedStep(
                    &eq2,
                    TrustId::MACRO_THEORY_REWRITE_RCONS,
                    &[],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                cdp.addStep(
                    eq,
                    ProofRule::TRANS,
                    &[eq1.clone(), eq2.clone()],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            } else {
                cdp.addTrustedStep(
                    eq,
                    TrustId::MACRO_THEORY_REWRITE_RCONS,
                    &[],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            }
            return true;
        }
        // Otherwise, some members were removed. We remove them one at a time, where
        // each removed member b is justified by a kept member a, where:
        // - for re.inter, a is (str.to_re c) and c is in b, via re-inter-const-elim,
        // - for re.union, b is (str.to_re c) and c is in a, via re-union-const-elim.
        let ch1: Vec<Node> = eq[0].begin().map(Node::from).collect();
        let mut ch2: Vec<Node> = Vec::new();
        if eq[1].getKind() == k {
            ch2.extend(eq[1].begin().map(Node::from));
        } else {
            ch2.push(Node::from(&eq[1]));
        }
        let mut diff: Vec<Node> = Vec::new();
        for c in &ch1 {
            if !ch2.contains(c) {
                diff.push(c.clone());
            }
        }
        let mut curr = Node::from(&eq[1]);
        let mut currCh = ch2.clone();
        let mut transEq: Vec<Node> = Vec::new();
        let ndiff = diff.len();
        for i in 0..ndiff {
            let b = &diff[ndiff - i - 1];
            // find the justifying member
            let mut a = Node::null();
            for cc in &currCh {
                let cstr = if k == Kind::REGEXP_INTER { cc } else { b };
                let r = if k == Kind::REGEXP_INTER { b } else { cc };
                if cstr.getKind() != Kind::STRING_TO_REGEXP
                    || !cstr[0].isConst()
                    || !RegExpEntail::isConstRegExp(r)
                {
                    continue;
                }
                let s = cstr[0].getConst::<String>().clone();
                if RegExpEntail::testConstStringInRegExp(&s, r) {
                    a = cc.clone();
                    break;
                }
            }
            if a.isNull() {
                return false;
            }
            let mut rest: Vec<Node> = Vec::new();
            let mut removedA = false;
            for cc in &currCh {
                if !removedA && *cc == a {
                    removedA = true;
                    continue;
                }
                rest.push(cc.clone());
            }
            let mut nextCh: Vec<Node> = Vec::new();
            if k == Kind::REGEXP_INTER {
                nextCh.push(a.clone());
                nextCh.push(b.clone());
            } else {
                nextCh.push(b.clone());
                nextCh.push(a.clone());
            }
            nextCh.extend(rest.iter().cloned());
            let next = nm.mkNode(k, &nextCh);
            // the result of the rewrite, which is (k a rest)
            let mut resCh: Vec<Node> = Vec::new();
            resCh.push(a.clone());
            resCh.extend(rest.iter().cloned());
            let res = if resCh.len() == 1 {
                resCh[0].clone()
            } else {
                nm.mkNode(k, &resCh)
            };
            if res != curr {
                let eqr = res.eqNode(&curr);
                if !cdp.addStep(
                    &eqr,
                    ProofRule::ACI_NORM,
                    &[],
                    std::slice::from_ref(&eqr),
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                ) {
                    DebugUnhandled!();
                    return false;
                }
                transEq.push(eqr);
            }
            let eqc = next.eqNode(&res);
            cdp.addTrustedStep(
                &eqc,
                TrustId::MACRO_THEORY_REWRITE_RCONS,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            transEq.push(eqc);
            curr = next;
            currCh = nextCh;
        }
        if eq[0] != curr {
            let eqa = eq[0].eqNode(&curr);
            if !cdp.addStep(
                &eqa,
                ProofRule::ACI_NORM,
                &[],
                std::slice::from_ref(&eqa),
                false,
                CDPOverwrite::ASSUME_ONLY,
            ) {
                DebugUnhandled!();
                return false;
            }
            transEq.push(eqa);
        }
        if transEq.len() > 1 {
            transEq.reverse();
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
    /// ProofRewriteRule::MACRO_SUBSTR_STRIP_SYM_LENGTH.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The rewrite proven by
    /// ProofRewriteRule::MACRO_SUBSTR_STRIP_SYM_LENGTH.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofForSubstrStripSymLength(&self, cdp: &CDProof, eq: &Node) -> bool {
        let nm = self.base.nodeManager();
        Assert!(eq.getKind() == Kind::EQUAL);
        let lhs = Node::from(&eq[0]);
        Assert!(lhs.getKind() == Kind::STRING_SUBSTR);
        // eikon: cvc5 leaves rule uninitialized; it is read only once the
        // rewrite succeeded, which sets it.
        let mut rule = Rewrite::NONE;
        let ae = Rc::new(ArithEntail::new(&nm, None, None));
        let sent = StringsEntail::new(None, &ae);
        let mut ch1: Vec<Node> = Vec::new();
        let mut ch2: Vec<Node> = Vec::new();
        let rhs = sent.rewriteViaMacroSubstrStripSymLength(&lhs, &mut rule, &mut ch1, &mut ch2);
        if rhs != eq[1] {
            return false;
        }
        let stype = lhs.getType(None);
        let cm1 = utils::mkConcat(&ch1, &stype);
        let cm2 = utils::mkConcat(&ch2, &stype);
        let cm = if rule == Rewrite::SS_STRIP_END_PT {
            nm.mkNode(Kind::STRING_CONCAT, (&cm1, &cm2))
        } else {
            nm.mkNode(Kind::STRING_CONCAT, (&cm2, &cm1))
        };
        self.ensureProofForRegroupFirstArg(cdp, eq, &cm)
    }

    /// Add a proof of eq to cdp, where eq is of the form (= (f s u1 ... un) r),
    /// by regrouping the first argument s of f to cm, i.e. we prove
    ///   (f s u1 ... un) = (f cm u1 ... un)
    /// via congruence and ensureProofForConcatRegroup, and rely on the rewrite
    ///   (f cm u1 ... un) = r
    /// being proven by a RARE rule.
    ///
    /// @return true if successful. This method returns false if cm is s, as the
    /// rewrite is then already the rewrite that is proven by a RARE rule.
    fn ensureProofForRegroupFirstArg(&self, cdp: &CDProof, eq: &Node, cm: &Node) -> bool {
        let lhs = Node::from(&eq[0]);
        if *cm == lhs[0] {
            // the rewrite is already an instance of the RARE rule
            return false;
        }
        let eq1 = lhs[0].eqNode(cm);
        if !self.ensureProofForConcatRegroup(cdp, &Node::from(&lhs[0]), cm) {
            return false;
        }
        let mut cargs: Vec<Node> = Vec::new();
        let cr = getCongRule(&lhs, &mut cargs);
        let mut premises: Vec<Node> = vec![eq1];
        let mut children: Vec<Node> = vec![cm.clone()];
        for i in 1..lhs.getNumChildren() {
            let eqi = lhs[i].eqNode(&lhs[i]);
            cdp.addStep(
                &eqi,
                ProofRule::REFL,
                &[],
                &[Node::from(&lhs[i])],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            premises.push(eqi);
            children.push(Node::from(&lhs[i]));
        }
        let lhsm = self.base.nodeManager().mkNode(lhs.getKind(), &children);
        let eqLhs = lhs.eqNode(&lhsm);
        cdp.addStep(
            &eqLhs,
            cr,
            &premises,
            &cargs,
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        let eqm = lhsm.eqNode(&eq[1]);
        cdp.addTrustedStep(
            &eqm,
            TrustId::MACRO_THEORY_REWRITE_RCONS,
            &[],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdp.addStep(
            eq,
            ProofRule::TRANS,
            &[eqLhs.clone(), eqm.clone()],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        true
    }

    /// Add a proof of (= s t) to cdp, where t is a concatenation that is
    /// equivalent to s modulo ACI or splitting word constants.
    /// @return true if successful.
    fn ensureProofForConcatRegroup(&self, cdp: &CDProof, s: &Node, t: &Node) -> bool {
        let eq = s.eqNode(t);
        if isACINorm(s, t) {
            cdp.addStep(
                &eq,
                ProofRule::ACI_NORM,
                &[],
                std::slice::from_ref(&eq),
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            return true;
        }
        let rdnc = RewriteDbNodeConverter::new(&self.base.nodeManager(), None, None, None);
        let eqt = rdnc.convert(&eq, None);
        Assert!(eqt.getKind() == Kind::EQUAL);
        if eqt[0] != eqt[1] {
            return false;
        }
        self.ensureProofForEncodeTransform(cdp, &eq, &eqt);
        let equivs = eqt.eqNode(&eq);
        cdp.addStep(
            &equivs,
            ProofRule::SYMM,
            &[eq.eqNode(&eqt)],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdp.addStep(
            &eqt,
            ProofRule::REFL,
            &[],
            &[Node::from(&eqt[0])],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdp.addStep(
            &eq,
            ProofRule::EQ_RESOLVE,
            &[eqt.clone(), equivs.clone()],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        true
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_STR_INDEXOF_STRIP_SYM_LENGTH.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The rewrite proven by
    /// ProofRewriteRule::MACRO_STR_INDEXOF_STRIP_SYM_LENGTH.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofForStrIndexofStripSymLength(&self, cdp: &CDProof, eq: &Node) -> bool {
        let nm = self.base.nodeManager();
        Assert!(eq.getKind() == Kind::EQUAL);
        let lhs = Node::from(&eq[0]);
        Assert!(lhs.getKind() == Kind::STRING_INDEXOF);
        let ae = Rc::new(ArithEntail::new(&nm, None, None));
        let se = Rc::new(StringsEntail::new(None, &ae));
        let srew = SequencesRewriter::new(&nm, &ae, &se, None);
        let mut ch1: Vec<Node> = Vec::new();
        let mut ch2: Vec<Node> = Vec::new();
        // we do not check the containment, which is proven in the step below
        let rhs =
            srew.rewriteViaMacroStrIndexofStripSymLength(&lhs, &mut ch1, &mut ch2, Some(false));
        if rhs != eq[1] {
            return false;
        }
        let stype = lhs[0].getType(None);
        // group the first argument into the stripped prefix and the remainder
        let cm = nm.mkNode(
            Kind::STRING_CONCAT,
            (utils::mkConcat(&ch1, &stype), utils::mkConcat(&ch2, &stype)),
        );
        self.ensureProofForRegroupFirstArg(cdp, eq, &cm)
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_STR_INDEXOF_STRIP_CONST_PREFIX. We strip one
    /// character at a time, using str-indexof-strip-char-pre.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The rewrite proven by
    /// ProofRewriteRule::MACRO_STR_INDEXOF_STRIP_CONST_PREFIX.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofForStrIndexofStripConstPrefix(&self, cdp: &CDProof, eq: &Node) -> bool {
        let nm = self.base.nodeManager();
        let lhs = Node::from(&eq[0]);
        let rhs = Node::from(&eq[1]);
        // the right hand side is (+ (str.len c1) (str.indexof r t 0))
        if lhs.getKind() != Kind::STRING_INDEXOF
            || rhs.getKind() != Kind::ADD
            || rhs.getNumChildren() != 2
            || rhs[0].getKind() != Kind::STRING_LENGTH
            || !rhs[0][0].isConst()
            || rhs[1].getKind() != Kind::STRING_INDEXOF
        {
            return false;
        }
        // We only handle the case where the second argument is a single character.
        // Otherwise, the side condition of str-indexof-strip-char-pre that the
        // first argument contains the second cannot be shown in general, since
        // RARE matches string constants as concatenations of their characters.
        if !lhs[1].isConst() || Word::getLength(&lhs[1]) != 1 {
            return false;
        }
        let mut children0: Vec<Node> = Vec::new();
        utils::getConcat(&lhs[0], &mut children0);
        if !children0[0].isConst() {
            return false;
        }
        let stype = lhs[0].getType(None);
        let c = children0[0].clone();
        let len = Word::getLength(&c);
        let plen = Word::getLength(&rhs[0][0]);
        if plen == 0 || plen > len {
            return false;
        }
        // The first argument after stripping i characters.
        let rest: Vec<Node> = children0[1..].to_vec();
        let stripped = |i: usize| -> Node {
            let mut ch: Vec<Node> = Vec::new();
            if i < len {
                ch.push(Word::suffix(&c, len - i));
            }
            ch.extend(rest.iter().cloned());
            utils::mkConcat(&ch, &stype)
        };
        let idofRem = Node::from(&rhs[1]);
        if stripped(plen) != idofRem[0] || idofRem[1] != lhs[1] || idofRem[2] != lhs[2] {
            return false;
        }
        // We strip one character at a time via str-indexof-strip-char-pre, from the
        // last stripped character to the first, where curr is a proof of
        //   (str.indexof x_i t 0) = (+ k idofRem)
        // where x_i is the first argument after stripping i characters, and
        // k = plen - i.
        let one = nm.mkConstInt(&Rational::from(1));
        let mut curr = Node::null();
        for j in 0..plen {
            let i = plen - j - 1;
            let idof = nm.mkNode(Kind::STRING_INDEXOF, (stripped(i), &lhs[1], &lhs[2]));
            let idofNext = if i + 1 == plen {
                idofRem.clone()
            } else {
                nm.mkNode(Kind::STRING_INDEXOF, (stripped(i + 1), &lhs[1], &lhs[2]))
            };
            let sum = nm.mkNode(Kind::ADD, (&one, &idofNext));
            let eqs = idof.eqNode(&sum);
            cdp.addTrustedStep(
                &eqs,
                TrustId::MACRO_THEORY_REWRITE_RCONS,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            if curr.isNull() {
                curr = eqs;
                continue;
            }
            // (+ 1 idofNext) = (+ 1 (+ k idofRem))
            let eqOne = one.eqNode(&one);
            cdp.addStep(
                &eqOne,
                ProofRule::REFL,
                &[],
                std::slice::from_ref(&one),
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let sumc = nm.mkNode(Kind::ADD, (&one, &curr[1]));
            let eqc = sum.eqNode(&sumc);
            let mut cargs: Vec<Node> = Vec::new();
            let cr = getCongRule(&sum, &mut cargs);
            cdp.addStep(
                &eqc,
                cr,
                &[eqOne.clone(), curr.clone()],
                &cargs,
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            // (+ 1 (+ k idofRem)) = (+ k+1 idofRem)
            let next = nm.mkNode(
                Kind::ADD,
                (nm.mkConstInt(&Rational::from((plen - i) as u64)), &idofRem),
            );
            let eqn = sumc.eqNode(&next);
            cdp.addStep(
                &eqn,
                ProofRule::ARITH_POLY_NORM,
                &[],
                std::slice::from_ref(&eqn),
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            curr = idof.eqNode(&next);
            cdp.addStep(
                &curr,
                ProofRule::TRANS,
                &[eqs.clone(), eqc.clone(), eqn.clone()],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        Assert!(curr[0] == lhs);
        // (+ (str.len c1) idofRem) = (+ plen idofRem)
        let lenEq = rhs[0].eqNode(&nm.mkConstInt(&Rational::from(plen as u64)));
        cdp.addStep(
            &lenEq,
            ProofRule::EVALUATE,
            &[],
            &[Node::from(&rhs[0])],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        let eqRem = idofRem.eqNode(&idofRem);
        cdp.addStep(
            &eqRem,
            ProofRule::REFL,
            &[],
            std::slice::from_ref(&idofRem),
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        let lenSum = nm.mkNode(Kind::ADD, (&lenEq[1], &idofRem));
        let eqLen = rhs.eqNode(&lenSum);
        let mut cargs: Vec<Node> = Vec::new();
        let cr = getCongRule(&rhs, &mut cargs);
        cdp.addStep(
            &eqLen,
            cr,
            &[lenEq.clone(), eqRem.clone()],
            &cargs,
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        let eqLenSymm = lenSum.eqNode(&rhs);
        cdp.addStep(
            &eqLenSymm,
            ProofRule::SYMM,
            std::slice::from_ref(&eqLen),
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        Assert!(curr[1] == lenSum);
        cdp.addStep(
            eq,
            ProofRule::TRANS,
            &[curr.clone(), eqLenSymm.clone()],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        true
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_STR_CTN_CONST_SPLIT. We split one character at a
    /// time, using str-contains-cnst-split-leq-one and str-contains-char.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The rewrite proven by
    /// ProofRewriteRule::MACRO_STR_CTN_CONST_SPLIT.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofForStrCtnConstSplit(&self, cdp: &CDProof, eq: &Node) -> bool {
        let nm = self.base.nodeManager();
        let lhs = Node::from(&eq[0]);
        if lhs.getKind() != Kind::STRING_CONTAINS || !lhs[0].isConst() || Word::isEmpty(&lhs[0]) {
            return false;
        }
        let t = &lhs[1];
        let len = Word::getLength(&lhs[0]);
        // We split one character at a time, from the last to the first, where curr
        // is a proof of (str.contains s_i t) = F_i where s_i is the suffix of the
        // constant starting at position i, and F_i is a disjunction that is
        // equivalent to the right hand side modulo ACI. We first have, by
        // str-contains-char:
        //   (str.contains c_n t) = (or (= "" t) (= c_n t))
        let last = Word::suffix(&lhs[0], 1);
        let emp = Word::mkEmptyWord(&t.getType(None));
        let mut curr = nm
            .mkNode(Kind::STRING_CONTAINS, (&last, t))
            .eqNode(&nm.mkNode(Kind::OR, (emp.eqNode(t), last.eqNode(t))));
        cdp.addTrustedStep(
            &curr,
            TrustId::MACRO_THEORY_REWRITE_RCONS,
            &[],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        for j in 1..len {
            let i = len - j - 1;
            // (str.contains s_i t) = (or (= c_i t) (str.contains s_{i+1} t)) by
            // str-contains-cnst-split-leq-one
            let si = Word::suffix(&lhs[0], len - i);
            let ci = Word::prefix(&si, 1);
            let ceq = ci.eqNode(t);
            let ctn = nm.mkNode(Kind::STRING_CONTAINS, (&si, t));
            let split = nm.mkNode(Kind::OR, (&ceq, &curr[0]));
            let eqs = ctn.eqNode(&split);
            cdp.addTrustedStep(
                &eqs,
                TrustId::MACRO_THEORY_REWRITE_RCONS,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            // (or (= c_i t) (str.contains s_{i+1} t)) = (or (= c_i t) F_{i+1})
            let eqRefl = ceq.eqNode(&ceq);
            cdp.addStep(
                &eqRefl,
                ProofRule::REFL,
                &[],
                std::slice::from_ref(&ceq),
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let splitc = nm.mkNode(Kind::OR, (&ceq, &curr[1]));
            let eqc = split.eqNode(&splitc);
            let mut cargs: Vec<Node> = Vec::new();
            let cr = getCongRule(&split, &mut cargs);
            cdp.addStep(
                &eqc,
                cr,
                &[eqRefl.clone(), curr.clone()],
                &cargs,
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let next = ctn.eqNode(&splitc);
            cdp.addStep(
                &next,
                ProofRule::TRANS,
                &[eqs.clone(), eqc.clone()],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            curr = next;
        }
        Assert!(curr[0] == lhs);
        if curr[1] == eq[1] {
            return true;
        }
        let eqa = curr[1].eqNode(&eq[1]);
        if !isACINorm(&Node::from(&curr[1]), &Node::from(&eq[1])) {
            return false;
        }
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
            &[curr.clone(), eqa.clone()],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        true
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_STR_EQ_LEN_UNIFY_PREFIX.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The rewrite proven by
    /// ProofRewriteRule::MACRO_STR_EQ_LEN_UNIFY_PREFIX.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofForStrEqLenUnifyPrefix(&self, cdp: &CDProof, eq: &Node) -> bool {
        let nm = self.base.nodeManager();
        let env = self.base.env();
        let ae = Rc::new(ArithEntail::new(&nm, None, None));
        let sent = StringsEntail::new(None, &ae);

        Assert!(eq[1].getKind() == Kind::AND);
        let mut eq1p = Node::from(&eq[1]);
        let mut empeqs: Vec<Node> = Vec::new();
        if eq[1].getNumChildren() > 2 {
            empeqs.extend(eq[1].begin().skip(1).map(Node::from));
            let eq1g = nm.mkAnd(&empeqs);
            eq1p = nm.mkNode(Kind::AND, (&eq[1][0], &eq1g));
            let eqg = eq1p.eqNode(&eq[1]);
            cdp.addStep(
                &eqg,
                ProofRule::ACI_NORM,
                &[],
                std::slice::from_ref(&eqg),
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        } else {
            empeqs.push(Node::from(&eq[1][1]));
        }

        let cdfwd = self.mkCDProof();
        let mut eqsrc = Node::from(&eq[0]);
        let mut ret = sent.inferEqsFromContains(&eqsrc[0], &eqsrc[1]);
        let mut eqFlipped = false;
        if ret.isNull() {
            eqsrc = eq[0][1].eqNode(&eq[0][0]);
            ret = sent.inferEqsFromContains(&eqsrc[0], &eqsrc[1]);
            if ret.isNull() {
                return false;
            }
            eqFlipped = true;
            cdfwd.addStep(
                &eqsrc,
                ProofRule::SYMM,
                &[Node::from(&eq[0])],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        let len1 = nm.mkNode(Kind::STRING_LENGTH, &eqsrc[0]);
        let len2 = nm.mkNode(Kind::STRING_LENGTH, &eqsrc[1]);
        let leneq = proveCong(&env, &cdfwd, &len1, std::slice::from_ref(&eqsrc));
        let mut li: [Node; 2] = [Node::null(), Node::null()];
        let mut eqi: Vec<Node> = vec![Node::null(); 2];
        for i in 0..2 {
            let l = if i == 0 { len1.clone() } else { len2.clone() };
            let tcpg = self.mkTConvProofGenerator();
            li[i] = ae.rewriteLengthIntro(&l, Some(&tcpg));
            if li[i] != l {
                let equiv = l.eqNode(&li[i]);
                let pfn = tcpg
                    .getProofFor(&equiv)
                    .expect("the length introduction has a proof");
                cdfwd.addProof(&pfn, CDPOverwrite::ASSUME_ONLY, false);
                eqi[i] = pfn.getResult();
            }
        }
        let leneqi = li[0].eqNode(&li[1]);
        if leneqi != leneq {
            let equiv = proveCong(&env, &cdfwd, &leneq, &eqi);
            cdfwd.addStep(
                &leneqi,
                ProofRule::EQ_RESOLVE,
                &[leneq.clone(), equiv.clone()],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        let diff = nm.mkNode(Kind::SUB, (&li[1], &li[0]));
        let diffn = PolyNorm::getPolyNorm(&diff);
        let diffneqz = diffn.eqNode(&nm.mkConstInt(&Rational::from(0)));
        let equiv = leneqi.eqNode(&diffneqz);
        if !self.ensureProofForArithPolyNormRel(&cdfwd, &equiv) {
            return false;
        }
        cdfwd.addStep(
            &diffneqz,
            ProofRule::EQ_RESOLVE,
            &[leneqi.clone(), equiv.clone()],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );

        let mut concat: Vec<Node> = Vec::new();
        let mut empMap: BTreeMap<Node, Node> = BTreeMap::new();
        Assert!(eq1p.getKind() == Kind::AND && eq1p.getNumChildren() == 2);
        for ee in &empeqs {
            Assert!(ee.getKind() == Kind::EQUAL && ee[0].getType(None).isStringLike());
            concat.push(Node::from(&ee[0]));
            empMap.insert(Node::from(&ee[0]), ee.clone());
        }
        let stype = concat[0].getType(None);
        let cc = utils::mkConcat(&concat, &stype);
        let lcc = nm.mkNode(Kind::STRING_LENGTH, &cc);
        let tcpg = self.mkTConvProofGenerator();
        let lcci = ae.rewriteLengthIntro(&lcc, Some(&tcpg));
        let lcceq = lcc.eqNode(&lcci);
        let pfn = tcpg
            .getProofFor(&lcceq)
            .expect("the length introduction has a proof");
        cdfwd.addProof(&pfn, CDPOverwrite::ASSUME_ONLY, false);

        let pnEq = lcci.eqNode(&diffneqz[0]);
        let zero = Node::from(&diffneqz[1]);
        let pnEq2 = lcc.eqNode(&zero);
        if PolyNorm::isArithPolyNorm(&lcci, &diffn) {
            cdfwd.addStep(
                &pnEq,
                ProofRule::ARITH_POLY_NORM,
                &[],
                std::slice::from_ref(&pnEq),
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            cdfwd.addStep(
                &pnEq2,
                ProofRule::TRANS,
                &[lcceq.clone(), pnEq.clone(), diffneqz.clone()],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        } else {
            // inferZerosInSumGeq only guarantees that the remaining summands
            // have total length at least li[0]. Thus the length of the removed
            // components is at most the difference, which we proved is zero.
            let leq = nm.mkNode(Kind::LEQ, (&lcc, &diffn));
            let geq = nm.mkNode(Kind::GEQ, (&lcc, &zero));
            for bound in [&leq, &geq] {
                cdfwd.addTrustedStep(
                    bound,
                    TrustId::MACRO_THEORY_REWRITE_RCONS,
                    &[],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            }
            let subst = proveCong(&env, &cdfwd, &leq, &[Node::null(), diffneqz.clone()]);
            let subst1 = Node::from(&subst[1]);
            cdfwd.addStep(
                &subst1,
                ProofRule::EQ_RESOLVE,
                &[leq.clone(), subst.clone()],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            cdfwd.addStep(
                &pnEq2,
                ProofRule::ARITH_TRICHOTOMY,
                &[geq.clone(), subst1],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        let eqconv = pnEq2.eqNode(&eq1p[1]);
        cdfwd.addTrustedStep(
            &eqconv,
            TrustId::MACRO_THEORY_REWRITE_RCONS,
            &[],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdfwd.addStep(
            &Node::from(&eq1p[1]),
            ProofRule::EQ_RESOLVE,
            &[pnEq2.clone(), eqconv.clone()],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );

        let cdmid = self.mkCDProof();
        let srcRew = Node::from(&eqsrc[1]);
        Assert!(srcRew.getKind() == Kind::STRING_CONCAT);
        let mut eqe: Vec<Node> = Vec::new();
        for tc in &srcRew {
            match empMap.get(tc) {
                Some(it) => eqe.push(it.clone()),
                None => eqe.push(Node::null()),
            }
        }
        let cres = proveCong(&env, &cdmid, &srcRew, &eqe);
        if cres.isNull() {
            return false;
        }
        let tgtRew = Node::from(&eq1p[0][if eqFlipped { 0 } else { 1 }]);

        let eqacin = cres[1].eqNode(&tgtRew);
        if !cdmid.addStep(
            &eqacin,
            ProofRule::ACI_NORM,
            &[],
            std::slice::from_ref(&eqacin),
            false,
            CDPOverwrite::ASSUME_ONLY,
        ) {
            return false;
        }
        let teq = srcRew.eqNode(&tgtRew);
        cdmid.addStep(
            &teq,
            ProofRule::TRANS,
            &[cres.clone(), eqacin.clone()],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );

        let eqqeq = eq[0].eqNode(&eq1p[0]);
        let mut eqee: Vec<Node> = Vec::new();
        for i in 0..2 {
            let eee = eq[0][i].eqNode(&eq1p[0][i]);
            eqee.push(eee.clone());
            if eee[0] == eee[1] {
                let refl = eee[0].eqNode(&eee[0]);
                cdmid.addStep(
                    &refl,
                    ProofRule::REFL,
                    &[],
                    &[Node::from(&eee[0])],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            }
        }
        let mut cargs: Vec<Node> = Vec::new();
        let cr = getCongRule(&Node::from(&eq[0]), &mut cargs);
        cdmid.addStep(&eqqeq, cr, &eqee, &cargs, false, CDPOverwrite::ASSUME_ONLY);
        let implMid = nm.mkNode(Kind::IMPLIES, (&eq1p[1], &eqqeq));
        cdmid.addStep(
            &implMid,
            ProofRule::SCOPE,
            std::slice::from_ref(&eqqeq),
            &empeqs,
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        let pfmid = cdmid.getProofFor(&implMid);
        Assert!(implMid[1][0] == eq[0]);
        Assert!(implMid[1][1] == eq1p[0]);

        cdfwd.addProof(&pfmid, CDPOverwrite::ASSUME_ONLY, false);
        cdfwd.addStep(
            &Node::from(&implMid[1]),
            ProofRule::MODUS_PONENS,
            &[Node::from(&eq1p[1]), implMid.clone()],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdfwd.addStep(
            &Node::from(&eq1p[0]),
            ProofRule::EQ_RESOLVE,
            &[Node::from(&eq[0]), Node::from(&implMid[1])],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdfwd.addStep(
            &eq1p,
            ProofRule::AND_INTRO,
            &[Node::from(&eq1p[0]), Node::from(&eq1p[1])],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        let r#impl = nm.mkNode(Kind::IMPLIES, (&eq[0], &eq1p));
        cdfwd.addStep(
            &r#impl,
            ProofRule::SCOPE,
            std::slice::from_ref(&eq1p),
            &[Node::from(&eq[0])],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdp.addProof(
            &cdfwd.getProofFor(&r#impl),
            CDPOverwrite::ASSUME_ONLY,
            false,
        );

        let cdrev = self.mkCDProof();
        cdrev.addProof(&pfmid, CDPOverwrite::ASSUME_ONLY, false);
        cdrev.addStep(
            &Node::from(&implMid[1]),
            ProofRule::MODUS_PONENS,
            &[Node::from(&eq1p[1]), implMid.clone()],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        let equivs = implMid[1][1].eqNode(&implMid[1][0]);
        cdrev.addStep(
            &equivs,
            ProofRule::SYMM,
            &[Node::from(&implMid[1])],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdrev.addStep(
            &Node::from(&implMid[1][0]),
            ProofRule::EQ_RESOLVE,
            &[Node::from(&implMid[1][1]), equivs.clone()],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        let implrev = nm.mkNode(Kind::IMPLIES, (&eq1p, &eq[0]));
        cdrev.addStep(
            &implrev,
            ProofRule::SCOPE,
            &[Node::from(&eq[0])],
            &[Node::from(&eq1p[0]), Node::from(&eq1p[1])],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdp.addProof(
            &cdrev.getProofFor(&implrev),
            CDPOverwrite::ASSUME_ONLY,
            false,
        );

        let eqfinal = self.proveDualImplication(cdp, &r#impl, &implrev);

        if eq1p != eq[1] {
            cdp.addStep(
                eq,
                ProofRule::TRANS,
                &[eqfinal.clone(), eq1p.eqNode(&eq[1])],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }

        true
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_STR_EQ_LEN_UNIFY.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The rewrite proven by
    /// ProofRewriteRule::MACRO_STR_EQ_LEN_UNIFY.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofForStrEqLenUnify(&self, cdp: &CDProof, eq: &Node) -> bool {
        let nm = self.base.nodeManager();
        Assert!(eq[1].getKind() == Kind::AND && eq[1].getNumChildren() == 2);
        let falsen = nm.mkConst(&false);
        let mut elhs: Vec<Node> = Vec::new();
        let mut erhs: Vec<Node> = Vec::new();
        let cpremises: Vec<Node> = eq[1].begin().map(Node::from).collect();
        for eq1e in &cpremises {
            Assert!(eq1e.getKind() == Kind::EQUAL && eq1e[0].getType(None).isStringLike());
            elhs.push(Node::from(&eq1e[0]));
            erhs.push(Node::from(&eq1e[1]));
        }
        let cdfwd = self.mkCDProof();
        let clhs = nm.mkNode(Kind::STRING_CONCAT, &elhs);
        let crhs = nm.mkNode(Kind::STRING_CONCAT, &erhs);
        let ceq = clhs.eqNode(&crhs);

        let llhs0 = nm.mkNode(Kind::STRING_LENGTH, &elhs[0]);
        let lrhs0 = nm.mkNode(Kind::STRING_LENGTH, &erhs[0]);
        let leq = llhs0.eqNode(&lrhs0);
        cdfwd.addTrustedStep(
            &leq,
            TrustId::MACRO_THEORY_REWRITE_RCONS,
            &[],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdfwd.addStep(
            &cpremises[0],
            ProofRule::CONCAT_UNIFY,
            &[ceq.clone(), leq.clone()],
            std::slice::from_ref(&falsen),
            false,
            CDPOverwrite::ASSUME_ONLY,
        );

        elhs[0] = erhs[0].clone();
        let clhs2 = nm.mkNode(Kind::STRING_CONCAT, &elhs);
        let mut cargs: Vec<Node> = Vec::new();
        let mut ccr = getCongRule(&clhs2, &mut cargs);
        let equiv = clhs2.eqNode(&clhs);
        let cp0s = cpremises[0][1].eqNode(&cpremises[0][0]);
        let reflEq = elhs[1].eqNode(&elhs[1]);
        cdfwd.addStep(
            &cp0s,
            ProofRule::SYMM,
            &[cpremises[0].clone()],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdfwd.addStep(
            &reflEq,
            ProofRule::REFL,
            &[],
            &[elhs[1].clone()],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdfwd.addStep(
            &equiv,
            ccr,
            &[cp0s.clone(), reflEq.clone()],
            &cargs,
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        let equiv2 = clhs2.eqNode(&crhs);
        cdfwd.addStep(
            &equiv2,
            ProofRule::TRANS,
            &[equiv.clone(), ceq.clone()],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdfwd.addStep(
            &cpremises[1],
            ProofRule::CONCAT_EQ,
            std::slice::from_ref(&equiv2),
            std::slice::from_ref(&falsen),
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdfwd.addStep(
            &Node::from(&eq[1]),
            ProofRule::AND_INTRO,
            &cpremises,
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        let r#impl = nm.mkNode(Kind::IMPLIES, (&ceq, &eq[1]));
        cdfwd.addStep(
            &r#impl,
            ProofRule::SCOPE,
            &[Node::from(&eq[1])],
            std::slice::from_ref(&ceq),
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdp.addProof(
            &cdfwd.getProofFor(&r#impl),
            CDPOverwrite::ASSUME_ONLY,
            false,
        );

        let cdrev = self.mkCDProof();
        cdrev.addStep(
            &cpremises[0],
            ProofRule::AND_ELIM,
            &[Node::from(&eq[1])],
            &[nm.mkConstInt(&Rational::from(0))],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdrev.addStep(
            &cpremises[1],
            ProofRule::AND_ELIM,
            &[Node::from(&eq[1])],
            &[nm.mkConstInt(&Rational::from(1))],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cargs.clear();
        ccr = getCongRule(&Node::from(&ceq[0]), &mut cargs);
        cdrev.addStep(
            &ceq,
            ccr,
            &cpremises,
            &cargs,
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        let implrev = nm.mkNode(Kind::IMPLIES, (&eq[1], &ceq));
        cdrev.addStep(
            &implrev,
            ProofRule::SCOPE,
            std::slice::from_ref(&ceq),
            &[Node::from(&eq[1])],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdp.addProof(
            &cdrev.getProofFor(&implrev),
            CDPOverwrite::ASSUME_ONLY,
            false,
        );

        let eqfinal = self.proveDualImplication(cdp, &r#impl, &implrev);

        if eq[0] != ceq {
            let eqs1 = eq[0][0].eqNode(&clhs);
            cdp.addTrustedStep(
                &eqs1,
                TrustId::MACRO_THEORY_REWRITE_RCONS,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let eqs2 = eq[0][1].eqNode(&crhs);
            cdp.addTrustedStep(
                &eqs2,
                TrustId::MACRO_THEORY_REWRITE_RCONS,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let equivSetup = eq[0].eqNode(&ceq);
            cargs.clear();
            ccr = getCongRule(&Node::from(&eq[0]), &mut cargs);
            cdp.addStep(
                &equivSetup,
                ccr,
                &[eqs1.clone(), eqs2.clone()],
                &cargs,
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            cdp.addStep(
                eq,
                ProofRule::TRANS,
                &[equivSetup.clone(), eqfinal.clone()],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        } else {
            Assert!(eqfinal == *eq);
        }
        true
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_STR_SPLIT_CTN or
    /// ProofRewriteRule::MACRO_STR_STRIP_ENDPOINTS.
    ///
    /// @param id The macro rule we are expanding.
    /// @param cdp The proof to add to.
    /// @param eq The rewrite proven by
    /// ProofRewriteRule::MACRO_STR_SPLIT_CTN or
    /// ProofRewriteRule::MACRO_STR_STRIP_ENDPOINTS.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofForOverlap(&self, id: ProofRewriteRule, cdp: &CDProof, eq: &Node) -> bool {
        let nm = self.base.nodeManager();
        Assert!(eq[0].getNumChildren() >= 2);
        let concat = Node::from(&eq[0][0]);
        let stype = concat.getType(None);
        let emp = Word::mkEmptyWord(&stype);
        let mut nchildpre: usize = 0;
        let rule: ProofRewriteRule;
        let mut premises: Vec<Node> = Vec::new();
        if id == ProofRewriteRule::MACRO_STR_SPLIT_CTN {
            Assert!(concat.getKind() == Kind::STRING_CONCAT);
            rule = ProofRewriteRule::STR_OVERLAP_SPLIT_CTN;
            Assert!(eq[1].getKind() == Kind::OR && eq[1][0].getKind() == Kind::STRING_CONTAINS);
            if eq[1][0][0].getKind() == Kind::STRING_CONCAT {
                nchildpre = eq[1][0][0].getNumChildren();
            } else if eq[1][0][0] != emp {
                nchildpre = 1;
            }
            let childpre: Vec<Node> = concat.begin().take(nchildpre).map(Node::from).collect();
            let cpre = utils::mkConcat(&childpre, &stype);
            let cmid = Node::from(&concat[nchildpre]);
            let childpost: Vec<Node> = concat.begin().skip(nchildpre + 1).map(Node::from).collect();
            let cpost = utils::mkConcat(&childpost, &stype);
            let cgroup = nm.mkNode(Kind::STRING_CONCAT, (&cpre, &cmid, &cpost));
            if concat != cgroup {
                let eqc = concat.eqNode(&cgroup);
                if !cdp.addStep(
                    &eqc,
                    ProofRule::ACI_NORM,
                    &[],
                    std::slice::from_ref(&eqc),
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                ) {
                    DebugUnhandled!();
                    return false;
                }
                premises.push(eqc);
            }
        } else {
            Assert!(id == ProofRewriteRule::MACRO_STR_STRIP_ENDPOINTS);
            let ae = Rc::new(ArithEntail::new(&nm, None, None));
            let se = Rc::new(StringsEntail::new(None, &ae));
            let srew = SequencesRewriter::new(&nm, &ae, &se, None);
            let mut nb: Vec<Node> = Vec::new();
            let mut nc1: Vec<Node> = Vec::new();
            let mut ne: Vec<Node> = Vec::new();
            let k = eq[0].getKind();
            let res = srew.rewriteViaMacroStrStripEndpoints(&eq[0], &mut nb, &mut nc1, &mut ne);
            if res != eq[1] {
                DebugUnhandled!();
                return false;
            }
            let mut nc2: Vec<Node> = Vec::new();
            utils::getConcat(&eq[0][1], &mut nc2);
            // The str-overlap-endpoints-* rules apply only if each stripped
            // endpoint is a single constant that has no overlap with the
            // corresponding endpoint of the second argument. Otherwise, we
            // strip in smaller steps.
            for i in 0..2 {
                let vec = if i == 0 { &nb } else { &ne };
                if vec.is_empty() {
                    continue;
                }
                let d = if i == 0 { &nc2[0] } else { &nc2[nc2.len() - 1] };
                if vec.len() != 1
                    || !vec[0].isConst()
                    || !d.isConst()
                    || Word::hasOverlap(&vec[0], d, i == 1)
                {
                    return self.ensureProofForStripEndpointsStepwise(cdp, eq, &nb, &ne);
                }
            }
            let mut newChildren: [Vec<Node>; 2] = [Vec::new(), Vec::new()];
            for i in 0..2 {
                let vec = if i == 0 { &nb } else { &ne };
                if i == 0 && k == Kind::STRING_INDEXOF {
                    Assert!(vec.is_empty());
                    continue;
                } else if i == 1 {
                    newChildren[0].push(emp.clone());
                    newChildren[1].push(emp.clone());
                }
                if vec.is_empty() {
                    newChildren[0].push(emp.clone());
                    newChildren[1].push(emp.clone());
                    continue;
                }
                if vec.len() != 1 {
                    DebugUnhandled!();
                    return false;
                }
                newChildren[0].push(vec[0].clone());
                Assert!(!nc2.is_empty());
                let index2 = if i == 0 { 0 } else { nc2.len() - 1 };
                if i == 0 {
                    newChildren[1].push(nc2[index2].clone());
                    nc2.remove(0);
                } else {
                    newChildren[1].push(nc2[index2].clone());
                    nc2.pop();
                }
            }
            let remIndex = if k == Kind::STRING_INDEXOF { 0 } else { 1 };
            newChildren[0][remIndex] = utils::mkConcat(&nc1, &stype);
            newChildren[1][remIndex] = utils::mkConcat(&nc2, &stype);
            let g1 = utils::mkConcat(&newChildren[0], &stype);
            let g2 = utils::mkConcat(&newChildren[1], &stype);
            if g1 != eq[0][0] {
                let eqc = eq[0][0].eqNode(&g1);
                cdp.addTrustedStep(
                    &eqc,
                    TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
                    &[],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                premises.push(eqc);
            }
            if g2 != eq[0][1] {
                if g1 == eq[0][0] {
                    let refl = eq[0][0].eqNode(&eq[0][0]);
                    cdp.addStep(
                        &refl,
                        ProofRule::REFL,
                        &[],
                        &[Node::from(&eq[0][0])],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                    premises.push(refl);
                }
                let eqc = eq[0][1].eqNode(&g2);
                if !cdp.addStep(
                    &eqc,
                    ProofRule::ACI_NORM,
                    &[],
                    std::slice::from_ref(&eqc),
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                ) {
                    DebugUnhandled!();
                    return false;
                }
                premises.push(eqc);
            }
            rule = match k {
                Kind::STRING_CONTAINS => ProofRewriteRule::STR_OVERLAP_ENDPOINTS_CTN,
                Kind::STRING_INDEXOF => ProofRewriteRule::STR_OVERLAP_ENDPOINTS_INDEXOF,
                Kind::STRING_REPLACE => ProofRewriteRule::STR_OVERLAP_ENDPOINTS_REPLACE,
                _ => return false,
            };
        }
        let mut input = Node::from(&eq[0]);
        let mut transEq: Vec<Node> = Vec::new();
        if !premises.is_empty() {
            let ceq = proveCong(&self.base.env(), cdp, &input, &premises);
            transEq.push(ceq.clone());
            input = Node::from(&ceq[1]);
        }
        let rr = self.base.env().getRewriter();
        let ret = rr.rewriteViaRule(rule, &input);
        if ret.isNull() {
            return false;
        }
        let equiv = input.eqNode(&ret);
        cdp.addTheoryRewriteStep(&equiv, rule, false, CDPOverwrite::ASSUME_ONLY);
        transEq.push(equiv);
        if ret != eq[1] {
            let eqpost = ret.eqNode(&eq[1]);
            cdp.addTrustedStep(
                &eqpost,
                TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            transEq.push(eqpost);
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

    /// Add a step to cdp proving eq by the RARE rule id, applied to the
    /// substitution subs for its variables. The conditions of the rule are
    /// added as trusted steps to be proven by rewriting.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The equality to prove.
    /// @param id The RARE rule.
    /// @param subs The terms to substitute for the variables of id.
    /// @return true if eq is the conclusion of id for subs, in which case a
    /// step was added to cdp.
    fn addDslRewriteStep(
        &self,
        cdp: &CDProof,
        eq: &Node,
        id: ProofRewriteRule,
        subs: &[Node],
    ) -> bool {
        let Some(rdb) = self.proofNodeManager().getChecker().getRewriteDatabase() else {
            return false;
        };
        let rpr = rdb.getRule(id);
        let vars = rpr.getVarList();
        if vars.len() != subs.len() || rpr.getConclusionFor(subs) != *eq {
            return false;
        }
        // the conditions of the rule are proven by rewriting
        let mut premises: Vec<Node> = Vec::new();
        for c in rpr.getConditions() {
            let sc = narySubstitute(c, vars, subs);
            cdp.addTrustedStep(
                &sc,
                TrustId::MACRO_THEORY_REWRITE_RCONS,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            premises.push(sc);
        }
        let mut args: Vec<Node> = vec![mkRewriteRuleNode(&self.base.nodeManager(), id)];
        args.extend_from_slice(subs);
        cdp.addStep(
            eq,
            ProofRule::DSL_REWRITE,
            &premises,
            &args,
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        true
    }

    /// Helper for ensureProofForStripEndpointsStepwise, which strips the
    /// next character c from the beginning of the first argument of a
    /// str.replace term, where a non-empty constant pre was already stripped
    /// from it. The current term curr is
    /// (str.++ pre (str.replace (str.++ c hay) s r)). We prove that curr is
    /// equal to (str.++ pre' (str.replace hay s r)), where pre' is the
    /// constant (str.++ pre c). We apply str-replace-strip-char-pre to the
    /// str.replace term and lift it to curr via congruence, and merge c into
    /// pre via ACI_NORM, EVALUATE and congruence.
    ///
    /// @param cdp The proof to add to.
    /// @param curr The current term, which is updated to the result.
    /// @param pre The constant already stripped from the beginning.
    /// @param c The character to strip.
    /// @param hay The components of the first argument of the str.replace
    /// term after c is stripped.
    /// @param transEq The steps of the overall transitivity proof, which we
    /// append the equalities proven by this method to.
    fn addReplaceStripStepUnderPrefix(
        &self,
        cdp: &CDProof,
        curr: &mut Node,
        pre: &Node,
        c: &Node,
        hay: &[Node],
        transEq: &mut Vec<Node>,
    ) {
        // curr is (str.++ pre (str.replace h s r)), where h is (str.++ c hay).
        let nm = self.base.nodeManager();
        Assert!(
            curr.getKind() == Kind::STRING_CONCAT && curr.getNumChildren() == 2 && curr[0] == **pre
        );
        let rcurr = Node::from(&curr[1]);
        Assert!(rcurr.getKind() == Kind::STRING_REPLACE);
        let stype = rcurr.getType(None);
        let rnext = nm.mkNode(
            Kind::STRING_REPLACE,
            (utils::mkConcat(hay, &stype), &rcurr[1], &rcurr[2]),
        );
        // (str.replace h s r) = (str.++ c (str.replace hay s r)), which is
        // justified by str-replace-strip-char-pre.
        let inner = nm.mkNode(Kind::STRING_CONCAT, (c, &rnext));
        let eqi = rcurr.eqNode(&inner);
        cdp.addTrustedStep(
            &eqi,
            TrustId::MACRO_THEORY_REWRITE_RCONS,
            &[],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        // (str.++ pre (str.replace h s r)) = (str.++ pre (str.++ c rnext))
        let lifted = nm.mkNode(Kind::STRING_CONCAT, (pre, &inner));
        let eqPreRefl = pre.eqNode(pre);
        cdp.addStep(
            &eqPreRefl,
            ProofRule::REFL,
            &[],
            std::slice::from_ref(pre),
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        let eqc = curr.eqNode(&lifted);
        let mut cargs: Vec<Node> = Vec::new();
        let cr = getCongRule(curr, &mut cargs);
        cdp.addStep(
            &eqc,
            cr,
            &[eqPreRefl, eqi],
            &cargs,
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        transEq.push(eqc);
        // (str.++ pre (str.++ c rnext)) = (str.++ (str.++ pre c) rnext)
        let pc = nm.mkNode(Kind::STRING_CONCAT, (pre, c));
        let grouped = nm.mkNode(Kind::STRING_CONCAT, (&pc, &rnext));
        let eqa = lifted.eqNode(&grouped);
        cdp.addStep(
            &eqa,
            ProofRule::ACI_NORM,
            &[],
            std::slice::from_ref(&eqa),
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        transEq.push(eqa);
        // (str.++ (str.++ pre c) rnext) = (str.++ pre' rnext), where pre' is
        // the constant obtained by evaluating (str.++ pre c).
        let prep = Word::mkWordFlatten(&[pre.clone(), c.clone()]);
        let eqe = pc.eqNode(&prep);
        cdp.addStep(
            &eqe,
            ProofRule::EVALUATE,
            &[],
            std::slice::from_ref(&pc),
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        let eqRnextRefl = rnext.eqNode(&rnext);
        cdp.addStep(
            &eqRnextRefl,
            ProofRule::REFL,
            &[],
            std::slice::from_ref(&rnext),
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        let next = nm.mkNode(Kind::STRING_CONCAT, (&prep, &rnext));
        let eqm = grouped.eqNode(&next);
        cargs.clear();
        let cr = getCongRule(&grouped, &mut cargs);
        cdp.addStep(
            &eqm,
            cr,
            &[eqe, eqRnextRefl],
            &cargs,
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        transEq.push(eqm);
        *curr = next;
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_STR_STRIP_ENDPOINTS, in the case where it
    /// cannot be proven by a single application of the
    /// str-overlap-endpoints-* rules. This is the case if a constant was
    /// stripped only partially and the stripped part overlaps with the second
    /// argument when considered in isolation, e.g.
    /// (str.contains (str.++ "aa" x) "ab") is rewritten to
    /// (str.contains (str.++ "a" x) "ab"), or if a component (str.from_int n)
    /// was stripped. We strip constants one character at a time, where each
    /// step is justified by the RARE rules str-contains-strip-char-pre/post or
    /// str-replace-strip-char-pre, and str.from_int components of
    /// str.contains via the RARE rules str-contains-strip-from-int-pre/post/
    /// post-char. We do not handle stripping constants from the end of
    /// str.replace or str.indexof terms here, nor sequence terms.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The rewrite proven by
    /// ProofRewriteRule::MACRO_STR_STRIP_ENDPOINTS.
    /// @param nb The components stripped from the beginning of the first
    /// argument of eq[0], as computed by rewriteViaMacroStrStripEndpoints.
    /// @param ne The components stripped from the end of the first argument
    /// of eq[0], as computed by rewriteViaMacroStrStripEndpoints.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofForStripEndpointsStepwise(
        &self,
        cdp: &CDProof,
        eq: &Node,
        nb: &[Node],
        ne: &[Node],
    ) -> bool {
        let nm = self.base.nodeManager();
        let n = Node::from(&eq[0]);
        let k = n.getKind();
        let stype = n[0].getType(None);
        // The RARE rules used below cannot be matched against the components
        // of constant sequences, hence we only handle strings.
        if !stype.isString() {
            return false;
        }
        let emp = Word::mkEmptyWord(&stype);
        let mut hay: Vec<Node> = Vec::new();
        utils::getConcat(&n[0], &mut hay);
        // The constant stripped from the beginning, which is only retained in
        // the result for str.replace.
        let mut pre = emp;
        // makes the current term, where h is the first argument of the
        // str.contains, str.indexof or str.replace term (eikon: given the
        // current pre, which cvc5's lambda captures by reference)
        let mkTermFor = |h: &Node, pre: &Node| -> Node {
            if k == Kind::STRING_REPLACE {
                let mut cc: Vec<Node> = Vec::new();
                if !Word::isEmpty(pre) {
                    cc.push(pre.clone());
                }
                cc.push(nm.mkNode(k, (h, &n[1], &n[2])));
                return utils::mkConcat(&cc, &stype);
            }
            let mut children: Vec<Node> = n.begin().map(Node::from).collect();
            children[0] = h.clone();
            nm.mkNode(k, &children)
        };
        // We use a separate proof, which we add to cdp only if we succeed.
        let cdps = self.mkCDProof();
        let mut curr = n.clone();
        let mut transEq: Vec<Node> = Vec::new();
        // adds a step from curr to the current term, which we prove by a RARE
        // rule (eikon: given what cvc5's lambda captures by reference)
        let addStripStep = |hay: &[Node], pre: &Node, curr: &mut Node, transEq: &mut Vec<Node>| {
            let next = mkTermFor(&utils::mkConcat(hay, &stype), pre);
            let eqs = curr.eqNode(&next);
            cdps.addTrustedStep(
                &eqs,
                TrustId::MACRO_THEORY_REWRITE_RCONS,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            transEq.push(eqs);
            *curr = next;
        };
        for i in 0..2 {
            let isPre = i == 0;
            for c in if isPre { nb } else { ne } {
                if hay.is_empty() {
                    return false;
                }
                let index = if isPre { 0 } else { hay.len() - 1 };
                let mut h = hay[index].clone();
                if c.isConst() {
                    // c is a prefix (resp. suffix) of the first (resp. last)
                    // component, which we strip one character at a time, each
                    // justified by str-*-strip-char-pre (resp.
                    // str-*-strip-char-post).
                    let clen = Word::getLength(c);
                    if !h.isConst()
                        || clen > Word::getLength(&h)
                        || (if isPre {
                            !Word::hasPrefix(&h, c)
                        } else {
                            !Word::hasSuffix(&h, c)
                        })
                    {
                        return false;
                    }
                    for _ in 0..clen {
                        let hlen = Word::getLength(&h);
                        if isPre {
                            let firstChar = Word::prefix(&h, 1);
                            h = Word::suffix(&h, hlen - 1);
                            if Word::isEmpty(&h) {
                                hay.remove(0);
                            } else {
                                hay[0] = h.clone();
                            }
                            if k == Kind::STRING_REPLACE && !Word::isEmpty(&pre) {
                                self.addReplaceStripStepUnderPrefix(
                                    &cdps,
                                    &mut curr,
                                    &pre,
                                    &firstChar,
                                    &hay,
                                    &mut transEq,
                                );
                                pre = Node::from(&curr[0]);
                                continue;
                            }
                            pre = Word::mkWordFlatten(&[pre.clone(), firstChar]);
                            addStripStep(&hay, &pre, &mut curr, &mut transEq);
                            continue;
                        }
                        // We only handle str.contains when stripping from the
                        // end. Note that str-contains-strip-char-post applies
                        // to a first argument (str.++ t c) where t is not
                        // flattened, hence we do not prove it via a rewrite
                        // (whose proof would flatten t), but instead group the
                        // first argument and apply the rule directly.
                        if k != Kind::STRING_CONTAINS || !stype.isString() {
                            return false;
                        }
                        let lastChar = Word::suffix(&h, 1);
                        h = Word::prefix(&h, hlen - 1);
                        if Word::isEmpty(&h) {
                            hay.pop();
                        } else {
                            let last = hay.len() - 1;
                            hay[last] = h.clone();
                        }
                        if hay.is_empty() {
                            return false;
                        }
                        let t = utils::mkConcat(&hay, &stype);
                        let grouped =
                            mkTermFor(&nm.mkNode(Kind::STRING_CONCAT, (&t, &lastChar)), &pre);
                        let eqg = curr.eqNode(&grouped);
                        cdps.addTrustedStep(
                            &eqg,
                            TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
                            &[],
                            &[],
                            false,
                            CDPOverwrite::ASSUME_ONLY,
                        );
                        transEq.push(eqg);
                        let next = mkTermFor(&t, &pre);
                        let eqs = grouped.eqNode(&next);
                        if !self.addDslRewriteStep(
                            &cdps,
                            &eqs,
                            ProofRewriteRule::STR_CONTAINS_STRIP_CHAR_POST,
                            &[t, lastChar, Node::from(&n[1])],
                        ) {
                            return false;
                        }
                        transEq.push(eqs);
                        curr = next;
                    }
                } else if *c == h && c.getKind() == Kind::STRING_ITOS && k == Kind::STRING_CONTAINS
                {
                    // justified by str-contains-strip-from-int-pre (resp. post
                    // or post-char)
                    hay.remove(index);
                    addStripStep(&hay, &pre, &mut curr, &mut transEq);
                } else {
                    return false;
                }
            }
        }
        if curr != eq[1] {
            let eqpost = curr.eqNode(&eq[1]);
            cdps.addTrustedStep(
                &eqpost,
                TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            transEq.push(eqpost);
        }
        if transEq.is_empty() {
            return false;
        }
        if transEq.len() > 1 {
            cdps.addStep(
                eq,
                ProofRule::TRANS,
                &transEq,
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        cdp.addProof(&cdps.getProofFor(eq), CDPOverwrite::ASSUME_ONLY, false);
        true
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_STR_COMPONENT_CTN.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The rewrite proven by
    /// ProofRewriteRule::MACRO_STR_COMPONENT_CTN.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofForStrComponentCtn(&self, cdp: &CDProof, eq: &Node) -> bool {
        Assert!(eq[0].getKind() == Kind::STRING_CONTAINS);
        let ae = Rc::new(ArithEntail::new(&self.base.nodeManager(), None, None));
        let se = StringsEntail::new(None, &ae);
        let mut nc1: Vec<Node> = Vec::new();
        let mut nc2: Vec<Node> = Vec::new();
        utils::getConcat(&eq[0][0], &mut nc1);
        utils::getConcat(&eq[0][1], &mut nc2);
        let mut nc1rb: Vec<Node> = Vec::new();
        let mut nc1re: Vec<Node> = Vec::new();
        if se.componentContains(&mut nc1, &nc2, &mut nc1rb, &mut nc1re, Some(true), None) == -1 {
            return false;
        }
        let stype = eq[0][0].getType(None);
        let nm = self.base.nodeManager();
        let mut cc: Vec<Node> = Vec::new();
        if !nc1rb.is_empty() {
            cc.push(utils::mkConcat(&nc1rb, &stype));
        }
        if !nc1.is_empty() {
            cc.push(utils::mkConcat(&nc1, &stype));
        }
        if !nc1re.is_empty() {
            cc.push(utils::mkConcat(&nc1re, &stype));
        }
        let cg = utils::mkConcat(&cc, &stype);
        let equiv = eq[0][0].eqNode(&cg);
        cdp.addTrustedStep(
            &equiv,
            TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
            &[],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        let mut cargs: Vec<Node> = Vec::new();
        let cr = getCongRule(&Node::from(&eq[0]), &mut cargs);
        let refl = eq[0][1].eqNode(&eq[0][1]);
        let ctng = nm.mkNode(Kind::STRING_CONTAINS, (&cg, &eq[0][1]));
        let eq1 = eq[0].eqNode(&ctng);
        cdp.addStep(
            &refl,
            ProofRule::REFL,
            &[],
            &[Node::from(&eq[0][1])],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdp.addStep(
            &eq1,
            cr,
            &[equiv.clone(), refl.clone()],
            &cargs,
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        let eq2 = ctng.eqNode(&eq[1]);
        cdp.addTrustedStep(
            &eq2,
            TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
            &[],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdp.addStep(
            eq,
            ProofRule::TRANS,
            &[eq1.clone(), eq2.clone()],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        true
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_STR_COMPONENT_NCTN, i.e.
    /// (str.contains t (str.++ s_1 ... s_n)) = false. We find a constant
    /// component s_i of length greater than one such that
    /// (str.contains t s_i) rewrites to false, and apply the RARE rule
    /// str-contains-concat-find-contra with z := s_i. We do not rely on RARE
    /// matching here, since it splits string constants into characters and
    /// hence cannot match z to s_i.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The rewrite proven by
    /// ProofRewriteRule::MACRO_STR_COMPONENT_NCTN.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofForStrComponentNctn(&self, cdp: &CDProof, eq: &Node) -> bool {
        let ctn = Node::from(&eq[0]);
        if ctn.getKind() != Kind::STRING_CONTAINS || !eq[1].isConst() || *eq[1].getConst::<bool>() {
            return false;
        }
        let nm = self.base.nodeManager();
        let mut nc2: Vec<Node> = Vec::new();
        utils::getConcat(&ctn[1], &mut nc2);
        for i in 0..nc2.len() {
            if !nc2[i].isConst() || Word::getLength(&nc2[i]) <= 1 {
                continue;
            }
            let ctnc = nm.mkNode(Kind::STRING_CONTAINS, (&ctn[0], &nc2[i]));
            let r = self.base.env().getRewriter().rewrite(&ctnc);
            if !r.isConst() || *r.getConst::<bool>() {
                continue;
            }
            // str-contains-concat-find-contra has variables (xs z y zs)
            let xs: Vec<Node> = nc2[..i].to_vec();
            let zs: Vec<Node> = nc2[i + 1..].to_vec();
            let subs = [
                nm.mkNode(Kind::SEXPR, &xs),
                nc2[i].clone(),
                Node::from(&ctn[0]),
                nm.mkNode(Kind::SEXPR, &zs),
            ];
            if self.addDslRewriteStep(
                cdp,
                eq,
                ProofRewriteRule::STR_CONTAINS_CONCAT_FIND_CONTRA,
                &subs,
            ) {
                return true;
            }
        }
        false
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_STR_CONST_NCTN_CONCAT.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The rewrite proven by
    /// ProofRewriteRule::MACRO_STR_CONST_NCTN_CONCAT.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofForStrConstNCtnConcat(&self, cdp: &CDProof, eq: &Node) -> bool {
        Assert!(eq[0].getKind() == Kind::STRING_CONTAINS);
        let nm = self.base.nodeManager();
        let env = self.base.env();
        let pc = self.proofNodeManager().getChecker();
        let eq0 = Node::from(&eq[0]);
        let er = pc.checkDebug(
            ProofRule::STRING_EAGER_REDUCTION,
            &[],
            std::slice::from_ref(&eq0),
            &Node::null(),
        );
        Assert!(!er.isNull());
        cdp.addStep(
            &er,
            ProofRule::STRING_EAGER_REDUCTION,
            &[],
            std::slice::from_ref(&eq0),
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        let truen = nm.mkConst(&true);
        let eqt = eq[0].eqNode(&truen);
        cdp.addStep(
            &eqt,
            ProofRule::TRUE_INTRO,
            std::slice::from_ref(&eq0),
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        let eqi = proveCong(&env, cdp, &er, std::slice::from_ref(&eqt));
        if eqi.isNull() {
            DebugUnhandled!();
            return false;
        }
        AlwaysAssert!(eqi[1].getKind() == Kind::ITE);
        let eqi2 = eqi[1].eqNode(&eqi[1][1]);
        cdp.addTrustedStep(
            &eqi2,
            TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
            &[],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );

        let ere = er.eqNode(&eqi[1][1]);
        cdp.addStep(
            &ere,
            ProofRule::TRANS,
            &[eqi.clone(), eqi2.clone()],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdp.addStep(
            &Node::from(&eqi[1][1]),
            ProofRule::EQ_RESOLVE,
            &[er.clone(), ere.clone()],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );

        let concat = Node::from(&eqi[1][1][1]);
        AlwaysAssert!(concat.getKind() == Kind::STRING_CONCAT && concat.getNumChildren() == 3);
        let mut cf = concat.clone();
        let mut eqsf = Node::from(&eqi[1][1]);
        if concat[1].getKind() == Kind::STRING_CONCAT {
            let mut cc: Vec<Node> = Vec::new();
            cc.push(Node::from(&concat[0]));
            cc.extend(concat[1].begin().map(Node::from));
            cc.push(Node::from(&concat[2]));
            cf = nm.mkNode(Kind::STRING_CONCAT, &cc);
            let eqa = concat.eqNode(&cf);
            if !cdp.addStep(
                &eqa,
                ProofRule::ACI_NORM,
                &[],
                std::slice::from_ref(&eqa),
                false,
                CDPOverwrite::ASSUME_ONLY,
            ) {
                DebugUnhandled!();
                return false;
            }
            eqsf = eqi[1][1][0].eqNode(&cf);
            cdp.addStep(
                &eqsf,
                ProofRule::TRANS,
                &[Node::from(&eqi[1][1]), eqa.clone()],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        let eqsfs = self.proveSymm(cdp, &eqsf);

        let mem = self.proveGeneralReMembership(cdp, &cf);

        let memc = proveCong(&env, cdp, &mem, std::slice::from_ref(&eqsfs));

        let rr = env.getRewriter();
        let res = rr.rewriteViaRule(ProofRewriteRule::STR_IN_RE_EVAL, &Node::from(&memc[1]));
        if res.isNull() || res != eq[1] {
            DebugUnhandled!();
            return false;
        }
        let eqf = memc[1].eqNode(&res);
        cdp.addTheoryRewriteStep(
            &eqf,
            ProofRewriteRule::STR_IN_RE_EVAL,
            false,
            CDPOverwrite::ASSUME_ONLY,
        );

        let meqf = mem.eqNode(&eq[1]);
        cdp.addStep(
            &meqf,
            ProofRule::TRANS,
            &[memc.clone(), eqf.clone()],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );

        cdp.addStep(
            &Node::from(&eq[1]),
            ProofRule::EQ_RESOLVE,
            &[mem.clone(), meqf.clone()],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );

        let nctn = eq[0].notNode();
        cdp.addStep(
            &nctn,
            ProofRule::SCOPE,
            &[Node::from(&eq[1])],
            std::slice::from_ref(&eq0),
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdp.addStep(
            eq,
            ProofRule::FALSE_INTRO,
            std::slice::from_ref(&nctn),
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );

        true
    }

    /// Elaborate a rewrite eq that was proven by
    /// ProofRewriteRule::MACRO_STR_IN_RE_INCLUSION.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The rewrite proven by
    /// ProofRewriteRule::MACRO_STR_IN_RE_INCLUSION.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofForStrInReInclusion(&self, cdp: &CDProof, eq: &Node) -> bool {
        Assert!(eq[0].getKind() == Kind::STRING_IN_REGEXP);
        let nm = self.base.nodeManager();
        let env = self.base.env();
        let truen = Node::from(&eq[1]);
        Assert!(truen.isConst() && *truen.getConst::<bool>());

        let trivMemc = self.proveGeneralReMembership(cdp, &Node::from(&eq[0][0]));

        let comp = nm.mkNode(Kind::REGEXP_COMPLEMENT, &eq[0][1]);
        let inter = nm.mkNode(Kind::REGEXP_INTER, (&trivMemc[1], &comp));
        let rr = env.getRewriter();
        let res = rr.rewriteViaRule(ProofRewriteRule::RE_INTER_INCLUSION, &inter);
        if res.isNull() {
            DebugUnhandled!();
            return false;
        }
        let inclusionEq = inter.eqNode(&res);
        cdp.addTheoryRewriteStep(
            &inclusionEq,
            ProofRewriteRule::RE_INTER_INCLUSION,
            false,
            CDPOverwrite::ASSUME_ONLY,
        );

        let memNeg = eq[0].notNode();
        let memComp = nm.mkNode(Kind::STRING_IN_REGEXP, (&eq[0][0], &comp));
        let compEq = memNeg.eqNode(&memComp);
        cdp.addTrustedStep(
            &compEq,
            TrustId::MACRO_THEORY_REWRITE_RCONS,
            &[],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdp.addStep(
            &memComp,
            ProofRule::EQ_RESOLVE,
            &[memNeg.clone(), compEq.clone()],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );

        let imem = nm.mkNode(Kind::STRING_IN_REGEXP, (&eq[0][0], &inter));
        cdp.addStep(
            &imem,
            ProofRule::RE_INTER,
            &[trivMemc.clone(), memComp.clone()],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );

        let meq = proveCong(&env, cdp, &imem, &[Node::null(), inclusionEq.clone()]);
        Assert!(!meq.isNull());
        let noneMem = Node::from(&meq[1]);

        let falsen = nm.mkConst(&false);
        let noneFalseEq = noneMem.eqNode(&falsen);
        cdp.addTrustedStep(
            &noneFalseEq,
            TrustId::MACRO_THEORY_REWRITE_RCONS,
            &[],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );

        let imemFalse = imem.eqNode(&falsen);
        cdp.addStep(
            &imemFalse,
            ProofRule::TRANS,
            &[meq.clone(), noneFalseEq.clone()],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdp.addStep(
            &falsen,
            ProofRule::EQ_RESOLVE,
            &[imem.clone(), imemFalse.clone()],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );

        let memDoubleNeg = memNeg.notNode();
        cdp.addStep(
            &memDoubleNeg,
            ProofRule::SCOPE,
            std::slice::from_ref(&falsen),
            std::slice::from_ref(&memNeg),
            false,
            CDPOverwrite::ASSUME_ONLY,
        );

        let deq = memDoubleNeg.eqNode(&eq[0]);
        cdp.addTrustedStep(
            &deq,
            TrustId::MACRO_THEORY_REWRITE_RCONS,
            &[],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdp.addStep(
            &Node::from(&eq[0]),
            ProofRule::EQ_RESOLVE,
            &[memDoubleNeg.clone(), deq.clone()],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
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

    /// Add to cdp a proof of eq from free assumption eqi, where eqi is the result
    /// of term conversion via ProofRewriteDbNodeConverter.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The original equality.
    /// @param eqi The equality after conversion.
    fn ensureProofForEncodeTransform(&self, cdp: &CDProof, eq: &Node, eqi: &Node) {
        let rdnc = ProofRewriteDbNodeConverter::new(&self.base.env());
        let pfn = rdnc
            .convert(eq)
            .expect("the RARE term conversion has a proof");
        let equiv = eq.eqNode(eqi);
        Assert!(pfn.getResult() == equiv);
        cdp.addProof(&pfn, CDPOverwrite::ASSUME_ONLY, false);
        let equivs = eqi.eqNode(eq);
        cdp.addStep(
            &equivs,
            ProofRule::SYMM,
            std::slice::from_ref(&equiv),
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdp.addStep(
            eq,
            ProofRule::EQ_RESOLVE,
            &[eqi.clone(), equivs.clone()],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
    }

    /// @param cdp The proof to add to.
    /// @param eq The rewrite that can be proven by ProofRule::ARITH_POLY_NORM_REL.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofForArithPolyNormRel(&self, cdp: &CDProof, eq: &Node) -> bool {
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

    /// Prove that any string term is in a regular expression that characterizes
    /// it. Return the proven regular expression. For example, given
    /// (str.++ x "A" y), this method returns
    /// (str.in_re (str.++ x "A" y) (re.++ Sigma* (str.to_re "A") Sigma*)).
    fn proveGeneralReMembership(&self, cdp: &CDProof, n: &Node) -> Node {
        let nm = self.base.nodeManager();
        let re = RegExpEntail::new(&nm, None);
        let gre = re.getGeneralizedConstRegExp(n);
        Assert!(!gre.isNull());
        let mut ncs: Vec<Node> = Vec::new();
        let mut rcs: Vec<Node> = Vec::new();
        if n.getKind() == Kind::STRING_CONCAT {
            Assert!(gre.getKind() == Kind::REGEXP_CONCAT);
            ncs.extend(n.begin().map(Node::from));
            rcs.extend(gre.begin().map(Node::from));
        } else {
            ncs.push(n.clone());
            rcs.push(gre.clone());
        }
        Assert!(ncs.len() == rcs.len());
        let mut premises: Vec<Node> = Vec::new();
        for i in 0..rcs.len() {
            let mem = nm.mkNode(Kind::STRING_IN_REGEXP, (&ncs[i], &rcs[i]));
            cdp.addTrustedStep(
                &mem,
                TrustId::MACRO_THEORY_REWRITE_RCONS,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            premises.push(mem);
        }
        if premises.len() == 1 {
            return premises[0].clone();
        }
        let pc = self.proofNodeManager().getChecker();
        let memc = pc.checkDebug(ProofRule::RE_CONCAT, &premises, &[], &Node::null());
        cdp.addStep(
            &memc,
            ProofRule::RE_CONCAT,
            &premises,
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        memc
    }

    /// Prove symmetry of equality eq, in particular this proves eq[1] == eq[0]
    /// where eq is an equality and adds it to cdp.
    fn proveSymm(&self, cdp: &CDProof, eq: &Node) -> Node {
        Assert!(eq.getKind() == Kind::EQUAL);
        let eqs = eq[1].eqNode(&eq[0]);
        cdp.addStep(
            &eqs,
            ProofRule::SYMM,
            std::slice::from_ref(eq),
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        eqs
    }

    /// Assuming cdp has proofs of (=> A B) and (=> B A), this ensures we
    /// have a proof of (= A B).
    fn proveDualImplication(&self, cdp: &CDProof, r#impl: &Node, implRev: &Node) -> Node {
        Assert!(
            r#impl.getKind() == Kind::IMPLIES
                && implRev.getKind() == Kind::IMPLIES
                && r#impl[0] == implRev[1]
                && r#impl[1] == implRev[0]
        );
        let nm = self.base.nodeManager();
        let dualImpl = nm.mkNode(Kind::AND, (r#impl, implRev));
        cdp.addStep(
            &dualImpl,
            ProofRule::AND_INTRO,
            &[r#impl.clone(), implRev.clone()],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        let eqfinal = r#impl[0].eqNode(&r#impl[1]);
        let dualImplEq = nm.mkNode(Kind::EQUAL, (&dualImpl, &eqfinal));
        cdp.addTrustedStep(
            &dualImplEq,
            TrustId::MACRO_THEORY_REWRITE_RCONS,
            &[],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdp.addStep(
            &eqfinal,
            ProofRule::EQ_RESOLVE,
            &[dualImpl.clone(), dualImplEq.clone()],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        eqfinal
    }
}
