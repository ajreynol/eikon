//! Port of src/theory/bv/macro_rewrite_elaborator.{h,cpp}.
//!
//! Methods for elaborating MACRO_BV_* proof rewrites. Trace output is
//! omitted, as in the safe build.

use std::rc::Rc;

use crate::expr::aci_norm::{getNullTerminator, isACINorm};
use crate::expr::node::Node;
use crate::proof::conv_proof_generator::TConvProofGenerator;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::CDPOverwrite;
use crate::proof::proof_node_algorithm::getCongRule;
use crate::proof::trust_id::TrustId;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::bv::theory_bv_rewrite_rules::{
    RewriteRule, RewriteRuleId::ConcatExtractMerge, RewriteRuleId::ExtractConcat,
};
use crate::theory::bv::utils;
use crate::util::bitvector::BitVectorZeroExtend;
use crate::{Assert, AssertEqual, DebugUnhandled, Kind, ProofRewriteRule, ProofRule};

/// Methods for elaborating MACRO_BV_* proof rewrites. This class is called
/// during RARE proof reconstruction.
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

    /// eikon: a term conversion proof generator as cvc5's `tcpg(d_env)`
    /// makes it, with the default arguments.
    fn mkTConvProofGenerator(&self) -> TConvProofGenerator {
        TConvProofGenerator::new(&self.base.env(), None, None, None, None, None, None)
    }

    /// Elaborate a rewrite eq that was proven by a macro rewrite rule.
    ///
    /// @param cdp The proof to add to.
    /// @param id The (macro) rewrite id that proved the rewrite.
    /// @param eq The rewrite proven.
    /// @return true if added a closed proof of eq to cdp.
    pub fn ensureProofFor(&self, cdp: &CDProof, id: ProofRewriteRule, eq: &Node) -> bool {
        Assert!(eq.getKind() == Kind::EQUAL);
        match id {
            ProofRewriteRule::MACRO_BV_OR_SIMPLIFY
            | ProofRewriteRule::MACRO_BV_AND_SIMPLIFY
            | ProofRewriteRule::MACRO_BV_XOR_SIMPLIFY => self.ensureProofForSimplify(cdp, eq),
            ProofRewriteRule::MACRO_BV_CONCAT_EXTRACT_MERGE
            | ProofRewriteRule::MACRO_BV_CONCAT_CONSTANT_MERGE => {
                self.ensureProofForConcatMerge(cdp, id, eq)
            }
            ProofRewriteRule::MACRO_BV_EXTRACT_CONCAT => self.ensureProofForExtractConcat(cdp, eq),
            ProofRewriteRule::MACRO_BV_MULT_SLT_MULT => self.ensureProofForMultSltMult(cdp, eq),
            ProofRewriteRule::MACRO_BV_AND_OR_XOR_CONCAT_PULLUP => {
                self.ensureProofForAndOrXorConcatPullup(cdp, eq)
            }
            _ => false,
        }
    }

    /// Elaborate a rewrite eq that was proven by a simplify rule.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The rewrite proven.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofForSimplify(&self, cdp: &CDProof, eq: &Node) -> bool {
        // below, we group all of the constant children into one nested
        // child, prove the grouping by ACI_NORM, evaluate the constant
        // child, then prove the equality by another instance of ACI_NORM
        // if necessary.
        let nm = self.base.nodeManager();
        let k = eq[0].getKind();
        let mut consts: Vec<Node> = Vec::new();
        let mut nconsts: Vec<Node> = Vec::new();
        for cc in eq[0].begin() {
            if cc.isConst() {
                consts.push(Node::from(cc));
            } else {
                nconsts.push(Node::from(cc));
            }
        }
        if consts.len() <= 1 || nconsts.is_empty() {
            // As a corner case, (xor (not a) a) --> #b1111 is not handled by
            // RARE reconstruction, we do (xor (not a) a) --> (xor (not a) a
            // #b0000) --> #b1111 instead.
            if k == Kind::BITVECTOR_XOR && eq[1].isConst() {
                let mut children: Vec<Node> = eq[0].begin().map(Node::from).collect();
                let nil = getNullTerminator(&nm, k, &eq[1].getType(None));
                children.push(nil);
                let t = nm.mkNode(Kind::BITVECTOR_XOR, &children);
                let equiv = eq[0].eqNode(&t);
                cdp.addStep(
                    &equiv,
                    ProofRule::ACI_NORM,
                    &[],
                    std::slice::from_ref(&equiv),
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                let equiv2 = t.eqNode(&eq[1]);
                // just try simple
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
                    &[equiv, equiv2],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                return true;
            }
            return false;
        }
        let mut transEq: Vec<Node> = Vec::new();
        let cc = nm.mkNode(k, &consts);
        nconsts.insert(0, cc.clone());
        let eq0c = nm.mkNode(k, &nconsts);
        let equiv1 = eq[0].eqNode(&eq0c);
        cdp.addStep(
            &equiv1,
            ProofRule::ACI_NORM,
            &[],
            std::slice::from_ref(&equiv1),
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        transEq.push(equiv1);
        let ccr = self.base.evaluate(&cc, &[], &[], true);
        let ceq = cc.eqNode(&ccr);
        cdp.addTrustedStep(
            &ceq,
            TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
            &[],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        let premises = vec![ceq];
        let equiv2 = self.proveCong(cdp, &eq0c, &premises);
        Assert!(equiv2.getKind() == Kind::EQUAL);
        transEq.push(equiv2.clone());
        if equiv2[1] != eq[1] {
            // could be ACI_NORM or ABSORB, just send generic subgoal.
            let equiv3 = equiv2[1].eqNode(&eq[1]);
            cdp.addTrustedStep(
                &equiv3,
                TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            transEq.push(equiv3);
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

    /// Elaborate a rewrite eq that was proven by a concat merge rule.
    ///
    /// @param cdp The proof to add to.
    /// @param id The (macro) rewrite id that proved the rewrite.
    /// @param eq The rewrite proven.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofForConcatMerge(&self, cdp: &CDProof, id: ProofRewriteRule, eq: &Node) -> bool {
        // below, we group portions of the concatenation into a form in which
        // they can be rewritten in isolation. We prove the grouping by
        // ACI_NORM, then prove the individual rewrites by either a RARE rule
        // for ConcatExtractMerge (if merging extracts) or by evaluate (if
        // merging constants).
        let nm = self.base.nodeManager();
        let concat = Node::from(&eq[0]);
        let mut children: Vec<Node> = Vec::new();
        let mut curr: Vec<Node> = Vec::new();
        let mut currRew = Node::null();
        let mut ck = Kind::UNDEFINED_KIND;
        let tcpg = self.mkTConvProofGenerator();
        let nchild = concat.getNumChildren();
        for i in 0..=nchild {
            let next = if i < nchild {
                Node::from(&concat[i])
            } else {
                Node::null()
            };
            let mut merged = false;
            if !curr.is_empty()
                && next.getKind() == ck
                && ((ck == Kind::CONST_BITVECTOR
                    && id == ProofRewriteRule::MACRO_BV_CONCAT_CONSTANT_MERGE)
                    || (ck == Kind::BITVECTOR_EXTRACT
                        && id == ProofRewriteRule::MACRO_BV_CONCAT_EXTRACT_MERGE))
            {
                if ck == Kind::BITVECTOR_EXTRACT {
                    Assert!(curr.len() == 1);
                    curr[0] = nm.mkNode(Kind::BITVECTOR_CONCAT, (&curr[0], &next));
                    currRew = nm.mkNode(Kind::BITVECTOR_CONCAT, (&currRew, &next));
                    let rcr = RewriteRule::<{ ConcatExtractMerge as u32 }>::run::<true>(&currRew);
                    if rcr != currRew {
                        // single rewrite step
                        tcpg.addRewriteStep(
                            &currRew,
                            &rcr,
                            None,
                            Some(false),
                            Some(TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE),
                            None,
                            None,
                        );
                        currRew = rcr;
                        merged = true;
                    } else {
                        // An adjacent extract, but one that did not merge. We
                        // undo the concatenation of next to curr[0]. Note that
                        // curr[0] must be the original (unmerged) term, as it
                        // is related to the input by ACI_NORM below, whereas
                        // currRew[0] is its merged form.
                        curr[0] = Node::from(&curr[0][0]);
                    }
                } else {
                    Assert!(ck == Kind::CONST_BITVECTOR);
                    curr.push(next.clone());
                    merged = true;
                }
            }
            if !merged {
                if !curr.is_empty() {
                    let rem;
                    if curr.len() > 1 {
                        rem = nm.mkNode(Kind::BITVECTOR_CONCAT, &curr);
                        let rr = self.base.evaluate(&rem, &[], &[], true);

                        tcpg.addRewriteStep_rule(
                            &rem,
                            &rr,
                            ProofRule::EVALUATE,
                            &[],
                            std::slice::from_ref(&rem),
                            None,
                            None,
                        );
                    } else {
                        rem = curr[0].clone();
                    }
                    children.push(rem);
                    curr.clear();
                }
                ck = next.getKind();
                currRew = next.clone();
                curr.push(next);
            }
        }
        let gc = if children.len() == 1 {
            children[0].clone()
        } else {
            nm.mkNode(Kind::BITVECTOR_CONCAT, &children)
        };
        let equiv1 = eq[0].eqNode(&gc);
        cdp.addStep(
            &equiv1,
            ProofRule::ACI_NORM,
            &[],
            std::slice::from_ref(&equiv1),
            false,
            CDPOverwrite::ASSUME_ONLY,
        );

        let pfn = tcpg.getProofForRewriting(&gc);
        cdp.addProof(&pfn, CDPOverwrite::ASSUME_ONLY, false);
        let equiv2 = pfn.getResult();
        if equiv2[1] == eq[1] {
            cdp.addStep(
                eq,
                ProofRule::TRANS,
                &[equiv1, equiv2],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            return true;
        }
        DebugUnhandled!("...mismatch {} {}", equiv2[1].toString(), eq[1].toString());
        false
    }

    /// Elaborate a rewrite eq that was proven by MACRO_BV_EXTRACT_CONCAT.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The rewrite proven.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofForExtractConcat(&self, cdp: &CDProof, eq: &Node) -> bool {
        // Below, we curry the bvconcat and then apply ExtractConcat to each 2
        // argument bv concat in isolation. We prove the currying via ACI_NORM
        // and then prove the result (which is curried) is equivalent to the
        // right hand side with another application of ACI_NORM.
        let nm = self.base.nodeManager();
        Assert!(eq[0].getKind() == Kind::BITVECTOR_EXTRACT);
        let concat = Node::from(&eq[0][0]);
        Assert!(concat.getKind() == Kind::BITVECTOR_CONCAT);
        let mut curr = Node::from(&concat[0]);
        for i in 1..concat.getNumChildren() {
            curr = nm.mkNode(Kind::BITVECTOR_CONCAT, (&curr, &concat[i]));
        }
        let ceq = concat.eqNode(&curr);
        cdp.addStep(
            &ceq,
            ProofRule::ACI_NORM,
            &[],
            std::slice::from_ref(&ceq),
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        let mut transEq: Vec<Node> = Vec::new();
        let equiv1 = self.proveCong(cdp, &Node::from(&eq[0]), &[ceq]);
        transEq.push(equiv1.clone());
        Assert!(equiv1.getKind() == Kind::EQUAL);
        let mut exc = Node::from(&equiv1[1]);
        let tcpg = self.mkTConvProofGenerator();
        while RewriteRule::<{ ExtractConcat as u32 }>::applies(&exc) {
            let excr = RewriteRule::<{ ExtractConcat as u32 }>::run::<false>(&exc);
            Assert!(exc != excr);
            // single rewrite step
            tcpg.addRewriteStep(
                &exc,
                &excr,
                None,
                Some(true),
                Some(TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE),
                None,
                None,
            );
            if excr.getKind() == Kind::BITVECTOR_EXTRACT {
                exc = excr;
            } else if excr.getKind() == Kind::BITVECTOR_CONCAT {
                Assert!(excr.getNumChildren() == 2);
                exc = Node::from(&excr[0]);
            } else {
                break;
            }
        }

        let pfn = tcpg.getProofForRewriting(&Node::from(&equiv1[1]));
        cdp.addProof(&pfn, CDPOverwrite::ASSUME_ONLY, false);
        let equiv2 = pfn.getResult();
        transEq.push(equiv2.clone());
        if equiv2[1] != eq[1] {
            if isACINorm(&Node::from(&equiv2[1]), &Node::from(&eq[1])) {
                let equiv3 = equiv2[1].eqNode(&eq[1]);
                cdp.addStep(
                    &equiv3,
                    ProofRule::ACI_NORM,
                    &[],
                    std::slice::from_ref(&equiv3),
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                transEq.push(equiv3);
            } else {
                return false;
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

    /// Elaborate a rewrite eq that was proven by MACRO_BV_MULT_SLT_MULT.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The rewrite proven.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofForMultSltMult(&self, cdp: &CDProof, eq: &Node) -> bool {
        // the rewrites below ensure we match the form of RARE rewrites
        // bv-mult-slt-mult-1 and bv-mult-slt-mult-2 by turning concatenation
        // with zero into a zero extend, and flipping multiplication if
        // applicable.
        let nm = self.base.nodeManager();
        Assert!(eq[0].getKind() == Kind::BITVECTOR_SLT);
        let tcpg = self.mkTConvProofGenerator();
        let mut rhs1 = Node::null();
        for i in 0..2 {
            Assert!(eq[0][i].getKind() == Kind::BITVECTOR_MULT);
            Assert!(eq[0][i].getNumChildren() == 2);
            let mut ch: Vec<Node> = Vec::new();
            for j in 0..2 {
                let n = Node::from(&eq[0][i][j]);
                if n.getKind() == Kind::BITVECTOR_CONCAT {
                    let sz = utils::getSize(&n[0]);
                    if n[0] == utils::mkZero(&nm, sz) {
                        // turn concatenation with zero into zero extend
                        let zext = nm.mkConst(&BitVectorZeroExtend::new(sz));
                        let nze = nm.mkNode(&zext, &n[1]);
                        tcpg.addRewriteStep(
                            &n,
                            &nze,
                            None,
                            Some(false),
                            Some(TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE),
                            None,
                            None,
                        );
                        ch.push(nze);
                        continue;
                    }
                }
                ch.push(n);
            }
            // flip the multiplication on the right hand side if a
            // zero_extend or a sign_extend applied to plus. Flip the left
            // hand side if the lhs of the left hand side matches the rhs of
            // the right hand side.
            let swap = if i == 0 {
                ch[1].getKind() == Kind::BITVECTOR_ZERO_EXTEND
                    || (ch[1].getKind() == Kind::BITVECTOR_SIGN_EXTEND
                        && ch[1][0].getKind() == Kind::BITVECTOR_ADD)
            } else {
                ch[0] == rhs1
            };
            if swap {
                Assert!(ch[0].getKind() != Kind::BITVECTOR_ZERO_EXTEND);
                // swap to match rule
                let mul = nm.mkNode(eq[0][i].getKind(), (&ch[0], &ch[1]));
                let muls = nm.mkNode(eq[0][i].getKind(), (&ch[1], &ch[0]));
                tcpg.addRewriteStep(
                    &mul,
                    &muls,
                    None,
                    Some(false),
                    Some(TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE),
                    None,
                    None,
                );
            }
            if i == 0 {
                rhs1 = ch[if swap { 0 } else { 1 }].clone();
            }
        }

        let pfn = tcpg.getProofForRewriting(&Node::from(&eq[0]));
        cdp.addProof(&pfn, CDPOverwrite::ASSUME_ONLY, false);
        let equiv1 = pfn.getResult();
        let equiv2 = equiv1[1].eqNode(&eq[1]);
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
    /// MACRO_BV_AND_OR_XOR_CONCAT_PULLUP.
    ///
    /// @param cdp The proof to add to.
    /// @param eq The rewrite proven.
    /// @return true if added a closed proof of eq to cdp.
    fn ensureProofForAndOrXorConcatPullup(&self, cdp: &CDProof, eq: &Node) -> bool {
        // The elaboration below handles the case where a constant appears in
        // the middle of a concatenation term that is being pulled up.
        // (bvor xs (concat t1 ... tn c s1 ... sm) ws) ---> (concat ...)
        // This method groups the concatenation term so that it matches the
        // expected form of RARE rewrites bv-*-concat-pullup3. In particular
        // we rewrite:
        // (bvor xs (concat t1 ... tn c s1 ... sm) ws) --->
        // (bvor xs (concat (concat t1 ... tn) c (concat s1 ... sm)) ws).
        let nm = self.base.nodeManager();
        let tcpg = self.mkTConvProofGenerator();
        let mut addedRewrite = false;
        for c in eq[0].begin() {
            if c.getKind() == Kind::BITVECTOR_CONCAT {
                let nchild = c.getNumChildren();
                for i in 0..nchild {
                    if c[i].isConst() && i > 0 && i + 1 < nchild {
                        let cpre: Vec<Node> = c.begin().take(i).map(Node::from).collect();
                        let npre = if cpre.len() == 1 {
                            cpre[0].clone()
                        } else {
                            nm.mkNode(Kind::BITVECTOR_CONCAT, &cpre)
                        };
                        let cpost: Vec<Node> = c.begin().skip(i + 1).map(Node::from).collect();
                        let npost = if cpost.len() == 1 {
                            cpost[0].clone()
                        } else {
                            nm.mkNode(Kind::BITVECTOR_CONCAT, &cpost)
                        };
                        let cg =
                            nm.mkNode(Kind::BITVECTOR_CONCAT, &[npre, Node::from(&c[i]), npost]);
                        AssertEqual!(cg.getType(None), c.getType(None));
                        // should be shown by ACI_NORM
                        tcpg.addRewriteStep(
                            &Node::from(c),
                            &cg,
                            None,
                            Some(false),
                            Some(TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE),
                            None,
                            None,
                        );
                        addedRewrite = true;
                        break;
                    }
                }
            }
        }
        if !addedRewrite {
            DebugUnhandled!("Failed to elaborate and-or-xor-concat-pullup");
            return false;
        }
        let pfn = tcpg.getProofForRewriting(&Node::from(&eq[0]));
        cdp.addProof(&pfn, CDPOverwrite::ASSUME_ONLY, false);
        let equiv1 = pfn.getResult();
        let equiv2 = equiv1[1].eqNode(&eq[1]);
        // should be shown by bv-*-concat-pullup3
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
        let mut cargs: Vec<Node> = Vec::new();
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
        let pc = self
            .base
            .env()
            .getProofNodeManager()
            .expect("a proof node manager")
            .getChecker();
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
}
