//! Port of src/theory/sets/infer_proof_cons.{h,cpp}.
//!
//! Its sets rewriter, which the theory owns, is a `Weak`. The step buffer is
//! made with the checker of the proof node manager, as in cvc5.
//!
//! Left out, as safe mode never reaches them (docs/porting.md, "Safe mode
//! decides the scope"): the cases of `convert` for SETS_FILTER_UP and
//! SETS_FILTER_DOWN (`set.filter`, which safe mode excludes), and for
//! SETS_SKOLEM, the inference of the `rel.group` rules only. Trace output is
//! omitted, as in the safe build.

use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::context::cdhashmap::CDHashMap;
use crate::expr::node::{Node, TNode};
use crate::expr::skolem_manager::SkolemManager;
use crate::proof::method_id::MethodId;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::Pf;
use crate::proof::proof_node_algorithm::getCongRule;
use crate::proof::theory_proof_step_buffer::TheoryProofStepBuffer;
use crate::proof::trust_id::TrustId;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::inference_id::InferenceId;
use crate::theory::sets::theory_sets_rewriter::TheorySetsRewriter;
use crate::{Assert, DebugUnhandled, Kind, ProofRule};

type NodeInferenceMap = CDHashMap<Node, InferenceId>;
type NodeExpMap = CDHashMap<Node, Node>;

/// A class that is responsible for proofs for sets theory lemmas. Proofs are
/// constructed lazily when asked for via getProofFor. This class maintains
/// a (user-context-dependent) mapping from formulas that we are responsible
/// for proving and the inference identifier that they correspond to.
///
/// The main (private) method of this class is convert below, which is
/// called when we need to construct a proof node from an InferInfo.
pub struct InferProofCons {
    base: EnvObj,
    /// The sets rewriter
    d_tsr: Weak<TheorySetsRewriter>,
    /// Common constants
    d_false: Node,
    /// Maps lemma formulas to the inference id they were notified with. This
    /// is user-context dependent.
    d_uimap: NodeInferenceMap,
    /// Maps fact formulas to the inference id they were notified with. This
    /// is SAT-context dependent.
    d_fmap: NodeInferenceMap,
    /// Maps conclusions to their explanations
    d_expMap: NodeExpMap,
}

impl InferProofCons {
    pub fn new(env: &Rc<Env>, tsr: &Weak<TheorySetsRewriter>) -> Self {
        let base = EnvObj::new(env);
        let d_uimap = CDHashMap::new(&base.userContext());
        let d_fmap = CDHashMap::new(&base.context());
        let d_expMap = CDHashMap::new(&base.context());
        let d_false = base.nodeManager().mkConst(&false);
        Self {
            base,
            d_tsr: tsr.clone(),
            d_false,
            d_uimap,
            d_fmap,
            d_expMap,
        }
    }

    /// This is called to notify that fact was inferred from exp as a fact
    /// with inference identifier id.
    pub fn notifyFact(&self, conc: &Node, exp: &Node, id: InferenceId) {
        Assert!(conc.getKind() != Kind::AND && conc.getKind() != Kind::IMPLIES);
        if self.d_fmap.find(conc).is_some() {
            // already exists, redundant
            return;
        }
        self.d_fmap.insert(conc, &id);
        self.d_expMap.insert(conc, exp);
    }

    /// This is called to notify that conf was called as a conflict with
    /// inference identifier id.
    pub fn notifyConflict(&self, conf: &Node, id: InferenceId) {
        self.d_uimap.insert(&conf.notNode(), &id);
    }

    /// This is called to notify that conf was called as a lemma with
    /// inference identifier id.
    pub fn notifyLemma(&self, lem: &Node, id: InferenceId) {
        self.d_uimap.insert(lem, &id);
    }

    /// Main conversion routine. Ensures there is a proof of conc with free
    /// assumptions assumps stored in cdp.
    ///
    /// @param cdp The proof to add to.
    /// @param id The inference id of the original lemma or conflict.
    /// @param assumps The free assumptions (antecendant) of the inference.
    /// @param conc The conclusion of the inference
    /// @return true if we successfully added a proof to cdp.
    fn convert(&self, cdp: &CDProof, id: InferenceId, assumps: &[Node], conc: &Node) -> bool {
        // these are handled manually
        Assert!(id != InferenceId::SETS_PROXY && id != InferenceId::SETS_PROXY_SINGLETON);
        let mut success = false;
        let psb =
            TheoryProofStepBuffer::new(Some(&cdp.getManager().getChecker()), Some(true), None);
        let null = Node::null();
        match id {
            InferenceId::SETS_DOWN_CLOSURE
            | InferenceId::SETS_MEM_EQ
            | InferenceId::SETS_MEM_EQ_CONFLICT => {
                Assert!(!assumps.is_empty());
                Assert!(assumps[0].getKind() == Kind::SET_MEMBER);
                Assert!(assumps.len() == 1 || assumps[1].getKind() == Kind::EQUAL);
                // (and (set.member x S) (= S (op T1 T2))) =>
                // rewrite((set.member x (op T1 T2)))
                // this holds by applying the equality to the first assumption
                // and rewriting.
                let s = &assumps[0][1];
                let aelim = if assumps.len() == 2 && assumps[1][0] == *s {
                    // We use congruence to rewrite only the set argument of
                    // the membership. Applying (= S (op T1 T2)) as a
                    // substitution would also replace S in x, which may
                    // contain S if x is e.g. (set.choose S).
                    let x = Node::from(&assumps[0][0]);
                    let xeq = psb.tryStep(ProofRule::REFL, &[], &[x], &null);
                    let mut cargs: Vec<Node> = Vec::new();
                    let cr = getCongRule(&assumps[0], &mut cargs);
                    let ceq = psb.tryStep(cr, &[xeq, assumps[1].clone()], &cargs, &null);
                    psb.tryStep(
                        ProofRule::EQ_RESOLVE,
                        &[assumps[0].clone(), ceq],
                        &[],
                        &null,
                    )
                } else {
                    // apply the equalities as a substitution to the first
                    // assumption
                    let exp: Vec<Node> = assumps[1..].to_vec();
                    psb.applyPredElim(&assumps[0], &exp, None, None, None)
                };
                success = true;
                if !CDProof::isSame(&TNode::from(&aelim), &TNode::from(conc)) {
                    success = psb.applyPredTransform(&aelim, conc, &[], None, None, None, None);
                }
                // should never fail
                Assert!(success);
            }
            InferenceId::SETS_UP_CLOSURE | InferenceId::SETS_UP_CLOSURE_2 => {
                let nm = self.base.nodeManager();
                // An example inference is:
                // (set.member x A) ^ (set.member y B) ^ (= x y) =>
                //   (set.member x k)
                // where k is the purification skolem for (set.inter A B).
                Assert!(conc.getKind() == Kind::SET_MEMBER);
                let so = SkolemManager::getUnpurifiedForm(&Node::from(&conc[1]));
                // We first compute the single step rewriting of the
                // conclusion. For the above example, memor would be:
                // (and (set.member x A) (set.member x B)).
                let memo = nm.mkNode(Kind::SET_MEMBER, (&conc[0], &so));
                let memor = self.d_tsr.get().rewriteMembershipBinaryOp(&memo);
                Assert!(memo != memor);
                // collect the memberships in the premise
                let mut assumpMem: Vec<Node> = Vec::new();
                let mut assumpOther: Vec<Node> = Vec::new();
                // We now partition the antecedant to the membership
                // part (assumpMem) and the substitution part (assumpOther).
                // The membership part will be equivalent via rewriting to the
                // conclusion.
                for a in assumps {
                    let aa = if a.getKind() == Kind::NOT {
                        Node::from(&a[0])
                    } else {
                        a.clone()
                    };
                    if aa.getKind() == Kind::SET_MEMBER {
                        assumpMem.push(a.clone());
                    } else {
                        assumpOther.push(a.clone());
                    }
                }
                Assert!(assumpMem.len() == 1 || assumpMem.len() == 2);
                // Use AND_INTRO to put the memberships together if necessary.
                let msrc = if assumpMem.len() == 2 {
                    let msrc = nm.mkAnd(&assumpMem);
                    psb.addStep(ProofRule::AND_INTRO, &assumpMem, &[], &msrc);
                    msrc
                } else {
                    assumpMem[0].clone()
                };
                // Now, prove the equivalence between the memberships and the
                // conclusion, possibly using the substituion in assumpOther.
                let isOr = memor.getKind() == Kind::OR;
                let ntgts = if isOr { 2 } else { 1 };
                for i in 0..ntgts {
                    let mtgt = if isOr {
                        Node::from(&memor[i])
                    } else {
                        memor.clone()
                    };
                    if psb.applyPredTransform(&msrc, &mtgt, &assumpOther, None, None, None, None) {
                        success = true;
                        if isOr {
                            // if union, we get the desired (left or right)
                            // conclusion
                            success = psb.applyPredIntro(
                                &memor,
                                &[mtgt],
                                Some(MethodId::SB_FORMULA),
                                None,
                                None,
                                None,
                            );
                            // should never fail
                            Assert!(success);
                        }
                        break;
                    }
                }
                // If successful, we have proven:
                //
                // (set.member x A)   (set.member y B)
                // --------------------------------------- AND_INTRO
                // (and (set.member x A) (set.member y B))    (= x y)
                // ------------------------------------------------- MACRO_SR_PRED_TRANS
                // (set.member x (set.inter A B))
                if !success {
                    Assert!(success);
                } else if !self.proveUpClosure(&psb, conc, &so, &memo, &memor) {
                    // should never fail
                    success = false;
                    Assert!(success);
                }
            }
            InferenceId::SETS_CHOOSE_MEMBER => {
                Assert!(assumps.is_empty());
                // the conclusion is
                //   (or (= A (as set.empty (Set E))) (set.member (set.choose A) A))
                Assert!(conc.getKind() == Kind::OR && conc.getNumChildren() == 2);
                let t = Node::from(&conc[1][0]);
                let res = psb.tryStep(ProofRule::SETS_CHOOSE_MEMBER, &[], &[t], conc);
                success = CDProof::isSame(&TNode::from(&res), &TNode::from(conc));
                Assert!(success);
            }
            InferenceId::SETS_DEQ => {
                Assert!(assumps.len() == 1);
                let exp = &assumps[0];
                // ensure we are properly ordered
                Assert!(
                    exp.getKind() == Kind::NOT
                        && exp[0].getKind() == Kind::EQUAL
                        && exp[0][0] < exp[0][1]
                );
                let res = psb.tryStep(ProofRule::SETS_EXT, std::slice::from_ref(exp), &[], conc);
                success = CDProof::isSame(&TNode::from(&res), &TNode::from(conc));
                Assert!(success);
            }
            InferenceId::SETS_SINGLETON_EQ => {
                // SINGLETON_INJ
                Assert!(assumps.len() == 1);
                let res = psb.tryStep(
                    ProofRule::SETS_SINGLETON_INJ,
                    &[assumps[0].clone()],
                    &[],
                    conc,
                );
                success = CDProof::isSame(&TNode::from(&res), &TNode::from(conc));
                Assert!(success);
            }
            InferenceId::SETS_EQ_MEM_CONFLICT | InferenceId::SETS_EQ_MEM => {
                // Handles cases:
                // (and (= S set.empty) (set.member x S)) => false
                // (and (= S (set.singleton y)) (set.member x S)) => (= x y)
                Assert!(assumps.len() == 2);
                Assert!(assumps[0].getKind() == Kind::EQUAL);
                Assert!(assumps[1].getKind() == Kind::SET_MEMBER);
                success = psb.applyPredTransform(
                    &assumps[1],
                    conc,
                    &[assumps[0].clone()],
                    None,
                    None,
                    None,
                    None,
                );
            }
            InferenceId::SETS_EQ_CONFLICT => 'conflict: {
                // Handles the case:
                // (= (as set.empty (Set T)) (set.singleton x)) => false
                // where the equality may be given in either order.
                Assert!(assumps.len() == 1);
                let mut eq = assumps[0].clone();
                if eq.getKind() != Kind::EQUAL {
                    break 'conflict;
                }
                // orient so that the empty set is on the left
                if eq[1].getKind() == Kind::SET_EMPTY {
                    let eqs = eq[1].eqNode(&eq[0]);
                    psb.addStep(ProofRule::SYMM, &[eq.clone()], &[], &eqs);
                    eq = eqs;
                }
                if eq[0].getKind() != Kind::SET_EMPTY || eq[1].getKind() != Kind::SET_SINGLETON {
                    break 'conflict;
                }
                // (= (= (as set.empty (Set T)) (set.singleton x)) false) is
                // proven by a theory rewrite step, which is justified by the
                // RARE rule sets-eq-singleton-emp during proof
                // post-processing.
                let eqf = eq.eqNode(&self.base.nodeManager().mkConst(&false));
                psb.addTrustedStep(TrustId::THEORY_INFERENCE_SETS, &[], &[], &eqf);
                let res = psb.tryStep(ProofRule::EQ_RESOLVE, &[eq, eqf], &[], &null);
                success = CDProof::isSame(&TNode::from(&res), &TNode::from(conc));
            }
            _ => {}
        }
        if success && !cdp.addSteps(&psb, false, CDPOverwrite::ASSUME_ONLY) {
            // should not fail if success was computed correctly above
            DebugUnhandled!();
            success = false;
        }
        success
    }

    /// eikon: the part of the case SETS_UP_CLOSURE of `convert` after the
    /// memberships are shown to imply memor, whose early exits are returns
    /// here, where cvc5 breaks out of its switch.
    fn proveUpClosure(
        &self,
        psb: &TheoryProofStepBuffer,
        conc: &Node,
        so: &Node,
        memo: &Node,
        memor: &Node,
    ) -> bool {
        // If successful, go back and show memor holds.
        if !psb.applyPredTransform(memor, memo, &[], None, None, None, None) {
            // should never fail
            return false;
        }
        if *so != conc[1] {
            let mut ceqs: Vec<Node> = Vec::new();
            let ceq = conc[0].eqNode(&conc[0]);
            psb.addStep(ProofRule::REFL, &[], &[Node::from(&conc[0])], &ceq);
            ceqs.push(ceq);
            let ceq = so.eqNode(&conc[1]);
            if !psb.addStep(
                ProofRule::MACRO_SR_PRED_INTRO,
                &[],
                std::slice::from_ref(&ceq),
                &ceq,
            ) {
                // should never fail
                return false;
            }
            ceqs.push(ceq);
            let mut cargs: Vec<Node> = Vec::new();
            let cequiv = memo.eqNode(conc);
            let cr = getCongRule(memo, &mut cargs);
            if !psb.addStep(cr, &ceqs, &cargs, &cequiv) {
                // should never fail
                return false;
            }
            if !psb.addStep(ProofRule::EQ_RESOLVE, &[memo.clone(), cequiv], &[], conc) {
                // should never fail
                return false;
            }
        }
        // Final proof now is,using A^B as shorthand for (set.inter A B):
        //
        //                    ----- REFL  ---------- MACRO_SR_PRED_INTRO
        // ...                x = x       A^B = k
        // ------------------ -------------------------------------- CONG
        // (set.member x A^B) (set.member x A^B) = (set.member x k)
        // --------------------------------------------------------- EQ_RESOLVE
        // (set.member x k)
        //
        // where ... is the proof from above.
        true
    }
}

impl ProofGenerator for InferProofCons {
    /// This returns the proof for fact. This is required for using this class
    /// as a lazy proof generator.
    ///
    /// It should be the case that a call was made to notifyConflict or
    /// notifyLemma was called on fact.
    fn getProofFor(&self, fact: &Node) -> Option<Pf> {
        let it = self.d_uimap.find(fact).or_else(|| {
            // should be a fact
            let it = self.d_fmap.find(fact);
            Assert!(it.is_some());
            it
        });
        let id = *it.expect("an inference for the fact").get();

        // temporary proof
        let pnm = self
            .base
            .env()
            .getProofNodeManager()
            .expect("a proof node manager");
        let cdp = CDProof::new(&pnm, None, "CDProof", true);
        let mut assumps: Vec<Node> = Vec::new();
        let mut conc = fact.clone();
        // First split into conclusion and assumptions.
        if fact.getKind() == Kind::IMPLIES || fact.getKind() == Kind::NOT {
            if fact[0].getKind() == Kind::AND {
                assumps.extend(fact[0].begin().map(Node::from));
            } else {
                assumps.push(Node::from(&fact[0]));
            }
            if fact.getKind() == Kind::IMPLIES {
                conc = Node::from(&fact[1]);
            } else {
                conc = self.d_false.clone();
            }
            cdp.addStep(
                fact,
                ProofRule::SCOPE,
                &[conc.clone()],
                &assumps,
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        } else {
            // should be a fact
            if let Some(itex) = self.d_expMap.find(fact) {
                let exp = itex.get().clone();
                if exp.getKind() == Kind::AND {
                    assumps.extend(exp.begin().map(Node::from));
                } else {
                    assumps.push(exp);
                }
            }
        }
        // Try to convert.
        if !self.convert(&cdp, id, &assumps, &conc) {
            cdp.addTrustedStep(
                &conc,
                TrustId::THEORY_INFERENCE_SETS,
                &assumps,
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        Some(cdp.getProofFor(fact))
    }

    /// Identify this generator (for debugging, etc..)
    fn identify(&self) -> String {
        "sets::InferProofCons".to_owned()
    }
}
