//! Port of src/proof/eager_proof_generator.{h,cpp}.
//!
//! Context-dependent proof caching and trust-node construction. The shared
//! manager replaces Env. Methods returning a node with this generator use an
//! Rc receiver, so that TrustNode can keep a nonowning weak link.

use crate::context::cdhashmap::CDHashMap;
use crate::context::context::Context;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::Pf;
use crate::proof::proof_node_manager::ProofNodeManager;
use crate::proof::trust_id::{TrustId, mkTrustId};
use crate::proof::trust_node::TrustNode;
use crate::rewriter::rewrites::mkRewriteRuleNode;
use crate::{Assert, Kind, Node, ProofRewriteRule, ProofRule};
use std::rc::Rc;

pub struct EagerProofGenerator {
    d_name: String,
    #[allow(dead_code)]
    d_context: Rc<Context>,
    d_proofs: CDHashMap<Node, Option<Pf>>,
    d_pnm: Rc<ProofNodeManager>,
}
impl EagerProofGenerator {
    pub fn new(pnm: &Rc<ProofNodeManager>, c: Option<&Context>, name: &str) -> Self {
        let context = Context::new();
        let proofs = CDHashMap::new(c.unwrap_or(&context));
        Self {
            d_name: name.to_string(),
            d_context: context,
            d_proofs: proofs,
            d_pnm: pnm.clone(),
        }
    }
    pub fn setProofFor(&self, f: &Node, pf: &Pf) {
        Assert!(
            pf.getResult() == *f,
            "EagerProofGenerator: unexpected proof result"
        );
        self.d_proofs.insert(f, &Some(pf.clone()));
    }
    pub fn setProofForConflict(&self, conf: &Node, pf: &Pf) {
        self.setProofFor(&TrustNode::getConflictProven(conf), pf);
    }
    pub fn setProofForLemma(&self, lem: &Node, pf: &Pf) {
        self.setProofFor(&TrustNode::getLemmaProven(lem), pf);
    }
    pub fn setProofForPropExp(&self, lit: &Node, exp: &Node, pf: &Pf) {
        self.setProofFor(&TrustNode::getPropExpProven(lit, exp), pf);
    }

    pub fn mkTrustNode(self: &Rc<Self>, n: &Node, pf: Option<&Pf>, isConflict: bool) -> TrustNode {
        let Some(pf) = pf else {
            return TrustNode::null();
        };
        let pg: Rc<dyn ProofGenerator> = self.clone();
        if isConflict {
            self.setProofForConflict(n, pf);
            TrustNode::mkTrustConflict(n, Some(&pg))
        } else {
            self.setProofForLemma(n, pf);
            TrustNode::mkTrustLemma(n, Some(&pg))
        }
    }
    pub fn mkTrustNode_step(
        self: &Rc<Self>,
        conc: &Node,
        id: ProofRule,
        exp: &[Node],
        args: &[Node],
        isConflict: bool,
    ) -> TrustNode {
        let pnm = &self.d_pnm;
        if exp.is_empty() {
            let pf = pnm.mkNode(id, &[], args, &Node::null());
            return self.mkTrustNode(conc, pf.as_ref(), isConflict);
        }
        let cdp = CDProof::new(pnm, None, "CDProof", true);
        if isConflict {
            // cvc5 caches this case under the negation of a different scoped
            // conclusion. See "An eager conflict with premises is cached under
            // a different conclusion" in docs/cvc5-changes.md.
            // Close a proof of not(conc) under exp together with conc itself.
            // This produces not(and exp conc), the conflict's required key.
            let neg = conc.notNode();
            cdp.addStep(&neg, id, exp, args, false, CDPOverwrite::ASSUME_ONLY);
            let proof = cdp.getProofFor(&neg);
            let contradiction = pnm
                .mkNode(
                    ProofRule::CONTRA,
                    &[pnm.mkAssume(conc), proof],
                    &[],
                    &Node::null(),
                )
                .expect("contradiction proof");
            let mut assumptions = exp.to_vec();
            assumptions.push(conc.clone());
            let scoped = pnm
                .mkNode(
                    ProofRule::SCOPE,
                    &[contradiction],
                    &assumptions,
                    &Node::null(),
                )
                .expect("scoped conflict proof");
            let conflict = conc.getNodeManager().mkNode(Kind::AND, &assumptions);
            return self.mkTrustNode(&conflict, Some(&scoped), true);
        }
        cdp.addStep(conc, id, exp, args, false, CDPOverwrite::ASSUME_ONLY);
        let pf = cdp.getProofFor(conc);
        let scoped = pnm
            .mkNode(ProofRule::SCOPE, &[pf], exp, &Node::null())
            .expect("scope proof");
        self.mkTrustNode(&scoped.getResult(), Some(&scoped), false)
    }
    pub fn mkTrustNodeTrusted(
        self: &Rc<Self>,
        conc: &Node,
        id: TrustId,
        exp: &[Node],
        args: &[Node],
        isConflict: bool,
    ) -> TrustNode {
        let mut targs = vec![
            mkTrustId(&conc.getNodeManager(), id),
            if isConflict {
                conc.notNode()
            } else {
                conc.clone()
            },
        ];
        targs.extend_from_slice(args);
        self.mkTrustNode_step(conc, ProofRule::TRUST, exp, &targs, isConflict)
    }
    pub fn mkTrustNodeRewrite(
        self: &Rc<Self>,
        a: &Node,
        b: &Node,
        id: ProofRewriteRule,
    ) -> TrustNode {
        let args = [mkRewriteRuleNode(&a.getNodeManager(), id), a.eqNode(b)];
        self.mkTrustedRewrite_step(a, b, ProofRule::THEORY_REWRITE, &args)
    }
    pub fn mkTrustedRewrite(self: &Rc<Self>, a: &Node, b: &Node, pf: Option<&Pf>) -> TrustNode {
        let Some(pf) = pf else {
            return TrustNode::null();
        };
        self.setProofFor(&a.eqNode(b), pf);
        let pg: Rc<dyn ProofGenerator> = self.clone();
        TrustNode::mkTrustRewrite(a, b, Some(&pg))
    }
    pub fn mkTrustedRewrite_step(
        self: &Rc<Self>,
        a: &Node,
        b: &Node,
        id: ProofRule,
        args: &[Node],
    ) -> TrustNode {
        let eq = a.eqNode(b);
        let cdp = CDProof::new(&self.d_pnm, None, "CDProof", true);
        cdp.addStep(&eq, id, &[], args, false, CDPOverwrite::ASSUME_ONLY);
        self.mkTrustedRewrite(a, b, Some(&cdp.getProofFor(&eq)))
    }
    pub fn mkTrustedPropagation(
        self: &Rc<Self>,
        n: &Node,
        exp: &Node,
        pf: Option<&Pf>,
    ) -> TrustNode {
        let Some(pf) = pf else {
            return TrustNode::null();
        };
        self.setProofForPropExp(n, exp, pf);
        let pg: Rc<dyn ProofGenerator> = self.clone();
        TrustNode::mkTrustPropExp(n, exp, Some(&pg))
    }
    pub fn mkTrustNodeSplit(self: &Rc<Self>, f: &Node) -> TrustNode {
        let lem = f.orNode(&f.notNode());
        self.mkTrustNode_step(&lem, ProofRule::SPLIT, &[], std::slice::from_ref(f), false)
    }
}
impl ProofGenerator for EagerProofGenerator {
    fn getProofFor(&self, f: &Node) -> Option<Pf> {
        self.d_proofs.find(f).and_then(|e| e.get().clone())
    }
    fn hasProofFor(&self, f: &Node) -> bool {
        self.d_proofs.find(f).is_some()
    }
    fn identify(&self) -> String {
        self.d_name.clone()
    }
}
