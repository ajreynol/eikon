//! Port of src/smt/preprocess_proof_generator.{h,cpp}. The unused
//! `checkEagerPedantic` helper and tracing are omitted.

use std::rc::Rc;

use crate::context::cdhashmap::CDHashMap;
use crate::context::context::Context;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::Pf;
use crate::proof::proof_node_manager::ProofNodeManager;
use crate::proof::trust_id::TrustId;
use crate::proof::trust_node::{TrustNode, TrustNodeKind};
use crate::util::hash::HashSet;
use crate::{Assert, Kind, Node, ProofRule, Unhandled};

/// A proof generator for assertions that preprocessing adds or replaces.
/// Rewrites are chained back to their source, which may be an input assertion.
pub struct PreprocessProofGenerator {
    d_name: String,
    d_trustPf: Rc<CDProof>,
    d_inputPf: Rc<CDProof>,
    /// The lemma or rewrite that first justified each assertion.
    d_src: CDHashMap<Node, TrustNode>,
    // The source map must drop before its backing context.
    _context: Rc<Context>,
}

impl PreprocessProofGenerator {
    pub fn new(pnm: &Rc<ProofNodeManager>, c: Option<&Context>, name: Option<&str>) -> Self {
        let context = Context::new();
        Self {
            d_src: CDHashMap::new(c.unwrap_or(&context)),
            d_inputPf: Rc::new(CDProof::new(pnm, c, "InputProof", true)),
            d_trustPf: Rc::new(CDProof::new(pnm, c, "PreprocessTrustProof", true)),
            d_name: name.unwrap_or("PreprocessProofGenerator").to_owned(),
            _context: context,
        }
    }

    pub fn notifyInput(&self, n: &Node) {
        let pg: Rc<dyn ProofGenerator> = self.d_inputPf.clone();
        self.notifyNewAssert(n, Some(&pg), None);
    }

    /// Record the first proof of a new preprocessing assertion.
    pub fn notifyNewAssert(
        &self,
        n: &Node,
        pg: Option<&Rc<dyn ProofGenerator>>,
        id: Option<TrustId>,
    ) {
        if n.getKind() == Kind::CONST_BOOLEAN && *n.getConst::<bool>() {
            return;
        }
        if self.d_src.find(n).is_some() {
            return;
        }
        let pg = pg.cloned().unwrap_or_else(|| {
            let id = id.unwrap_or(TrustId::UNKNOWN_PREPROCESS_LEMMA);
            Assert!(id != TrustId::UNKNOWN_PREPROCESS_LEMMA);
            self.d_trustPf
                .addTrustedStep(n, id, &[], &[], false, CDPOverwrite::ASSUME_ONLY);
            self.d_trustPf.clone()
        });
        self.d_src.insert(n, &TrustNode::mkTrustLemma(n, Some(&pg)));
    }

    pub fn notifyNewTrustedAssert(&self, tn: &TrustNode, id: Option<TrustId>) {
        self.notifyNewAssert(&tn.getProven(), tn.getGenerator().as_ref(), id);
    }

    pub fn notifyPreprocessed(
        &self,
        n: &Node,
        np: &Node,
        pg: Option<&Rc<dyn ProofGenerator>>,
        id: Option<TrustId>,
    ) {
        if n != np {
            self.notifyTrustedPreprocessed(TrustNode::mkTrustRewrite(n, np, pg), id);
        }
    }

    pub fn notifyTrustedPreprocessed(&self, mut tnp: TrustNode, id: Option<TrustId>) {
        if tnp.isNull() {
            return;
        }
        Assert!(tnp.getKind() == TrustNodeKind::REWRITE);
        let np = tnp.getNode();
        if self.d_src.find(&np).is_some() {
            return;
        }
        if tnp.getGenerator().is_none() {
            self.d_trustPf.addTrustedStep(
                &tnp.getProven(),
                id.unwrap_or(TrustId::UNKNOWN_PREPROCESS),
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let pg: Rc<dyn ProofGenerator> = self.d_trustPf.clone();
            tnp = TrustNode::mkReplaceGenTrustNode(&tnp, Some(&pg));
        }
        self.d_src.insert(&np, &tnp);
    }
}

impl ProofGenerator for PreprocessProofGenerator {
    fn getProofFor(&self, f: &Node) -> Option<Pf> {
        let mut source = self.d_src.find(f)?.get().clone();
        let cdp = CDProof::new(&self.d_trustPf.getManager(), None, "CDProof", true);
        let mut curr = f.clone();
        let mut transChildren = Vec::new();
        let mut processed = HashSet::default();
        loop {
            Assert!(source.getNode() == curr);
            let proven = source.getProven();
            Assert!(!proven.isNull());
            if !processed.insert(proven.clone()) {
                Unhandled!("Cyclic steps in preprocess proof generator");
            }
            let tnk = source.getKind();
            let proof = source.toProofNode();
            Assert!(proof.is_some(), "Failed to get proof for preprocess step");
            if let Some(proof) = proof {
                Assert!(proof.getResult() == proven);
                cdp.addProof(&proof, CDPOverwrite::ASSUME_ONLY, false);
            } else {
                let id = if tnk == TrustNodeKind::LEMMA {
                    TrustId::UNKNOWN_PREPROCESS_LEMMA
                } else {
                    TrustId::UNKNOWN_PREPROCESS
                };
                cdp.addTrustedStep(&proven, id, &[], &[], false, CDPOverwrite::ASSUME_ONLY);
            }
            if tnk != TrustNodeKind::REWRITE {
                Assert!(tnk == TrustNodeKind::LEMMA);
                break;
            }
            Assert!(proven.getKind() == Kind::EQUAL);
            curr = Node::from(&proven[0]);
            transChildren.push(proven);
            let Some(next) = self.d_src.find(&curr) else {
                break;
            };
            source = next.get().clone();
        }

        // Compose the rewrites and resolve their equality with the source.
        if !CDProof::isSame(f, &curr) {
            let fullRewrite = curr.eqNode(f);
            if transChildren.len() >= 2 {
                transChildren.reverse();
                cdp.addStep(
                    &fullRewrite,
                    ProofRule::TRANS,
                    &transChildren,
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            }
            cdp.addStep(
                f,
                ProofRule::EQ_RESOLVE,
                &[curr, fullRewrite],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        let proof = cdp.getProofFor(f);
        drop(processed);
        while transChildren.pop().is_some() {}
        Some(proof)
    }

    fn identify(&self) -> String {
        self.d_name.clone()
    }
}
