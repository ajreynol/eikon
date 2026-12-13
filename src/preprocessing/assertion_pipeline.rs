//! Port of src/preprocessing/assertion_pipeline.{h,cpp}.
//! Global negation is excluded in safe mode. The unused `d_true` and
//! model-unsound bookkeeping are omitted along with tracing.

use std::ops::Index;
use std::rc::{Rc, Weak};

use crate::proof::lazy_proof::LazyCDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::rewrite_proof_generator::RewriteProofGenerator;
use crate::proof::trust_id::TrustId;
use crate::proof::trust_node::{TrustNode, TrustNodeKind};
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::preprocess_proof_generator::PreprocessProofGenerator;
use crate::util::hash::{HashMap, HashSet};
use crate::{Assert, Kind, Node, ProofRule, Rational, TNode};

pub type IteSkolemMap = HashMap<usize, Node>;

/// Assertions under preprocessing, with skolem and substitution positions.
pub struct AssertionPipeline {
    base: EnvObj,
    d_false: Node,
    d_nodes: Vec<Node>,
    /// Maps a defining assertion's position to the introduced skolem.
    d_iteSkolemMap: IteSkolemMap,
    d_storeSubstsInAsserts: bool,
    d_substsIndices: HashSet<usize>,
    d_pppg: Option<Weak<PreprocessProofGenerator>>,
    d_conflict: bool,
    d_isRefutationUnsound: bool,
    d_andElimEpg: Option<Rc<LazyCDProof>>,
    d_rewpg: Option<Rc<RewriteProofGenerator>>,
}

impl AssertionPipeline {
    pub fn new(env: &Rc<Env>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_false: env.getNodeManager().mkConst(&false),
            d_nodes: Vec::new(),
            d_iteSkolemMap: IteSkolemMap::default(),
            d_storeSubstsInAsserts: false,
            d_substsIndices: HashSet::default(),
            d_pppg: None,
            d_conflict: false,
            d_isRefutationUnsound: false,
            d_andElimEpg: None,
            d_rewpg: None,
        }
    }

    pub fn size(&self) -> usize {
        self.d_nodes.len()
    }

    pub fn resize(&mut self, n: usize) {
        while self.d_nodes.len() > n {
            self.d_nodes.pop();
        }
        self.d_nodes.resize_with(n, Node::null);
    }

    pub fn clear(&mut self) {
        self.d_conflict = false;
        self.d_isRefutationUnsound = false;
        self.resize(0);
        self.d_iteSkolemMap.clear();
        self.d_substsIndices.clear();
    }

    /// Add an input or a preprocessing lemma, splitting top-level conjunctions.
    pub fn push_back(
        &mut self,
        n: &Node,
        isInput: bool,
        pgen: Option<&Rc<dyn ProofGenerator>>,
        trustId: Option<TrustId>,
        ensureRew: bool,
    ) {
        if self.d_conflict {
            return;
        }
        let trustId = trustId.unwrap_or(TrustId::UNKNOWN_PREPROCESS_LEMMA);
        if let Some(pppg) = self.proofGenerator() {
            // Remember the first proof of a conjunction even when only its
            // conjuncts enter the pipeline. If this assertion is relearned
            // from a conjunct later, the original proof avoids a cycle.
            if isInput {
                Assert!(pgen.is_none());
                pppg.notifyInput(n);
            } else {
                pppg.notifyNewAssert(n, pgen, Some(trustId));
            }
        }

        if *n == self.d_false {
            self.markConflict();
        } else if n.getKind() == Kind::AND {
            let mut conjs = Vec::new();
            if let Some(andElim) = &self.d_andElimEpg
                && !isInput
            {
                Assert!(pgen.is_some() || trustId != TrustId::UNKNOWN_PREPROCESS_LEMMA);
                andElim.addLazyStep_trusted(
                    n,
                    pgen,
                    trustId,
                    false,
                    "LazyCDProof::addLazyStep",
                    false,
                );
            }
            let mut toProcess = vec![n.clone()];
            while let Some(nc) = toProcess.pop() {
                if nc.getKind() != Kind::AND {
                    conjs.push(nc);
                    continue;
                }
                if let Some(andElim) = &self.d_andElimEpg {
                    let nm = self.base.nodeManager();
                    for j in (0..nc.getNumChildren()).rev() {
                        let index = nm.mkConstInt(&Rational::from(j as u64));
                        let child = Node::from(&nc[j]);
                        // A proof at a lower user level may rely on the
                        // existing assumption. Keep that proof intact.
                        andElim.addStep(
                            &child,
                            ProofRule::AND_ELIM,
                            std::slice::from_ref(&nc),
                            &[index],
                            false,
                            CDPOverwrite::NEVER,
                        );
                        toProcess.push(child);
                    }
                } else {
                    toProcess.extend(nc.rbegin().map(Node::from));
                }
            }
            let pg = self
                .d_andElimEpg
                .clone()
                .map(|g| g as Rc<dyn ProofGenerator>);
            for nc in &conjs {
                self.push_back(nc, false, pg.as_ref(), None, ensureRew);
            }
            while conjs.pop().is_some() {}
        } else {
            self.d_nodes.push(n.clone());
            if ensureRew {
                self.ensureRewritten(self.size() - 1);
            }
        }
    }

    pub fn pushBackTrusted(&mut self, trn: &TrustNode, trustId: Option<TrustId>, ensureRew: bool) {
        Assert!(trn.getKind() == TrustNodeKind::LEMMA);
        self.push_back(
            &trn.getProven(),
            false,
            trn.getGenerator().as_ref(),
            trustId,
            ensureRew,
        );
    }

    pub fn r#ref(&self) -> &[Node] {
        &self.d_nodes
    }

    pub fn begin(&self) -> std::slice::Iter<'_, Node> {
        self.d_nodes.iter()
    }

    pub fn replace(
        &mut self,
        i: usize,
        n: &Node,
        pgen: Option<&Rc<dyn ProofGenerator>>,
        trustId: Option<TrustId>,
    ) {
        if *n == self.d_nodes[i] {
            return;
        }
        if let Some(pppg) = self.proofGenerator() {
            let trustId = trustId.unwrap_or(TrustId::UNKNOWN_PREPROCESS);
            Assert!(pgen.is_some() || trustId != TrustId::UNKNOWN_PREPROCESS);
            pppg.notifyPreprocessed(&self.d_nodes[i], n, pgen, Some(trustId));
        }
        if *n == self.d_false {
            self.markConflict();
        } else {
            self.d_nodes[i] = n.clone();
        }
    }

    pub fn replaceTrusted(&mut self, i: usize, trn: &TrustNode, trustId: Option<TrustId>) {
        Assert!(i < self.size());
        if trn.isNull() {
            return;
        }
        Assert!(trn.getKind() == TrustNodeKind::REWRITE);
        Assert!(trn.getProven()[0] == self.d_nodes[i]);
        self.replace(i, &trn.getNode(), trn.getGenerator().as_ref(), trustId);
    }

    pub fn ensureRewritten(&mut self, i: usize) {
        let n = self.base.rewrite(&self.d_nodes[i]);
        let pg = self.d_rewpg.clone().map(|g| g as Rc<dyn ProofGenerator>);
        self.replace(i, &n, pg.as_ref(), None);
    }

    pub fn getIteSkolemMap(&self) -> &IteSkolemMap {
        &self.d_iteSkolemMap
    }

    pub fn getIteSkolemMap_mut(&mut self) -> &mut IteSkolemMap {
        &mut self.d_iteSkolemMap
    }

    pub fn removeIteSkolem(&mut self, skolem: &TNode) {
        self.d_iteSkolemMap.retain(|_, s| s != skolem);
    }

    pub fn storeSubstsInAsserts(&self) -> bool {
        self.d_storeSubstsInAsserts
    }

    pub fn enableStoreSubstsInAsserts(&mut self) {
        self.d_storeSubstsInAsserts = true;
        self.d_nodes.push(self.base.nodeManager().mkConst(&true));
    }

    pub fn disableStoreSubstsInAsserts(&mut self) {
        self.d_storeSubstsInAsserts = false;
    }

    pub fn addSubstitutionNode(
        &mut self,
        n: &Node,
        pg: Option<&Rc<dyn ProofGenerator>>,
        trustId: Option<TrustId>,
    ) {
        Assert!(self.d_storeSubstsInAsserts);
        Assert!(n.getKind() == Kind::EQUAL);
        let prevNodeSize = self.size();
        self.push_back(n, false, pg, trustId, true);
        self.d_substsIndices
            .extend(prevNodeSize..self.d_nodes.len());
    }

    pub fn isSubstsIndex(&self, i: usize) -> bool {
        self.d_storeSubstsInAsserts && self.d_substsIndices.contains(&i)
    }

    pub fn isInConflict(&self) -> bool {
        self.d_conflict
    }

    pub fn isRefutationUnsound(&self) -> bool {
        self.d_isRefutationUnsound
    }

    pub fn markRefutationUnsound(&mut self) {
        self.d_isRefutationUnsound = true;
    }

    pub fn enableProofs(&mut self, pppg: &Rc<PreprocessProofGenerator>) {
        if self.d_andElimEpg.is_none() {
            let env = self.base.env();
            let pnm = env.getProofNodeManager().expect("proofs are enabled");
            self.d_andElimEpg = Some(Rc::new(LazyCDProof::new(
                &pnm,
                None,
                Some(&env.getUserContext()),
                "AssertionsAndElim",
                true,
                true,
            )));
            self.d_rewpg = Some(Rc::new(RewriteProofGenerator::new(&env, None)));
        }
        self.d_pppg = Some(Rc::downgrade(pppg));
    }

    pub fn isProofEnabled(&self) -> bool {
        self.d_pppg.is_some()
    }

    fn proofGenerator(&self) -> Option<Rc<PreprocessProofGenerator>> {
        self.d_pppg
            .as_ref()
            .map(|g| g.upgrade().expect("proof generator outlived its owner"))
    }

    fn markConflict(&mut self) {
        self.d_conflict = true;
        self.resize(0);
        self.d_iteSkolemMap.clear();
        self.d_nodes.push(self.d_false.clone());
    }
}

impl Index<usize> for AssertionPipeline {
    type Output = Node;

    fn index(&self, i: usize) -> &Node {
        &self.d_nodes[i]
    }
}

impl Drop for AssertionPipeline {
    fn drop(&mut self) {
        drop(self.d_rewpg.take());
        drop(self.d_andElimEpg.take());
        self.d_iteSkolemMap.clear();
        self.resize(0);
    }
}
