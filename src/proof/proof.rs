//! Port of src/proof/proof.{h,cpp}.
//!
//! Context-dependent proof assembly, overwrite policies, import and symmetry.
//! The manager link is nonowning, like cvc5's Env link. Tracing is
//! omitted. Context pop restores map entries, not mutations of shared DAG nodes.

use crate::base::pointer::Pointer;
use crate::context::cdhashmap::CDHashMap;
use crate::context::context::Context;
use crate::expr::node::{Node, TNode};
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::{Pf, ProofNodeKey};
use crate::proof::proof_node_manager::ProofNodeManager;
use crate::proof::proof_step_buffer::{ProofStep, ProofStepBuffer};
use crate::proof::trust_id::{TrustId, mkTrustId};
use crate::rewriter::rewrites::mkRewriteRuleNode;
use crate::util::hash::HashMap;
use crate::{AlwaysAssert, Assert, Kind, ProofRewriteRule, ProofRule, Unreachable};
use std::rc::{Rc, Weak};

pub struct CDProof {
    // Retained as the source's backing context; derived lazy proofs use it.
    pub(super) d_context: Rc<Context>,
    pub(super) d_nodes: CDHashMap<Node, Option<Pf>>,
    pub(super) d_name: String,
    pub(super) d_autoSymm: bool,
    d_pnm: Weak<ProofNodeManager>,
}
impl CDProof {
    pub fn new(
        pnm: &Rc<ProofNodeManager>,
        c: Option<&Context>,
        name: &str,
        autoSymm: bool,
    ) -> Self {
        let context = Context::new();
        let nodes = CDHashMap::new(c.unwrap_or(&context));
        Self {
            d_context: context,
            d_nodes: nodes,
            d_name: name.to_string(),
            d_autoSymm: autoSymm,
            d_pnm: Rc::downgrade(pnm),
        }
    }
    pub fn getProofFor(&self, fact: &Node) -> Pf {
        if let Some(pf) = self.getProofSymm(fact) {
            return pf;
        }
        let pfa = self
            .getManager()
            .mkNode(ProofRule::ASSUME, &[], std::slice::from_ref(fact), fact)
            .expect("assumption proof");
        self.d_nodes.insert(fact, &Some(pfa.clone()));
        pfa
    }
    pub fn getProof(&self, fact: &Node) -> Option<Pf> {
        self.d_nodes.find(fact).and_then(|e| e.get().clone())
    }
    pub(super) fn getProofSymm(&self, fact: &Node) -> Option<Pf> {
        let pf = self.getProof(fact);
        if pf.as_ref().is_some_and(|p| !Self::isAssumption(p)) || !self.d_autoSymm {
            return pf;
        }
        let symFact = Self::getSymmFact(fact);
        if symFact.isNull() {
            return pf;
        }
        if let Some(pfs) = self.getProof(&symFact) {
            let pnm = self.getManager();
            if let Some(pf) = &pf {
                if !Self::isAssumption(&pfs) {
                    let sret = pnm.updateNode(pf, ProofRule::SYMM, std::slice::from_ref(&pfs), &[]);
                    AlwaysAssert!(sret);
                }
            } else {
                let psym = pnm.mkSymm(&pfs, fact).expect("symmetry proof");
                self.d_nodes.insert(fact, &Some(psym.clone()));
                return Some(psym);
            }
        }
        pf
    }
    pub fn addStep(
        &self,
        expected: &Node,
        id: ProofRule,
        children: &[Node],
        args: &[Node],
        ensureChildren: bool,
        opolicy: CDPOverwrite,
    ) -> bool {
        Assert!(!expected.isNull());
        let pprev = self.getProofSymm(expected);
        if pprev
            .as_ref()
            .is_some_and(|p| !Self::shouldOverwrite(p, id, opolicy))
        {
            return true;
        }
        let pnm = self.getManager();
        let mut pchildren = Vec::new();
        for c in children {
            let pc = if let Some(pc) = self.getProofSymm(c) {
                pc
            } else {
                if ensureChildren {
                    return false;
                }
                let pc = pnm
                    .mkNode(ProofRule::ASSUME, &[], std::slice::from_ref(c), c)
                    .expect("assumption proof");
                self.d_nodes.insert(c, &Some(pc.clone()));
                pc
            };
            pchildren.push(pc);
        }
        if self.d_autoSymm && id == ProofRule::SYMM {
            Assert!(pchildren.len() == 1);
            if Self::isAssumption(&pchildren[0]) {
                return true;
            }
        }
        let (pthis, ret) = if let Some(pprev) = pprev {
            let ret = pnm.updateNode(&pprev, id, &pchildren, args);
            (pprev, ret)
        } else {
            let Some(pthis) = pnm.mkNode(id, &pchildren, args, expected) else {
                return false;
            };
            self.d_nodes.insert(expected, &Some(pthis.clone()));
            (pthis, true)
        };
        if ret {
            Assert!(pthis.getResult() == *expected);
            self.notifyNewProof(expected);
        }
        ret
    }
    fn notifyNewProof(&self, expected: &Node) {
        if !self.d_autoSymm {
            return;
        }
        let sym = Self::getSymmFact(expected);
        if !sym.isNull() && self.getProof(&sym).is_some() {
            self.getProofSymm(&sym);
        }
    }
    pub fn addTrustedStep(
        &self,
        expected: &Node,
        id: TrustId,
        children: &[Node],
        args: &[Node],
        ensureChildren: bool,
        opolicy: CDPOverwrite,
    ) -> bool {
        let mut sargs = vec![mkTrustId(&expected.getNodeManager(), id), expected.clone()];
        sargs.extend_from_slice(args);
        self.addStep(
            expected,
            ProofRule::TRUST,
            children,
            &sargs,
            ensureChildren,
            opolicy,
        )
    }
    pub fn addTheoryRewriteStep(
        &self,
        expected: &Node,
        id: ProofRewriteRule,
        ensureChildren: bool,
        opolicy: CDPOverwrite,
    ) -> bool {
        if expected.getKind() != Kind::EQUAL {
            return false;
        }
        let args = [
            mkRewriteRuleNode(&expected.getNodeManager(), id),
            expected.clone(),
        ];
        self.addStep(
            expected,
            ProofRule::THEORY_REWRITE,
            &[],
            &args,
            ensureChildren,
            opolicy,
        )
    }
    pub fn addStep_step(
        &self,
        expected: &Node,
        step: &ProofStep,
        ensureChildren: bool,
        opolicy: CDPOverwrite,
    ) -> bool {
        self.addStep(
            expected,
            step.d_rule,
            &step.d_children,
            &step.d_args,
            ensureChildren,
            opolicy,
        )
    }
    pub fn addSteps(
        &self,
        psb: &ProofStepBuffer,
        ensureChildren: bool,
        opolicy: CDPOverwrite,
    ) -> bool {
        for (fact, step) in psb.getSteps() {
            if !self.addStep_step(&fact, &step, ensureChildren, opolicy) {
                return false;
            }
        }
        true
    }
    pub fn addProof(&self, pn: &Pf, opolicy: CDPOverwrite, doCopy: bool) -> bool {
        if !doCopy {
            let mut pn = pn.clone();
            if self.d_autoSymm {
                let mut processed = Vec::new();
                while pn.getRule() == ProofRule::SYMM {
                    pn = pn.getChildren()[0].clone();
                    if processed.iter().any(|p| Rc::ptr_eq(p, &pn)) {
                        Unreachable!("Cyclic proof when cancelling symmetry during addProof");
                    }
                    processed.push(pn.clone());
                }
            }
            let fact = pn.getResult();
            if let Some(cur) = self.getProofSymm(&fact) {
                if Self::shouldOverwrite(&cur, pn.getRule(), opolicy)
                    && !self.getManager().updateNode(
                        &cur,
                        pn.getRule(),
                        &pn.getChildren(),
                        &pn.getArguments(),
                    )
                {
                    return false;
                }
            } else {
                Assert!(self.getManager().getChecker().check(&pn, &fact) == fact);
                self.d_nodes.insert(&fact, &Some(pn));
            }
            self.notifyNewProof(&fact);
            return true;
        }
        let mut visited: HashMap<ProofNodeKey, bool> = HashMap::default();
        let mut visit = vec![pn.clone()];
        let mut retValue = true;
        while let Some(cur) = visit.pop() {
            let fact = cur.getResult();
            let key = Rc::as_ptr(&cur);
            match visited.get(&key).copied() {
                None => {
                    visited.insert(key, false);
                    visit.push(cur.clone());
                    visit.extend(cur.getChildren());
                }
                Some(false) => {
                    let premises: Vec<Node> = cur
                        .getChildren()
                        .iter()
                        .map(|c| {
                            Assert!(!c.getResult().isNull());
                            c.getResult()
                        })
                        .collect();
                    let res = self.addStep(
                        &fact,
                        cur.getRule(),
                        &premises,
                        &cur.getArguments(),
                        true,
                        opolicy,
                    );
                    Assert!(res);
                    retValue = retValue && res;
                    visited.insert(key, true);
                }
                Some(true) => {}
            }
        }
        retValue
    }
    pub fn hasStep(&self, fact: &Node) -> bool {
        if self.getProof(fact).is_some_and(|p| !Self::isAssumption(&p)) {
            return true;
        }
        if !self.d_autoSymm {
            return false;
        }
        let sym = Self::getSymmFact(fact);
        !sym.isNull() && self.getProof(&sym).is_some_and(|p| !Self::isAssumption(&p))
    }
    pub fn hasFact(&self, fact: &Node) -> bool {
        if self.getProof(fact).is_some() {
            return true;
        }
        if !self.d_autoSymm {
            return false;
        }
        let sym = Self::getSymmFact(fact);
        !sym.isNull() && self.getProof(&sym).is_some()
    }
    pub fn getNumProofNodes(&self) -> usize {
        self.d_nodes.size()
    }
    pub fn getManager(&self) -> Rc<ProofNodeManager> {
        self.d_pnm.get()
    }
    pub(super) fn shouldOverwrite(pn: &Pf, newId: ProofRule, opol: CDPOverwrite) -> bool {
        opol == CDPOverwrite::ALWAYS
            || (opol == CDPOverwrite::ASSUME_ONLY
                && Self::isAssumption(pn)
                && newId != ProofRule::ASSUME)
    }
    pub(super) fn isAssumption(pn: &Pf) -> bool {
        if pn.getRule() == ProofRule::ASSUME {
            return true;
        }
        if pn.getRule() != ProofRule::SYMM {
            return false;
        }
        let pn = ProofNodeManager::cancelDoubleSymm(pn);
        if pn.getRule() == ProofRule::ASSUME {
            return true;
        }
        if pn.getRule() != ProofRule::SYMM {
            return false;
        }
        let children = pn.getChildren();
        Assert!(children.len() == 1);
        children[0].getRule() == ProofRule::ASSUME
    }
    pub fn isSame(f: &TNode, g: &TNode) -> bool {
        if f == g {
            return true;
        }
        if f.getKind() == Kind::EQUAL && g.getKind() == Kind::EQUAL && f[0] == g[1] && f[1] == g[0]
        {
            return true;
        }
        f.getKind() == Kind::NOT
            && g.getKind() == Kind::NOT
            && f[0].getKind() == Kind::EQUAL
            && g[0].getKind() == Kind::EQUAL
            && f[0][0] == g[0][1]
            && f[0][1] == g[0][0]
    }
    pub fn getSymmFact(f: &TNode) -> Node {
        let polarity = f.getKind() != Kind::NOT;
        let atom = if polarity { f } else { &f[0] };
        if atom.getKind() != Kind::EQUAL || atom[0] == atom[1] {
            return Node::null();
        }
        let sym = atom[1].eqNode(&atom[0]);
        if polarity { sym } else { sym.notNode() }
    }
}
impl ProofGenerator for CDProof {
    fn getProofFor(&self, fact: &Node) -> Option<Pf> {
        Some(CDProof::getProofFor(self, fact))
    }
    fn identify(&self) -> String {
        self.d_name.clone()
    }
}
