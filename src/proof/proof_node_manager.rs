//! Port of src/proof/proof_node_manager.{h,cpp}.
//!
//! Proof creation, fixed-conclusion updates, checking and scope repair.
//! Debug proof serialization waits for
//! ProofNodeToSExpr; failure messages use rule/conclusion summaries. No tracing.
//! Hash-set iteration can reorder deduplicated/minimized scope assumptions,
//! which changes proofs but not their meaning (docs/porting.md).

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::options::options::Options;
use crate::options::proof_options::ProofCheckMode;
use crate::proof::proof::CDProof;
use crate::proof::proof_checker::ProofChecker;
use crate::proof::proof_node::{Pf, ProofNode};
use crate::proof::proof_node_algorithm as expr;
use crate::proof::trust_id::{TrustId, mkTrustId};
use crate::theory::rewriter::Rewriter;
use crate::util::hash::{HashMap, HashSet};
use crate::{Assert, Kind, ProofRule, Unreachable};

pub struct ProofNodeManager {
    d_opts: Rc<RefCell<Options>>,
    d_rewriter: Weak<Rewriter>,
    d_checker: Rc<ProofChecker>,
    d_true: Node,
}
impl ProofNodeManager {
    // EnvObj::options access for generators until Env supplies their manager.
    pub(super) fn options(&self) -> Rc<RefCell<Options>> {
        self.d_opts.clone()
    }
    pub fn new(
        nm: &NodeManager,
        opts: &Rc<RefCell<Options>>,
        rr: &Rewriter,
        pc: &Rc<ProofChecker>,
    ) -> Self {
        Self {
            d_opts: opts.clone(),
            d_rewriter: rr.this(),
            d_checker: pc.clone(),
            d_true: nm.mkConst(&true),
        }
    }
    pub fn mkNode(
        &self,
        id: ProofRule,
        children: &[Pf],
        args: &[Node],
        expected: &Node,
    ) -> Option<Pf> {
        let mut didCheck = false;
        let res = self.checkInternal(id, children, args, expected, &mut didCheck);
        if res.isNull() {
            return None;
        }
        let mut pn = ProofNode::new(id, children, args);
        pn.d_proven = res;
        pn.d_provenChecked.set(didCheck);
        Some(Rc::new(pn))
    }
    pub fn mkTrustedNode(
        &self,
        id: TrustId,
        children: &[Pf],
        args: &[Node],
        conc: &Node,
    ) -> Option<Pf> {
        let mut sargs = vec![mkTrustId(&conc.getNodeManager(), id), conc.clone()];
        sargs.extend_from_slice(args);
        self.mkNode(ProofRule::TRUST, children, &sargs, &Node::null())
    }
    pub fn mkAssume(&self, fact: &Node) -> Pf {
        Assert!(!fact.isNull());
        Assert!(fact.getType(None).isBoolean());
        self.mkNode(ProofRule::ASSUME, &[], std::slice::from_ref(fact), fact)
            .expect("assumption proof")
    }
    pub fn mkSymm(&self, child: &Pf, expected: &Node) -> Option<Pf> {
        if child.getRule() == ProofRule::SYMM {
            let ret = child.getChildren()[0].clone();
            Assert!(expected.isNull() || ret.getResult() == *expected);
            return Some(ret);
        }
        self.mkNode(ProofRule::SYMM, std::slice::from_ref(child), &[], expected)
    }
    pub fn mkTrans(&self, children: &[Pf], expected: &Node) -> Option<Pf> {
        Assert!(!children.is_empty());
        if children.len() == 1 {
            Assert!(expected.isNull() || children[0].getResult() == *expected);
            return Some(children[0].clone());
        }
        self.mkNode(ProofRule::TRANS, children, &[], expected)
    }
    pub fn mkScope(
        &self,
        pf: &Pf,
        assumps: &mut Vec<Node>,
        ensureClosed: bool,
        doMinimize: bool,
        expected: &Node,
    ) -> Option<Pf> {
        if !ensureClosed && !doMinimize {
            return self.mkNode(
                ProofRule::SCOPE,
                std::slice::from_ref(pf),
                assumps,
                expected,
            );
        }
        let ac: HashSet<Node> = assumps.iter().cloned().collect();
        let mut acr = HashMap::default();
        let mut computedAcr = false;
        let mut famap = BTreeMap::new();
        expr::getFreeAssumptionsMap(pf, &mut famap);
        let mut acu = HashSet::default();
        for (a, pfs) in famap {
            if ac.contains(&a) {
                acu.insert(a);
                continue;
            }
            let sym = CDProof::getSymmFact(&a);
            let mut aMatch = Node::null();
            if !sym.isNull() && ac.contains(&sym) {
                aMatch = sym.clone();
            } else {
                let rr = self
                    .d_rewriter
                    .upgrade()
                    .expect("proof manager's rewriter is gone");
                let ar = rr.rewrite(&a);
                if ar == self.d_true {
                    for pfs in &pfs {
                        Assert!(pfs.getResult() == a);
                        self.updateNode(
                            pfs,
                            ProofRule::MACRO_SR_PRED_INTRO,
                            &[],
                            std::slice::from_ref(&a),
                        );
                    }
                    acu.insert(a);
                    continue;
                }
                if !computedAcr {
                    computedAcr = true;
                    for acc in &ac {
                        acr.insert(rr.rewrite(acc), acc.clone());
                    }
                }
                if let Some(m) = acr.get(&ar) {
                    aMatch = m.clone();
                }
            }
            if !aMatch.isNull() {
                let pfaa = self.mkAssume(&aMatch);
                for pfs in &pfs {
                    Assert!(pfs.getResult() == a);
                    if aMatch == sym {
                        if pfaa.getRule() == ProofRule::SYMM {
                            self.updateNode_proof(pfs, &pfaa.getChildren()[0]);
                        } else {
                            self.updateNode(pfs, ProofRule::SYMM, std::slice::from_ref(&pfaa), &[]);
                        }
                    } else {
                        self.updateNode(
                            pfs,
                            ProofRule::MACRO_SR_PRED_TRANSFORM,
                            std::slice::from_ref(&pfaa),
                            std::slice::from_ref(&a),
                        );
                    }
                }
                acu.insert(aMatch);
                continue;
            }
            if ensureClosed {
                Unreachable!(
                    "Generated a proof not closed by the scope: {}",
                    a.toString()
                );
            }
        }
        if doMinimize && acu.len() < ac.len() {
            *assumps = acu.into_iter().collect();
        } else if ac.len() < assumps.len() {
            *assumps = ac.into_iter().collect();
        }
        if assumps.is_empty() {
            return Some(pf.clone());
        }
        let conc = pf.getResult();
        let nm = conc.getNodeManager();
        let exp = if assumps.len() == 1 {
            assumps[0].clone()
        } else {
            nm.mkNode(Kind::AND, &*assumps)
        };
        let minExpected = if conc.isConst() && !*conc.getConst::<bool>() {
            exp.notNode()
        } else {
            nm.mkNode(Kind::IMPLIES, (&exp, &conc))
        };
        self.mkNode(
            ProofRule::SCOPE,
            std::slice::from_ref(pf),
            assumps,
            &minExpected,
        )
    }
    pub fn updateNode(&self, pn: &Pf, id: ProofRule, children: &[Pf], args: &[Node]) -> bool {
        self.updateNodeInternal(pn, id, children, args, true)
    }
    pub fn updateNode_proof(&self, pn: &Pf, pnr: &Pf) -> bool {
        if Rc::ptr_eq(pn, pnr) {
            return true;
        }
        if pn.getResult() != pnr.getResult() {
            return false;
        }
        pn.d_provenChecked.set(pnr.d_provenChecked.get());
        self.updateNodeInternal(
            pn,
            pnr.getRule(),
            &pnr.getChildren(),
            &pnr.getArguments(),
            false,
        )
    }
    pub fn ensureChecked(&self, pn: &Pf) {
        if pn.d_provenChecked.get() {
            return;
        }
        let res = self.d_checker.check(pn, &pn.getResult());
        pn.d_provenChecked.set(true);
        Assert!(res == pn.d_proven);
    }
    fn checkInternal(
        &self,
        id: ProofRule,
        children: &[Pf],
        args: &[Node],
        expected: &Node,
        didCheck: &mut bool,
    ) -> Node {
        if !expected.isNull()
            && matches!(
                self.d_opts.borrow().proof().proofCheck,
                ProofCheckMode::LAZY | ProofCheckMode::NONE
            )
        {
            return expected.clone();
        }
        let res = self.d_checker.check_rule(id, children, args, expected);
        *didCheck = true;
        Assert!(!res.isNull(), "failed to check proof");
        res
    }
    pub fn getChecker(&self) -> Rc<ProofChecker> {
        self.d_checker.clone()
    }
    pub fn cancelDoubleSymm(pn: &Pf) -> Pf {
        let mut pn = pn.clone();
        let mut processed = Vec::new();
        while pn.getRule() == ProofRule::SYMM {
            let pnc = pn.getChildren()[0].clone();
            if pnc.getRule() != ProofRule::SYMM {
                break;
            }
            pn = pnc.getChildren()[0].clone();
            if processed.iter().any(|p| Rc::ptr_eq(p, &pn)) {
                Unreachable!("Cyclic proof when cancelling double symmetry");
            }
            processed.push(pn.clone());
        }
        pn
    }
    fn updateNodeInternal(
        &self,
        pn: &Pf,
        id: ProofRule,
        children: &[Pf],
        args: &[Node],
        needsCheck: bool,
    ) -> bool {
        if self.d_opts.borrow().proof().proofCheck == ProofCheckMode::EAGER {
            let mut visited = HashSet::default();
            for child in children {
                if expr::containsSubproof_visited(child, pn, &mut visited) {
                    Unreachable!("attempting to make cyclic proof");
                }
            }
        }
        Assert!(!pn.d_proven.isNull());
        if needsCheck {
            let mut didCheck = false;
            let res = self.checkInternal(id, children, args, &pn.d_proven, &mut didCheck);
            if res.isNull() {
                return false;
            }
            Assert!(res == pn.d_proven);
            pn.d_provenChecked.set(didCheck);
        }
        pn.setValue(id, children, args);
        true
    }
}
