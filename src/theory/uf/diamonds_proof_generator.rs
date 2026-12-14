//! Port of src/theory/uf/diamonds_proof_generator.{h,cpp}. No tracing.

use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::Pf;
use crate::proof::trust_id::TrustId;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::util::hash::HashSet;
use crate::{Assert, ProofRule};

pub struct DiamondsProofGenerator {
    base: EnvObj,
    /// eikon: this generator, which `ppStaticLearn` gives as the generator of
    /// the lemmas it learns.
    d_this: Weak<DiamondsProofGenerator>,
}

impl DiamondsProofGenerator {
    /// @param env Reference to the environment
    pub fn new(env: &Rc<Env>) -> Rc<Self> {
        Rc::new_cyclic(|this| Self {
            base: EnvObj::new(env),
            d_this: this.clone(),
        })
    }

    /// Performs ppStaticLearn for theory UF.
    /// @param n The asserted formula.
    /// @param learned A list of lemmas to add to, if applicable.
    pub fn ppStaticLearn(&self, n: &TNode, learned: &mut Vec<TrustNode>) {
        let mut n: TNode = n.clone();
        let mut workList: Vec<TNode> = vec![n.clone()];
        let mut processed: HashSet<TNode> = HashSet::default();

        while let Some(back) = workList.last() {
            n = back.clone();

            if n.isClosure() {
                // unsafe to go under quantifiers; we might pull bound vars out of scope!
                processed.insert(n.clone());
                workList.pop();
                continue;
            }

            let mut unprocessedChildren = false;
            for i in n.begin() {
                if !processed.contains(i) {
                    // unprocessed child
                    workList.push(i.clone());
                    unprocessedChildren = true;
                }
            }

            if unprocessedChildren {
                continue;
            }

            workList.pop();
            // has node n been processed in the meantime ?
            if processed.contains(&n) {
                continue;
            }
            processed.insert(n.clone());

            // == DIAMONDS ==

            // binary OR of binary ANDs of EQUALities
            if n.getKind() == Kind::OR
                && n.getNumChildren() == 2
                && n[0].getKind() == Kind::AND
                && n[0].getNumChildren() == 2
                && n[1].getKind() == Kind::AND
                && n[1].getNumChildren() == 2
                && (n[0][0].getKind() == Kind::EQUAL)
                && (n[0][1].getKind() == Kind::EQUAL)
                && (n[1][0].getKind() == Kind::EQUAL)
                && (n[1][1].getKind() == Kind::EQUAL)
            {
                // now we have (a = b && c = d) || (e = f && g = h)

                let mut a = n[0][0][0].clone();
                let b = n[0][0][1].clone();
                let c = n[0][1][0].clone();
                let mut d = n[0][1][1].clone();
                let mut e = n[1][0][0].clone();
                let f = n[1][0][1].clone();
                let g = n[1][1][0].clone();
                let mut h = n[1][1][1].clone();

                // test that one of {a, b} = one of {c, d}, and make "b" the
                // shared node (i.e. put in the form (a = b && b = d))
                // note we don't actually care about the shared ones, so the
                // "swaps" below are one-sided, ignoring b and c
                if a == c {
                    a = b.clone();
                } else if a == d {
                    a = b.clone();
                    d = c.clone();
                } else if b == c {
                    // nothing to do
                } else if b == d {
                    d = c.clone();
                } else {
                    // condition not satisfied
                    continue;
                }

                // same: one of {e, f} = one of {g, h}, and make "f" the
                // shared node (i.e. put in the form (e = f && f = h))
                if e == g {
                    e = f.clone();
                } else if e == h {
                    e = f.clone();
                    h = g.clone();
                } else if f == g {
                    // nothing to do
                } else if f == h {
                    h = g.clone();
                } else {
                    // condition not satisfied
                    continue;
                }

                // now we have (a = b && b = d) || (e = f && f = h)
                // test that {a, d} == {e, h}
                if (a == e && d == h) || (a == h && d == e) {
                    // learn: n implies a == d
                    let newEquality = a.eqNode(&d);
                    let lem = n.impNode(&newEquality);
                    let pg: Rc<dyn ProofGenerator> = self.d_this.get();
                    let trn = TrustNode::mkTrustLemma(&lem, Some(&pg));
                    learned.push(trn);
                }
            }
        }
    }
}

impl ProofGenerator for DiamondsProofGenerator {
    /// Get proof for fact. Called on fact that were added to learned by
    /// the above method.
    fn getProofFor(&self, fact: &Node) -> Option<Pf> {
        let nm = self.base.nodeManager();
        let pnm = self
            .base
            .env()
            .getProofNodeManager()
            .expect("a proof without a proof node manager");
        let cdp = CDProof::new(&pnm, None, "CDProof", true);
        Assert!(fact.getKind() == Kind::IMPLIES);
        // fact is of the form
        //   (=> (or (and (= a1 b1) (= c1 d1)) (and (= a2 b2) (= c2 d2))) (= e f))
        // where
        //   (=> (and (= a1 b1) (= c1 d1)) (= e f)) by transitivity and
        //   (=> (and (= a2 b2) (= c2 d2)) (= e f)) by transitivity.
        let antec = Node::from(&fact[0]);
        Assert!(antec.getKind() == Kind::OR);
        let conc = Node::from(&fact[1]);
        Assert!(conc.getKind() == Kind::EQUAL);
        let mut children: Vec<Node> = fact.begin().map(Node::from).collect();
        let mut conj: Vec<Node> = Vec::new();
        for i in 0..antec.getNumChildren() {
            children[0] = Node::from(&antec[i]);
            conj.push(nm.mkNode(Kind::IMPLIES, &children));
        }
        for c in &conj {
            Assert!(c.getKind() == Kind::IMPLIES);
            Assert!(c[0].getKind() == Kind::AND);
            Assert!(c[1] == conc);
            // must use another CDProof since we will prove conc multiple times
            let cdpi = CDProof::new(&pnm, None, "CDProof", true);
            // give a proof in terms of scope and trans
            let mut acc: Vec<Node> = c[0].begin().map(Node::from).collect();
            let mut success = false;
            'outer: for i in 0..2 {
                Assert!(acc[i].getKind() == Kind::EQUAL);
                for j in 0..2 {
                    if acc[i][j] == conc[0] {
                        let aco = Node::from(&acc[i][1 - j]);
                        let mut transEq: Vec<Node> = Vec::new();
                        transEq.push(acc[i][j].eqNode(&aco));
                        let jo = if aco == acc[1 - i][0] { 0 } else { 1 };
                        Assert!(acc[1 - i][jo] == aco);
                        transEq.push(acc[1 - i][jo].eqNode(&acc[1 - i][1 - jo]));
                        Assert!(acc[1 - i][1 - jo] == conc[1]);
                        // e = h    h = f
                        // ---------------- TRANS
                        // e = f
                        // where (= e h) and (= h f) are equivalent to
                        // to e.g. (and (= a1 b1) (= c1 d1)) when i=0.
                        cdpi.addStep(
                            &conc,
                            ProofRule::TRANS,
                            &transEq,
                            &[],
                            false,
                            CDPOverwrite::ASSUME_ONLY,
                        );
                        success = true;
                        break 'outer;
                    }
                }
            }
            if success {
                // close with scope
                // proves (=> (and (= a1 b1) (= c1 d1)) (= e f)) when i=0
                let pfn = cdpi.getProofFor(&conc);
                let pfn = pnm
                    .mkScope(&pfn, &mut acc, true, false, &Node::null())
                    .expect("a scope that does not close");
                // add to main proof
                cdp.addProof(&pfn, CDPOverwrite::ASSUME_ONLY, false);
            } else {
                // if failed we add a trust step
                cdp.addTrustedStep(
                    c,
                    TrustId::DIAMONDS,
                    &[],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            }
        }
        // proves (and
        //          (=> (and (= a1 b1) (= c1 d1)) (= e f))
        //          (=> (and (= a2 b2) (= c2 d2)) (= e f)))
        let cc = nm.mkAnd(&conj);
        cdp.addStep(
            &cc,
            ProofRule::AND_INTRO,
            &conj,
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        // proves
        // (= cc
        //    (=> (or (and (= a1 b1) (= c1 d1)) (and (= a2 b2) (= c2 d2))) (= e f)))
        // where cc is defined above.
        let eqc = cc.eqNode(fact);
        // this rewrite should be reconstructable via RARE rule
        // bool-implies-or-distrib
        cdp.addTrustedStep(
            &eqc,
            TrustId::DIAMONDS,
            &[],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdp.addStep(
            fact,
            ProofRule::EQ_RESOLVE,
            &[cc, eqc],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        Some(cdp.getProofFor(fact))
    }

    /// identify
    fn identify(&self) -> String {
        String::from("DiamondsProofGenerator")
    }
}
