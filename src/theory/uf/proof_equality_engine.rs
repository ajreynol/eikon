//! Port of src/theory/uf/proof_equality_engine.{h,cpp}.
//!
//! Fact proofs follow the SAT context. Scoped propagations, lemmas, and
//! conflicts are retained in the user context.

use std::rc::{Rc, Weak};

use super::equality_engine::EqualityEngine;
use crate::context::cdhashmap::CDHashMap;
use crate::context::cdhashset::CDHashSet;
use crate::proof::assumption_proof_generator::AssumptionProofGenerator;
use crate::proof::buffered_proof_generator::BufferedProofGenerator;
use crate::proof::eager_proof_generator::EagerProofGenerator;
use crate::proof::lazy_proof::LazyCDProof;
use crate::proof::lazy_proof_chain::LazyCDProofChain;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::{Pf, ProofNode};
use crate::proof::proof_step_buffer::{ProofStep, ProofStepBuffer};
use crate::proof::trust_node::{TrustNode, TrustNodeKind};
use crate::smt::env::Env;
use crate::{Assert, Kind, Node, ProofRule, TNode};

pub struct ProofEqEngine {
    d_eager: Rc<EagerProofGenerator>,
    d_ee: Weak<EqualityEngine>,
    d_factPg: Rc<BufferedProofGenerator>,
    d_assumpPg: Rc<dyn ProofGenerator>,
    d_true: Node,
    d_false: Node,
    d_proof: Rc<LazyCDProof>,
    d_factProofs: CDHashMap<Node, Option<Rc<CDProof>>>,
    d_keep: CDHashSet<Node>,
}

impl ProofEqEngine {
    pub fn new(env: &Rc<Env>, ee: &Rc<EqualityEngine>) -> Self {
        let nm = env.getNodeManager();
        let ctx = env.getContext();
        let pnm = env
            .getProofNodeManager()
            .expect("ProofEqEngine needs a proof node manager");
        let name = ee.identify();
        Self {
            d_eager: Rc::new(EagerProofGenerator::new(
                &pnm,
                Some(&env.getUserContext()),
                &format!("pfee::{name}"),
            )),
            d_ee: Rc::downgrade(ee),
            d_factPg: Rc::new(BufferedProofGenerator::new(&pnm, &ctx, false, true)),
            d_assumpPg: Rc::new(AssumptionProofGenerator::new(&pnm)),
            d_true: nm.mkConst(&true),
            d_false: nm.mkConst(&false),
            d_proof: Rc::new(LazyCDProof::new(
                &pnm,
                None,
                Some(&ctx),
                &format!("pfee::LazyCDProof::{name}"),
                true,
                true,
            )),
            d_factProofs: CDHashMap::new(&ctx),
            d_keep: CDHashSet::new(&ctx),
        }
    }

    pub fn assertFact(&self, lit: &Node, id: ProofRule, exp: &[Node], args: &[Node]) -> bool {
        let reason = lit.getNodeManager().mkAnd(exp);
        self.assertFact_step(lit, ProofStep::new_rule(id, exp, args), &reason)
    }

    pub fn assertFact_exp(&self, lit: &Node, id: ProofRule, exp: &Node, args: &[Node]) -> bool {
        let premises = if *exp == self.d_true {
            Vec::new()
        } else if exp.getKind() == Kind::AND {
            Assert!(exp.begin().all(|child| child.getKind() != Kind::AND));
            exp.begin().map(Node::from).collect()
        } else {
            vec![exp.clone()]
        };
        self.assertFact_step(lit, ProofStep::new_rule(id, &premises, args), exp)
    }

    pub fn assertFact_buffer(&self, lit: &Node, exp: &Node, psb: &ProofStepBuffer) -> bool {
        self.assertFactUsing(lit, exp, || {
            // LazyCDProof does not descend into generated proof nodes. Connect
            // all steps locally before publishing the generator for this fact.
            // See "A buffered equality-engine fact leaves helper steps open".
            let proof = Rc::new(CDProof::new(
                &self.d_proof.getManager(),
                None,
                "pfee::fact",
                true,
            ));
            if !proof.addSteps(psb, false, CDPOverwrite::ASSUME_ONLY) || !proof.hasFact(lit) {
                return None;
            }
            self.d_factProofs.insert(lit, &Some(proof.clone()));
            Some(proof)
        })
    }

    /// The caller keeps the generator alive in the current SAT context.
    pub fn assertFact_generator(
        &self,
        lit: &Node,
        exp: &Node,
        pg: &Rc<dyn ProofGenerator>,
    ) -> bool {
        self.assertFactUsing(lit, exp, || Some(pg.clone()))
    }

    pub fn assertConflict(&self, lit: &Node) -> TrustNode {
        let mut assumps = Vec::new();
        if !self.explainWithProof(lit, &mut assumps, &self.d_proof) {
            return TrustNode::null();
        }
        if *lit != self.d_false
            && !self.d_proof.addStep(
                &self.d_false,
                ProofRule::MACRO_SR_PRED_ELIM,
                std::slice::from_ref(lit),
                &[],
                true,
                CDPOverwrite::ASSUME_ONLY,
            )
        {
            return TrustNode::null();
        }
        self.ensureProofForFact(
            &self.d_false,
            &assumps,
            TrustNodeKind::CONFLICT,
            self.d_proof.as_ref(),
        )
    }

    pub fn assertConflict_step(&self, id: ProofRule, exp: &[Node], args: &[Node]) -> TrustNode {
        self.assertLemma(&self.d_false, id, exp, &[], args)
    }

    pub fn assertConflict_generator(&self, exp: &[Node], pg: &Rc<dyn ProofGenerator>) -> TrustNode {
        self.assertLemma_generator(&self.d_false, exp, &[], pg)
    }

    pub fn assertLemma(
        &self,
        conc: &Node,
        id: ProofRule,
        exp: &[Node],
        noExplain: &[Node],
        args: &[Node],
    ) -> TrustNode {
        let Some((curr, assumps, kind)) = self.explainVecWithProof(conc, exp, noExplain) else {
            return TrustNode::null();
        };
        let outer = self.lazyProof(&curr);
        if !outer.addStep(conc, id, exp, args, false, CDPOverwrite::ASSUME_ONLY) {
            return TrustNode::null();
        }
        self.ensureProofForFact(conc, &assumps, kind, outer.as_ref())
    }

    pub fn assertLemma_generator(
        &self,
        conc: &Node,
        exp: &[Node],
        noExplain: &[Node],
        pg: &Rc<dyn ProofGenerator>,
    ) -> TrustNode {
        let Some((curr, assumps, kind)) = self.explainVecWithProof(conc, exp, noExplain) else {
            return TrustNode::null();
        };
        let default: Rc<dyn ProofGenerator> = curr;
        let outer = LazyCDProofChain::new(
            &self.d_proof.getManager(),
            true,
            None,
            Some(&default),
            false,
            "pfee::lemma",
        );
        outer.addLazyStep(conc, pg);
        self.ensureProofForFact(conc, &assumps, kind, &outer)
    }

    pub fn explain(&self, conc: &Node) -> TrustNode {
        let curr = self.lazyProof(&self.d_proof);
        let mut assumps = Vec::new();
        if !self.explainWithProof(conc, &mut assumps, &curr) {
            return TrustNode::null();
        }
        self.ensureProofForFact(conc, &assumps, TrustNodeKind::PROP_EXP, curr.as_ref())
    }

    fn assertFact_step(&self, lit: &Node, step: ProofStep, exp: &Node) -> bool {
        self.assertFactUsing(lit, exp, || {
            self.d_factPg.addStep(lit, step, CDPOverwrite::NEVER);
            Some(self.d_factPg.clone())
        })
    }

    fn assertFactUsing(
        &self,
        lit: &Node,
        reason: &Node,
        generator: impl FnOnce() -> Option<Rc<dyn ProofGenerator>>,
    ) -> bool {
        let (atom, polarity) = literal(lit);
        let ee = self.equalityEngine();
        if self.holds(&ee, atom, polarity) {
            return false;
        }
        let Some(pg) = generator() else {
            return false;
        };
        self.d_proof
            .addLazyStep(lit, &pg, false, "ProofEqEngine::assertFact", false);
        // Register the generator before propagation can call back to explain it.
        self.assertFactInternal(&ee, atom, polarity, reason)
    }

    fn assertFactInternal(
        &self,
        ee: &EqualityEngine,
        atom: &TNode,
        polarity: bool,
        reason: &Node,
    ) -> bool {
        let added = if atom.getKind() == Kind::EQUAL {
            ee.assertEquality(atom, polarity, reason)
        } else {
            ee.assertPredicate(atom, polarity, reason)
        };
        if added {
            self.d_keep.insert(&Node::from(atom));
            self.d_keep.insert(reason);
        }
        added
    }

    fn holds(&self, ee: &EqualityEngine, atom: &TNode, polarity: bool) -> bool {
        if atom.getKind() == Kind::EQUAL {
            return ee.hasTerm(&atom[0])
                && ee.hasTerm(&atom[1])
                && if polarity {
                    ee.areEqual(&atom[0], &atom[1])
                } else {
                    ee.areDisequal(&atom[0], &atom[1], false)
                };
        }
        let value = if polarity {
            &self.d_true
        } else {
            &self.d_false
        };
        ee.hasTerm(atom) && ee.areEqual(atom, value)
    }

    fn explainVecWithProof(
        &self,
        conc: &Node,
        exp: &[Node],
        noExplain: &[Node],
    ) -> Option<(Rc<LazyCDProof>, Vec<Node>, TrustNodeKind)> {
        Assert!(*conc != self.d_true);
        let (curr, kind) = if *conc == self.d_false && noExplain.is_empty() {
            (self.d_proof.clone(), TrustNodeKind::CONFLICT)
        } else {
            (self.lazyProof(&self.d_proof), TrustNodeKind::LEMMA)
        };
        let mut assumps = Vec::new();
        for prem in exp {
            if noExplain.contains(prem) {
                assumps.push(prem.clone());
                curr.addLazyStep(
                    prem,
                    &self.d_assumpPg,
                    false,
                    "ProofEqEngine::assertLemma",
                    false,
                );
            } else if !self.explainWithProof(prem, &mut assumps, &curr) {
                return None;
            }
        }
        Some((curr, assumps, kind))
    }

    fn explainWithProof(&self, lit: &Node, assumps: &mut Vec<Node>, curr: &LazyCDProof) -> bool {
        let (atom, polarity) = literal(lit);
        Assert!(atom.getKind() != Kind::AND);
        let ee = self.equalityEngine();
        let mut reasons = Vec::new();
        let proof = if atom.getKind() == Kind::EQUAL {
            if atom[0] == atom[1] {
                // cvc5 leaves a reflexive equality open, for the lazy proof to
                // expand with the proof of a fact asserting it. See "A
                // reflexive equality-engine fact leaks its premises".
                if polarity {
                    curr.addStep(
                        lit,
                        ProofRule::REFL,
                        &[],
                        &[Node::from(&atom[0])],
                        true,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                }
                return true;
            }
            let (lhs, rhs) = (&atom[0], &atom[1]);
            if !ee.hasTerm(lhs) || !ee.hasTerm(rhs) {
                return false;
            }
            let explainable = if polarity {
                // A conflicting merge records its proof edge without uniting
                // the classes of the two constant representatives.
                (!ee.consistent() && lhs.isConst() && rhs.isConst()) || ee.areEqual(lhs, rhs)
            } else {
                ee.areDisequal(lhs, rhs, true)
            };
            if !explainable {
                return false;
            }
            ee.explainEquality_proof(lhs, rhs, polarity, &mut reasons)
        } else {
            let value = if polarity {
                &self.d_true
            } else {
                &self.d_false
            };
            if !ee.hasTerm(atom) || !ee.areEqual(atom, value) {
                return false;
            }
            ee.explainPredicate_proof(atom, polarity, &mut reasons)
        };
        for reason in reasons {
            let reason = Node::from(reason);
            if !assumps.contains(&reason) {
                assumps.push(reason);
            }
        }
        // add the steps in the equality engine proof to the Proof
        proof.addToProof(curr, None, None);
        true
    }

    fn ensureProofForFact(
        &self,
        conc: &Node,
        assumps: &[Node],
        kind: TrustNodeKind,
        curr: &dyn ProofGenerator,
    ) -> TrustNode {
        let Some(body) = curr.getProofFor(conc) else {
            return TrustNode::null();
        };
        let body = ProofNode::clone(&body);
        let mut scopeAssumps: Vec<_> = assumps
            .iter()
            .flat_map(|fact| {
                if fact.getKind() == Kind::AND {
                    fact.begin().map(Node::from).collect()
                } else {
                    vec![fact.clone()]
                }
            })
            .collect();
        let pnm = self.d_proof.getManager();
        let Some(mut proof) = pnm.mkScope(&body, &mut scopeAssumps, true, true, &Node::null())
        else {
            return TrustNode::null();
        };
        if scopeAssumps.is_empty()
            && matches!(kind, TrustNodeKind::PROP_EXP | TrustNodeKind::CONFLICT)
        {
            // Both trust node kinds have an explicit explanation, even true.
            // See "An unconditional equality-engine conflict has a different proof conclusion".
            scopeAssumps.push(self.d_true.clone());
            let Some(scoped) = pnm.mkScope(&proof, &mut scopeAssumps, false, false, &Node::null())
            else {
                return TrustNode::null();
            };
            proof = scoped;
        }
        let nm = conc.getNodeManager();
        let exp = nm.mkAnd(&scopeAssumps);
        // Make the lemma or conflict node. This must exactly match the
        // conclusion of SCOPE.
        let formula = if kind == TrustNodeKind::CONFLICT {
            Assert!(*conc == self.d_false);
            exp.clone()
        } else if exp == self.d_true {
            conc.clone()
        } else if *conc == self.d_false {
            // cvc5 uses exp.negate(), which drops a negation that SCOPE keeps.
            // See "A refuting equality-engine lemma has a different proof conclusion".
            exp.notNode()
        } else {
            nm.mkNode(Kind::IMPLIES, (&exp, conc))
        };
        Assert!(proof.isClosed());
        match kind {
            TrustNodeKind::CONFLICT => self.d_eager.mkTrustNode(&formula, Some(&proof), true),
            TrustNodeKind::LEMMA => self.d_eager.mkTrustNode(&formula, Some(&proof), false),
            TrustNodeKind::PROP_EXP => self.d_eager.mkTrustedPropagation(conc, &exp, Some(&proof)),
            _ => TrustNode::null(),
        }
    }

    fn lazyProof(&self, default: &Rc<LazyCDProof>) -> Rc<LazyCDProof> {
        let default: Rc<dyn ProofGenerator> = default.clone();
        Rc::new(LazyCDProof::new(
            &self.d_proof.getManager(),
            Some(&default),
            None,
            "pfee::explanation",
            true,
            true,
        ))
    }

    fn equalityEngine(&self) -> Rc<EqualityEngine> {
        self.d_ee
            .upgrade()
            .expect("the equality engine must outlive its proof layer")
    }
}

impl ProofGenerator for ProofEqEngine {
    fn getProofFor(&self, fact: &Node) -> Option<Pf> {
        self.d_eager.getProofFor(fact)
    }

    fn hasProofFor(&self, fact: &Node) -> bool {
        self.d_eager.hasProofFor(fact)
    }

    fn identify(&self) -> String {
        self.d_eager.identify()
    }
}

fn literal(lit: &TNode) -> (&TNode, bool) {
    if lit.getKind() == Kind::NOT {
        (&lit[0], false)
    } else {
        (lit, true)
    }
}
