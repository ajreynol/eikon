//! Partial port of src/prop/prop_proof_manager.{h,cpp}. Clause proof storage
//! and registration, and the notification of explained propagations and of
//! MiniSat's SatProofManager, are implemented. The other SAT callbacks and
//! logging wait for the propositional engine.

use std::cell::RefCell;
use std::rc::{Rc, Weak};

use crate::context::cdhashset::CDHashSet;
use crate::proof::lazy_proof::LazyCDProof;
use crate::proof::proof_generator::CDPOverwrite;
use crate::proof::theory_proof_step_buffer::TheoryProofStepBuffer;
use crate::proof::trust_id::TrustId;
use crate::proof::trust_node::TrustNode;
use crate::prop::minisat::sat_proof_manager::SatProofManager;
use crate::smt::env::Env;
use crate::{AlwaysAssert, Assert, Kind, Node, ProofRule};

pub struct PropPfManager {
    d_lemmaClauses: CDHashSet<Node>,
    d_inputClauses: CDHashSet<Node>,
    d_proof: Rc<LazyCDProof>,
    /// The last explained propagation, which MiniSat's proof manager saves
    /// when MiniSat attaches it below the current assertion level.
    d_currPropagationProcessed: RefCell<Node>,
    /// MiniSat's proof manager, which it sets itself, as cvc5's does.
    pub(in crate::prop) d_satPm: RefCell<Option<Weak<SatProofManager>>>,
}

impl PropPfManager {
    pub fn new(env: &Rc<Env>) -> Rc<Self> {
        let user = env.getUserContext();
        let pnm = env
            .getProofNodeManager()
            .expect("PropPfManager requires a ProofNodeManager");
        Rc::new(Self {
            d_lemmaClauses: CDHashSet::new(&user),
            d_inputClauses: CDHashSet::new(&user),
            d_proof: Rc::new(LazyCDProof::new(
                &pnm,
                None,
                Some(&user),
                "ProofCnfStream::LazyCDProof",
                false,
                true,
            )),
            d_currPropagationProcessed: RefCell::new(Node::null()),
            d_satPm: RefCell::new(None),
        })
    }

    pub fn normalizeAndRegister(&self, clauseNode: &Node, input: bool, doNormalize: bool) -> Node {
        let normClauseNode = if doNormalize {
            let psb = TheoryProofStepBuffer::new(None, None, None);
            let norm = psb.factorReorderElimDoubleNeg(clauseNode);
            // Leave an existing proof alone. Mutating a shared assumption
            // from an outer user level would survive the next context pop.
            if !self.d_proof.hasStep(&norm) {
                AlwaysAssert!(
                    self.d_proof
                        .addSteps(&psb, false, CDPOverwrite::ASSUME_ONLY)
                );
            }
            norm
        } else {
            clauseNode.clone()
        };
        if input {
            self.d_inputClauses.insert(&normClauseNode);
        } else {
            self.d_lemmaClauses.insert(&normClauseNode);
        }
        let satPm = self.d_satPm.borrow().as_ref().and_then(Weak::upgrade);
        if let Some(satPm) = satPm {
            satPm.registerSatAssumptions(std::slice::from_ref(&normClauseNode));
        }
        normClauseNode
    }

    pub fn getCnfProof(&self) -> Rc<LazyCDProof> {
        self.d_proof.clone()
    }

    pub fn getInputClauses(&self) -> Vec<Node> {
        self.d_inputClauses.key_begin().iter().cloned().collect()
    }

    pub fn getLemmaClauses(&self) -> Vec<Node> {
        self.d_lemmaClauses.key_begin().iter().cloned().collect()
    }

    /// Notify that the propagation explained by trn was added to the SAT
    /// solver: register the clause of its explanation, with the steps that
    /// clausify it if the theories produce proofs.
    pub fn notifyExplainedPropagation(&self, trn: &TrustNode) {
        let proven = trn.getProven();
        // If we are not producing proofs in the theory engine there is no
        // need to keep track in d_proof of the clausification. We still need
        // however to let the SAT proof manager know that this clause is an
        // assumption.
        let generator = trn.getGenerator();
        let proofLogging = generator.is_some();
        if let Some(generator) = &generator {
            Assert!(
                generator
                    .getProofFor(&proven)
                    .is_some_and(|pf| pf.isClosed())
            );
            self.d_proof.addLazyStep_trusted(
                &proven,
                Some(generator),
                TrustId::NONE,
                true,
                "PropPfManager::notifyExplainedPropagation",
                false,
            );
        }
        // since the propagation is added directly to the SAT solver via
        // theoryProxy, do the transformation of the lemma E1 ^ ... ^ En => P
        // into CNF here
        let nm = proven.getNodeManager();
        let mut clauseImpliesElim = Node::null();
        if proofLogging {
            clauseImpliesElim = nm.mkNode(Kind::OR, (&proven[0].notNode(), &proven[1]));
            self.d_proof.addStep(
                &clauseImpliesElim,
                ProofRule::IMPLIES_ELIM,
                std::slice::from_ref(&proven),
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        // need to eliminate AND
        let clauseExp = if proven[0].getKind() == Kind::AND {
            let mut disjunctsAndNeg: Vec<Node> = vec![Node::from(&proven[0])];
            let mut disjunctsRes: Vec<Node> = Vec::new();
            for i in 0..proven[0].getNumChildren() {
                disjunctsAndNeg.push(proven[0][i].notNode());
                disjunctsRes.push(proven[0][i].notNode());
            }
            disjunctsRes.push(Node::from(&proven[1]));
            let clauseExp = nm.mkNode(Kind::OR, &disjunctsRes);
            if proofLogging {
                // add proof steps to convert into clause
                let clauseAndNeg = nm.mkNode(Kind::OR, &disjunctsAndNeg);
                self.d_proof.addStep(
                    &clauseAndNeg,
                    ProofRule::CNF_AND_NEG,
                    &[],
                    &[Node::from(&proven[0])],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                self.d_proof.addStep(
                    &clauseExp,
                    ProofRule::RESOLUTION,
                    &[clauseAndNeg, clauseImpliesElim],
                    &[nm.mkConst(&true), Node::from(&proven[0])],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            }
            clauseExp
        } else {
            nm.mkNode(Kind::OR, (&proven[0].notNode(), &proven[1]))
        };
        let processed = self.normalizeAndRegister(&clauseExp, false, true);
        *self.d_currPropagationProcessed.borrow_mut() = processed;
        // If we are not logging the clausification, we need to add the
        // clause, as *it will be saved in the SAT solver* (i.e., as
        // clauseExp), as closed step in the d_proof, so that there are no
        // non-input assumptions.
        if !proofLogging {
            self.d_proof.addTrustedStep(
                &clauseExp,
                TrustId::THEORY_LEMMA,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
    }

    /// Get the last explained propagation, which MiniSat saves when it
    /// attaches it below the current assertion level.
    pub fn getLastExplainedPropagation(&self) -> Node {
        self.d_currPropagationProcessed.borrow().clone()
    }

    /// Reset the tracker for the last explained propagation.
    pub fn resetLastExplainedPropagation(&self) {
        *self.d_currPropagationProcessed.borrow_mut() = Node::null();
    }
}
