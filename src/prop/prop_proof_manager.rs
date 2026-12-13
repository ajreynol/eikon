//! Partial port of src/prop/prop_proof_manager.{h,cpp}. Clause proof storage
//! and registration are implemented. SAT callbacks and logging wait for the
//! propositional engine.

use std::rc::Rc;

use crate::context::cdhashset::CDHashSet;
use crate::proof::lazy_proof::LazyCDProof;
use crate::proof::proof_generator::CDPOverwrite;
use crate::proof::theory_proof_step_buffer::TheoryProofStepBuffer;
use crate::smt::env::Env;
use crate::{AlwaysAssert, Node};

pub struct PropPfManager {
    d_lemmaClauses: CDHashSet<Node>,
    d_inputClauses: CDHashSet<Node>,
    d_proof: Rc<LazyCDProof>,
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
}
