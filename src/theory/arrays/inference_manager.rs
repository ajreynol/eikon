//! Port of src/theory/arrays/inference_manager.{h,cpp}.
//!
//! The arrays inference manager. It derives from TheoryInferenceManager, so
//! it holds that class's members (`base`) and implements its trait
//! (docs/porting.md, "Inheritance and virtual methods"). `convert` takes the
//! proof rule by `&mut`, as cvc5's takes it by reference.

use std::rc::{Rc, Weak};

use crate::proof::eager_proof_generator::EagerProofGenerator;
use crate::proof::trust_id::{TrustId, mkTrustId};
use crate::smt::env::Env;
use crate::theory::inference_id::InferenceId;
use crate::theory::lemma_property::LemmaProperty;
use crate::theory::theory::Theory;
use crate::theory::theory_inference_manager::{
    TheoryInferenceManager, TheoryInferenceManager_data,
};
use crate::theory::theory_state::TheoryState;
use crate::{Assert, DebugUnhandled, Kind, Node, ProofRule, TNode};

/// The arrays inference manager.
pub struct InferenceManager {
    base: TheoryInferenceManager_data,
    /// Eager proof generator for lemmas from the above method
    d_lemmaPg: Option<Rc<EagerProofGenerator>>,
}

impl InferenceManager {
    pub fn new(env: &Rc<Env>, t: &Weak<dyn Theory>, state: &Weak<dyn TheoryState>) -> Self {
        let base = TheoryInferenceManager_data::new(env, t, state, "theory::arrays::", Some(false));
        let d_lemmaPg = if env.isTheoryProofProducing() {
            Some(Rc::new(EagerProofGenerator::new(
                &env.getProofNodeManager()
                    .expect("proofs without a proof node manager"),
                Some(&base.base.userContext()),
                "ArrayLemmaProofGenerator",
            )))
        } else {
            None
        };
        Self { base, d_lemmaPg }
    }

    /// Assert inference. This sends an internal fact to the equality engine
    /// immediately, possibly with proof support. The identifier id which
    /// rule to apply when proofs are enabled. The order of children
    /// and arguments to use in the proof step are determined internally in
    /// this method.
    ///
    /// @return true if the fact was successfully asserted, and false if the
    /// fact was redundant.
    pub fn assertInference(
        &self,
        atom: &TNode,
        polarity: bool,
        id: InferenceId,
        reason: &TNode,
        mut pfr: ProofRule,
    ) -> bool {
        Assert!(atom.getKind() == Kind::EQUAL);
        // if proofs are enabled, we determine which proof rule to add, otherwise
        // we simply assert the internal fact
        if self.isProofEnabled() {
            let fact = if polarity {
                Node::from(atom)
            } else {
                atom.notNode()
            };
            let mut children: Vec<Node> = Vec::new();
            let mut args: Vec<Node> = Vec::new();
            // convert to proof rule application
            self.convert(
                &mut pfr,
                &fact,
                &Node::from(reason),
                &mut children,
                &mut args,
            );
            return self.assertInternalFact_rule(atom, polarity, id, pfr, &children, &args);
        }
        self.assertInternalFact(atom, polarity, id, reason)
    }

    /// Send lemma (exp => conc) based on proof rule id with properties p.
    pub fn arrayLemma(
        &self,
        conc: &Node,
        id: InferenceId,
        exp: &Node,
        mut pfr: ProofRule,
        p: Option<LemmaProperty>,
    ) -> bool {
        let p = p.unwrap_or(LemmaProperty::NONE);
        let nm = self.base.base.nodeManager();
        if self.isProofEnabled() {
            let mut children: Vec<Node> = Vec::new();
            let mut args: Vec<Node> = Vec::new();
            // convert to proof rule application
            self.convert(&mut pfr, conc, exp, &mut children, &mut args);
            // make the trusted lemma based on the eager proof generator and send
            let tlem = self
                .d_lemmaPg
                .as_ref()
                .expect("proofs without the lemma proof generator")
                .mkTrustNode_step(conc, pfr, &children, &args, false);
            return self.trustedLemma(&tlem, id, Some(p));
        }
        // send lemma without proofs
        let lem = nm.mkNode(Kind::IMPLIES, &[exp.clone(), conc.clone()]);
        self.lemma(&lem, id, Some(p))
    }

    /// Converts a conclusion, explanation and proof rule id used by the array
    /// theory to the set of arguments required for a proof rule application.
    fn convert(
        &self,
        id: &mut ProofRule,
        conc: &Node,
        exp: &Node,
        children: &mut Vec<Node>,
        args: &mut Vec<Node>,
    ) {
        // note that children must contain something equivalent to exp,
        // regardless of the ProofRule.
        match *id {
            ProofRule::MACRO_SR_PRED_INTRO => {
                Assert!(exp.isConst());
                args.push(conc.clone());
            }
            ProofRule::ARRAYS_READ_OVER_WRITE => {
                if exp.isConst() {
                    // Premise can be shown by rewriting, use standard predicate intro rule.
                    // This is the case where we have 2 constant indices.
                    *id = ProofRule::MACRO_SR_PRED_INTRO;
                    args.push(conc.clone());
                } else {
                    children.push(exp.clone());
                    args.push(Node::from(&conc[0]));
                }
            }
            ProofRule::ARRAYS_READ_OVER_WRITE_CONTRA => {
                children.push(exp.clone());
            }
            ProofRule::ARRAYS_READ_OVER_WRITE_1 => {
                Assert!(exp.isConst());
                args.push(Node::from(&conc[0]));
            }
            ProofRule::ARRAYS_EXT => {
                // since this rule depends on the ARRAY_DEQ_DIFF skolem which sorts
                // indices, we assert that the equality is ordered here, which it should
                // be based on the standard order for equality.
                Assert!(
                    exp.getKind() == Kind::NOT
                        && exp[0].getKind() == Kind::EQUAL
                        && exp[0][0] < exp[0][1]
                );
                children.push(exp.clone());
            }
            _ => {
                if *id != ProofRule::TRUST {
                    DebugUnhandled!("Unknown rule {:?}\n", *id);
                }
                children.push(exp.clone());
                args.push(mkTrustId(
                    &self.base.base.nodeManager(),
                    TrustId::THEORY_INFERENCE_ARRAYS,
                ));
                args.push(conc.clone());
                *id = ProofRule::TRUST;
            }
        }
    }
}

impl TheoryInferenceManager for InferenceManager {
    fn TheoryInferenceManager_data(&self) -> &TheoryInferenceManager_data {
        &self.base
    }
}
