//! Port of src/proof/rewrite_proof_generator.{h,cpp}.

use std::rc::Rc;

use crate::proof::method_id::{MethodId, addMethodIds};
use crate::proof::proof_generator::ProofGenerator;
use crate::proof::proof_node::Pf;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::{DebugUnhandled, Kind, Node, ProofRule};

/// Proves equalities between a term and its result under a rewriting method.
pub struct RewriteProofGenerator {
    base: EnvObj,
    d_id: MethodId,
    d_pargs: Vec<Node>,
}

impl RewriteProofGenerator {
    pub fn new(env: &Rc<Env>, id: Option<MethodId>) -> Self {
        let d_id = id.unwrap_or(MethodId::RW_REWRITE);
        let mut d_pargs = Vec::new();
        addMethodIds(
            &env.getNodeManager(),
            &mut d_pargs,
            MethodId::SB_DEFAULT,
            MethodId::SBA_SEQUENTIAL,
            d_id,
        );
        Self {
            base: EnvObj::new(env),
            d_id,
            d_pargs,
        }
    }
}

impl ProofGenerator for RewriteProofGenerator {
    fn getProofFor(&self, fact: &Node) -> Option<Pf> {
        if fact.getKind() != Kind::EQUAL {
            DebugUnhandled!("Expected an equality in RewriteProofGenerator, got {fact:?}");
            return None;
        }
        let env = self.base.env();
        let pnm = env.getProofNodeManager().expect("proofs are enabled");
        let t = &fact[0];
        if env.rewriteViaMethod(t, self.d_id) != fact[1] {
            DebugUnhandled!("Could not prove {fact:?} via RewriteProofGenerator");
            return None;
        }
        let mut pargs = vec![Node::from(t)];
        pargs.extend_from_slice(&self.d_pargs);
        let pf = pnm.mkNode(ProofRule::MACRO_SR_EQ_INTRO, &[], &pargs, fact);
        while pargs.pop().is_some() {}
        pf
    }

    fn identify(&self) -> String {
        "RewriteProofGenerator".to_owned()
    }
}

impl Drop for RewriteProofGenerator {
    fn drop(&mut self) {
        while self.d_pargs.pop().is_some() {}
    }
}
