//! Port of src/theory/theory_engine_proof_generator.{h,cpp}.

use std::rc::Rc;

use crate::context::cdhashmap::CDHashMap;
use crate::context::context::Context;
use crate::proof::lazy_proof::LazyCDProof;
use crate::proof::proof_generator::ProofGenerator;
use crate::proof::proof_node::Pf;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::{Assert, Kind, Node, TNode, Unhandled};

/// eikon: the value is an Option, as a map's values have a default; it is
/// never None.
type NodeLazyCDProofMap = CDHashMap<Node, Option<Rc<LazyCDProof>>>;

pub struct TheoryEngineProofGenerator {
    base: EnvObj,
    /// Map from formulas to lazy CD proofs
    d_proofs: NodeLazyCDProofMap,
    /// The false node
    d_false: Node,
}

impl TheoryEngineProofGenerator {
    pub fn new(env: &Rc<Env>, c: &Context) -> Self {
        let base = EnvObj::new(env);
        let d_false = base.nodeManager().mkConst(&false);
        Self {
            base,
            d_proofs: CDHashMap::new(c),
            d_false,
        }
    }

    /// Make trust explanation. Called when lpf has a proof of lit from free
    /// assumptions in exp.
    ///
    /// This stores lpf in the map d_proofs below and returns the trust node
    /// for this propagation, which has TrustNodeKind TrustNodeKind::PROP_EXP.
    /// If this explanation already exists, then the previous explanation is
    /// taken, which also suffices for proving the implication.
    pub fn mkTrustExplain(
        self: &Rc<Self>,
        lit: &TNode,
        exp: &Node,
        lpf: &Rc<LazyCDProof>,
    ) -> TrustNode {
        let this: Rc<dyn ProofGenerator> = self.clone();
        let trn;
        let p;
        if *lit == *self.d_false {
            // propagation of false is a conflict
            trn = TrustNode::mkTrustConflict(exp, Some(&this));
            p = trn.getProven();
            Assert!(p.getKind() == Kind::NOT);
        } else {
            trn = TrustNode::mkTrustPropExp(&Node::from(lit), exp, Some(&this));
            p = trn.getProven();
            Assert!(p.getKind() == Kind::IMPLIES && p.getNumChildren() == 2);
        }
        // should not already be proven
        if self.d_proofs.find(&p).is_none() {
            // we will prove the fact p using the proof from lpf.
            self.d_proofs.insert(&p, &Some(lpf.clone()));
        }
        trn
    }
}

impl ProofGenerator for TheoryEngineProofGenerator {
    /// Get proof for, which expects implications corresponding to explained
    /// propagations (=> exp lit) registered by the above method. This
    /// currently involves calling the mkScope method of ProofNodeManager
    /// internally, which returns a closed proof.
    fn getProofFor(&self, f: &Node) -> Option<Pf> {
        let lcp = self.d_proofs.find(f)?.get().clone().expect("a lazy proof");
        // finalize it via scope
        let mut scopeAssumps = Vec::new();
        // should only ask this generator for proofs of implications, or
        // conflicts
        let exp;
        let conclusion;
        if f.getKind() == Kind::IMPLIES && f.getNumChildren() == 2 {
            exp = Node::from(&f[0]);
            conclusion = Node::from(&f[1]);
        } else if f.getKind() == Kind::NOT {
            exp = Node::from(&f[0]);
            conclusion = self.d_false.clone();
        } else {
            Unhandled!(
                "TheoryEngineProofGenerator::getProofFor: unexpected fact {}",
                f.toString()
            );
        }
        // get the assumptions to assume in a scope
        if exp.getKind() == Kind::AND {
            for fc in exp.begin() {
                scopeAssumps.push(Node::from(fc));
            }
        } else {
            scopeAssumps.push(exp);
        }
        // get the proof for conclusion
        let pfb = lcp.getProofFor(&conclusion);
        // call the scope method of proof node manager
        let pnm = self
            .base
            .env()
            .getProofNodeManager()
            .expect("a proof without a proof node manager");
        let pf = pnm.mkScope(&pfb, &mut scopeAssumps, true, false, &Node::null());

        if pf.as_ref().is_none_or(|pf| pf.getResult() != *f) {
            Unhandled!(
                "TheoryEngineProofGenerator::getProofFor: unexpected return proof\n  Expected: {}\n       Got: {}",
                f.toString(),
                pf.map_or_else(|| "null".to_string(), |pf| pf.getResult().toString())
            );
        }
        pf
    }

    /// Identify this generator (for debugging, etc..)
    fn identify(&self) -> String {
        "TheoryEngineProofGenerator".to_string()
    }
}
