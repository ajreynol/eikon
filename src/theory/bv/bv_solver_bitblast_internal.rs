//! Port of src/theory/bv/bv_solver_bitblast_internal.{h,cpp}.
//!
//! Bit-blasting solver that supports multiple SAT back ends.
//!
//! Bit-blasting solver that uses the internal SAT solver: the bit-blasting
//! lemmas it sends to the inference manager are solved by the main SAT
//! solver. Trace output is omitted, as in the safe build.

use std::collections::BTreeSet;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::node::{Node, TNode};
use crate::options::bv_options::BitblastMode;
use crate::proof::eager_proof_generator::EagerProofGenerator;
use crate::proof::proof_generator::ProofGenerator;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::theory::bv::bitblast::proof_bitblaster::BBProof;
use crate::theory::bv::bv_solver::{BVSolver, BVSolver_data};
use crate::theory::bv::utils;
use crate::theory::ee_setup_info::EeSetupInfo;
use crate::theory::inference_id::InferenceId;
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::theory::theory_model::TheoryModel;
use crate::theory::theory_state::TheoryState;
use crate::util::hash::HashSet;
use crate::util::integer::Integer;
use crate::{Kind, ProofRule};

fn isBVAtom(n: &TNode) -> bool {
    (n.getKind() == Kind::EQUAL && n[0].getType(None).isBitVector())
        || n.getKind() == Kind::BITVECTOR_ULT
        || n.getKind() == Kind::BITVECTOR_ULE
        || n.getKind() == Kind::BITVECTOR_SLT
        || n.getKind() == Kind::BITVECTOR_SLE
}

/// Traverse Boolean nodes and collect BV atoms.
fn collectBVAtoms(n: &TNode, atoms: &mut HashSet<Node>) {
    let mut visit: Vec<TNode> = Vec::new();
    let mut visited: HashSet<TNode> = HashSet::default();

    visit.push(n.clone());

    while let Some(cur) = visit.pop() {
        if visited.contains(&cur) || !cur.getType(None).isBoolean() {
            continue;
        }

        visited.insert(cur.clone());
        if isBVAtom(&cur) {
            atoms.insert(Node::from(&cur));
            continue;
        }

        visit.extend(cur.begin().cloned());
    }
}

pub struct BVSolverBitblastInternal {
    base: BVSolver_data,
    /// Bit-blaster used to bit-blast atoms/terms.
    d_bitblaster: BBProof,
    /// Proof generator for unpacking BITVECTOR_EAGER_ATOM.
    ///
    /// eikon: made when proofs are on, as eikon's EagerProofGenerator needs
    /// a proof node manager; it is used only then.
    d_epg: Option<Rc<EagerProofGenerator>>,
}

impl BVSolverBitblastInternal {
    pub fn new(
        env: &Rc<Env>,
        s: &Weak<dyn TheoryState>,
        inferMgr: &Weak<dyn TheoryInferenceManager>,
    ) -> Self {
        Self {
            base: BVSolver_data::new(env, s, inferMgr),
            d_bitblaster: BBProof::new(env, Some(s), false),
            d_epg: env
                .getProofNodeManager()
                .map(|pnm| Rc::new(EagerProofGenerator::new(&pnm, None, "EagerProofGenerator"))),
        }
    }

    /// Sends a bit-blasting lemma fact <=> d_bitblaster.bbAtom(fact) to the
    /// inference manager.
    fn addBBLemma(&self, fact: &TNode) {
        if !self.d_bitblaster.hasBBAtom(fact) {
            self.d_bitblaster.bbAtom(fact);
        }
        let nm = self.base.base.nodeManager();

        let atom_bb = self.d_bitblaster.getStoredBBAtom(fact);
        let lemma = nm.mkNode(Kind::EQUAL, (fact, &atom_bb));

        let im = self.base.d_im.get();
        if !self.base.base.env().isTheoryProofProducing() {
            im.lemma(
                &TNode::from(&lemma),
                InferenceId::BV_BITBLAST_INTERNAL_BITBLAST_LEMMA,
                None,
            );
        } else {
            let pg: Rc<dyn ProofGenerator> = self.d_bitblaster.getProofGenerator();
            let tlem = TrustNode::mkTrustLemma(&lemma, Some(&pg));
            im.trustedLemma(
                &tlem,
                InferenceId::BV_BITBLAST_INTERNAL_BITBLAST_LEMMA,
                None,
            );
        }
    }
}

impl BVSolver for BVSolverBitblastInternal {
    fn BVSolver_data(&self) -> &BVSolver_data {
        &self.base
    }

    fn needsEqualityEngine(&self, _esi: &mut EeSetupInfo) -> bool {
        // Disable equality engine if --bitblast=eager is enabled.
        self.base.base.options().borrow().bv().bitblastMode != BitblastMode::EAGER
    }

    fn preRegisterTerm(&self, _n: &TNode) {}

    fn preNotifyFact(
        &self,
        _atom: &TNode,
        _pol: bool,
        fact: &TNode,
        _isPrereg: bool,
        _isInternal: bool,
    ) -> bool {
        let fact = if fact.getKind() == Kind::NOT {
            fact[0].clone()
        } else {
            fact.clone()
        };

        if isBVAtom(&fact) {
            self.addBBLemma(&fact);
        } else if fact.getKind() == Kind::BITVECTOR_EAGER_ATOM {
            let n = fact[0].clone();

            let nm = self.base.base.nodeManager();
            let lemma = nm.mkNode(Kind::EQUAL, (&fact, &n));

            let im = self.base.d_im.get();
            if !self.base.base.env().isTheoryProofProducing() {
                im.lemma(
                    &TNode::from(&lemma),
                    InferenceId::BV_BITBLAST_INTERNAL_EAGER_LEMMA,
                    None,
                );
            } else {
                let tlem = self
                    .d_epg
                    .as_ref()
                    .expect("proofs are on")
                    .mkTrustNode_step(
                        &lemma,
                        ProofRule::BV_EAGER_ATOM,
                        &[],
                        &[Node::from(&fact)],
                        false,
                    );
                im.trustedLemma(&tlem, InferenceId::BV_BITBLAST_INTERNAL_EAGER_LEMMA, None);
            }

            let mut bv_atoms: HashSet<Node> = HashSet::default();
            collectBVAtoms(&n, &mut bv_atoms);
            for nn in &bv_atoms {
                self.addBBLemma(&TNode::from(nn));
            }
        }

        // Disable the equality engine in --bitblast=eager mode. Otherwise
        // return false to enable equality engine reasoning in Theory.
        self.base.base.options().borrow().bv().bitblastMode == BitblastMode::EAGER
    }

    fn explain(&self, n: &TNode) -> TrustNode {
        self.base.d_im.get().explainLit(n)
    }

    fn identify(&self) -> String {
        "BVSolverBitblastInternal".to_owned()
    }

    fn collectModelValues(&self, m: &dyn TheoryModel, termSet: &BTreeSet<Node>) -> bool {
        self.d_bitblaster.collectModelValues(m, termSet)
    }

    fn getValue(&self, node: &TNode, initialize: bool) -> Node {
        if node.isConst() {
            return Node::from(node);
        }

        let nm = node.getNodeManager();
        if !self.d_bitblaster.hasBBTerm(node) {
            return if initialize {
                utils::mkConst(&nm, utils::getSize(node), 0u32)
            } else {
                Node::null()
            };
        }

        let state = self.base.d_state.get();
        let val = state.getValuation();

        let mut bits: Vec<Node> = Vec::new();
        self.d_bitblaster.getBBTerm(node, &mut bits);
        let mut value = Integer::from(0);
        let one = Integer::from(1);
        let zero = Integer::from(0);
        for b in bits.iter().rev() {
            let mut satValue = false;
            let bit = if val.hasSatValue(&TNode::from(b), Some(&mut satValue)) {
                if satValue { one.clone() } else { zero.clone() }
            } else {
                if !initialize {
                    return Node::null();
                }
                zero.clone()
            };
            value = value * Integer::from(2) + bit;
        }
        utils::mkConst(&nm, bits.len() as u32, value)
    }
}
