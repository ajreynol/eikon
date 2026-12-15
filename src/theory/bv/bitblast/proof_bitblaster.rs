//! Port of src/theory/bv/bitblast/proof_bitblaster.{h,cpp}.
//!
//! A bit-blaster wrapper around NodeBitblaster for proof logging.
//!
//! BBProof owns its bit-blaster, term context and proof generators in
//! `Rc`s; the bit-blast proof generator points to the term conversion proof
//! generator by `Weak` (docs/porting.md, "Ownership"). cvc5 makes both
//! generators whatever the options and uses them only when proofs are
//! enabled; eikon's take the proof node manager, so they are made when there
//! is one (docs/porting.md, "Trust nodes and eager generators").

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::rc::{Rc, Weak};

use crate::expr::node::{Node, TNode};
use crate::expr::term_context::{TermContext, TheoryLeafTermContext};
use crate::proof::conv_proof_generator::{TConvCachePolicy, TConvPolicy, TConvProofGenerator};
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::bv::bitblast::bitblast_proof_generator::BitblastProofGenerator;
use crate::theory::bv::bitblast::bitblaster::{Bits, TBitblaster};
use crate::theory::bv::bitblast::node_bitblaster::NodeBitblaster;
use crate::theory::theory::Theory;
use crate::theory::theory_id::THEORY_BV;
use crate::theory::theory_model::TheoryModel;
use crate::theory::theory_state::TheoryState;
use crate::util::hash::{HashMap, HashSet};
use crate::{Assert, Kind, ProofRule};

pub struct BBProof {
    base: EnvObj,
    /// The associated simple bit-blaster.
    d_bb: NodeBitblaster,
    /// Term context for d_tcpg to not rewrite below BV leafs.
    #[allow(dead_code)]
    d_tcontext: Rc<dyn TermContext>,
    /// Term conversion proof generator for bit-blast steps.
    d_tcpg: Option<Rc<TConvProofGenerator>>,
    /// Bitblast proof generator.
    d_bbpg: Option<Rc<BitblastProofGenerator>>,
    /// Map bit-vector nodes to bit-blasted nodes.
    d_bbMap: RefCell<HashMap<Node, Node>>,
    /// Flag to indicate whether fine-grained proofs should be recorded.
    d_recordFineGrainedProofs: bool,
}

impl BBProof {
    pub fn new(env: &Rc<Env>, state: Option<&Weak<dyn TheoryState>>, fineGrained: bool) -> Self {
        let d_bb = NodeBitblaster::new(env, state);
        let d_tcontext: Rc<dyn TermContext> = Rc::new(TheoryLeafTermContext::new(THEORY_BV));
        let d_tcpg = env.getProofNodeManager().map(|_| {
            Rc::new(TConvProofGenerator::new(
                env,
                None,
                // ONCE to visit each term only once, post-order.  FIXPOINT could
                // lead to infinite loops due to terms being rewritten to terms
                // that contain themselves
                Some(TConvPolicy::ONCE),
                // STATIC to get the same ProofNode for a shared subterm.
                Some(TConvCachePolicy::STATIC),
                Some("BBProof::TConvProofGenerator"),
                Some(&d_tcontext),
                Some(false),
            ))
        });
        let d_bbpg = d_tcpg
            .as_ref()
            .map(|tcpg| Rc::new(BitblastProofGenerator::new(env, &Rc::downgrade(tcpg))));
        Self {
            base: EnvObj::new(env),
            d_bb,
            d_tcontext,
            d_tcpg,
            d_bbpg,
            d_bbMap: RefCell::new(HashMap::default()),
            d_recordFineGrainedProofs: fineGrained,
        }
    }

    /// Bit-blast atom 'node'.
    pub fn bbAtom(&self, node: &TNode) {
        let fineProofs = self.isProofsEnabled() && self.d_recordFineGrainedProofs;

        // Bit-blasting bit-vector atoms consists of 3 steps:
        //   1. rewrite the atom
        //   2. bit-blast the rewritten atom
        //   3. rewrite the resulting bit-blasted term
        //
        // This happens in a single call to d_bb->bbAtom(...). When we record
        // fine-grained proofs, we explicitly record the above 3 steps.
        //
        // Note: The below post-order traversal corresponds to the recursive
        // bit-blasting of bit-vector terms that happens implicitly when
        // calling the corresponding bit-blasting strategy in
        // d_bb->bbAtom(...).
        if fineProofs {
            let tcpg = self.d_tcpg.as_ref().expect("proofs are enabled");
            let mut visit: Vec<TNode> = Vec::new();
            let mut visited: HashSet<TNode> = HashSet::default();
            let nm = self.base.nodeManager();

            // post-rewrite atom
            let rwNode = self.base.rewrite(node);

            // Post-order traversal of `rwNode` to make sure that all subterms
            // are bit-blasted and recorded.
            visit.push(TNode::from(&rwNode));
            while let Some(n) = visit.last().cloned() {
                if self.hasBBAtom(&n) || self.hasBBTerm(&n) {
                    visit.pop();
                    continue;
                }

                if !visited.contains(&n) {
                    visited.insert(n.clone());
                    if !<dyn Theory>::isLeafOf(&n, THEORY_BV, None) {
                        visit.extend(n.begin().cloned());
                    }
                } else {
                    // Handle BV theory leafs as variables, i.e., apply the
                    // BITVECTOR_BIT operator to each bit of `n`.
                    let nn = Node::from(&n);
                    if <dyn Theory>::isLeafOf(&n, THEORY_BV, None) && !n.isConst() {
                        let mut bits: Bits<Node> = Vec::new();
                        self.d_bb.makeVariable(&n, &mut bits);

                        let bbt = nm.mkNode(Kind::BITVECTOR_FROM_BOOLS, &bits);
                        self.d_bbMap
                            .borrow_mut()
                            .entry(nn.clone())
                            .or_insert_with(|| bbt.clone());
                        tcpg.addRewriteStep_rule(
                            &nn,
                            &bbt,
                            ProofRule::BV_BITBLAST_STEP,
                            &[],
                            &[nn.eqNode(&bbt)],
                            None,
                            None,
                        );
                    } else if n.getType(None).isBitVector() {
                        let mut bits: Bits<Node> = Vec::new();
                        self.d_bb.bbTerm(&n, &mut bits);

                        let bbt = nm.mkNode(Kind::BITVECTOR_FROM_BOOLS, &bits);
                        let rbbt = if n.isConst() {
                            self.d_bbMap
                                .borrow_mut()
                                .entry(nn.clone())
                                .or_insert_with(|| bbt.clone());
                            nn.clone()
                        } else {
                            self.d_bbMap
                                .borrow_mut()
                                .entry(nn.clone())
                                .or_insert_with(|| bbt.clone());
                            self.reconstruct(&n)
                        };
                        tcpg.addRewriteStep_rule(
                            &rbbt,
                            &bbt,
                            ProofRule::BV_BITBLAST_STEP,
                            &[],
                            &[rbbt.eqNode(&bbt)],
                            None,
                            None,
                        );
                    } else {
                        Assert!(nn == rwNode);
                    }
                    visit.pop();
                }
            }

            // Bit-blast given rewritten bit-vector atom `node`.
            // Note: This will pre and post-rewrite and store it in the
            // bit-blasting cache.
            self.d_bb.bbAtom(node);
            let result = self.d_bb.getStoredBBAtom(node);

            // Retrieve bit-blasted `rwNode` without post-rewrite.
            let bbt = if rwNode.getKind() == Kind::CONST_BOOLEAN
                || rwNode.getKind() == Kind::BITVECTOR_BIT
            {
                rwNode.clone()
            } else {
                self.d_bb.applyAtomBBStrategy(&rwNode)
            };

            let rbbt = self.reconstruct(&rwNode);

            tcpg.addRewriteStep_rule(
                &rbbt,
                &bbt,
                ProofRule::BV_BITBLAST_STEP,
                &[],
                &[rbbt.eqNode(&bbt)],
                None,
                None,
            );

            self.getProofGenerator()
                .addBitblastStep(node, &bbt, &node.eqNode(&result));
        } else {
            self.d_bb.bbAtom(node);

            // Record coarse-grain bit-blast proof step.
            if self.isProofsEnabled() && !self.d_recordFineGrainedProofs {
                let bbt = self.getStoredBBAtom(node);
                self.getProofGenerator().addBitblastStep(
                    &TNode::default(),
                    &TNode::default(),
                    &node.eqNode(&bbt),
                );
            }
        }
    }

    /// Helper to reconstruct term `t` based on `d_bbMap`.
    fn reconstruct(&self, t: &TNode) -> Node {
        let nm = self.base.nodeManager();

        let mut children: Vec<Node> = Vec::new();
        if t.getMetaKind() == crate::expr::metakind::metakind::PARAMETERIZED {
            children.push(t.getOperator());
        }
        for child in t.begin() {
            children.push(self.d_bbMap.borrow()[child].clone());
        }
        nm.mkNode(t.getKind(), &children)
    }

    /// Check if atom was already bit-blasted.
    pub fn hasBBAtom(&self, atom: &TNode) -> bool {
        self.d_bb.hasBBAtom(atom)
    }

    /// Check if term was already bit-blasted.
    pub fn hasBBTerm(&self, atom: &TNode) -> bool {
        self.d_bb.hasBBTerm(atom)
    }

    /// Get bit-blasted node stored for atom.
    pub fn getStoredBBAtom(&self, node: &TNode) -> Node {
        self.d_bb.getStoredBBAtom(node)
    }

    /// Get bit-blasted bits stored for node.
    pub fn getBBTerm(&self, node: &TNode, bits: &mut Bits<Node>) {
        self.d_bb.getBBTerm(node, bits);
    }

    /// Collect model values for all relevant terms given in 'relevantTerms'.
    pub fn collectModelValues(&self, m: &dyn TheoryModel, relevantTerms: &BTreeSet<Node>) -> bool {
        self.d_bb.collectModelValues(m, relevantTerms)
    }

    /// eikon: only called when proofs are enabled (see the header).
    pub fn getProofGenerator(&self) -> Rc<BitblastProofGenerator> {
        self.d_bbpg.clone().expect("proofs are enabled")
    }

    /// Return true if proofs are enabled.
    fn isProofsEnabled(&self) -> bool {
        self.base.env().isTheoryProofProducing()
    }
}
