//! Port of src/theory/bv/bitblast/bitblast_proof_generator.{h,cpp}.
//!
//! Bitblast proof generator for generating bit-blast proof steps.
//!
//! The term conversion proof generator is owned by the bit-blaster
//! (theory/bv/bitblast/proof_bitblaster), which this one points to by
//! `Weak` (docs/porting.md, "Ownership").

use std::cell::RefCell;
use std::rc::{Rc, Weak};

use crate::ProofRule;
use crate::base::pointer::Pointer;
use crate::expr::node::{Node, TNode};
use crate::proof::conv_proof_generator::TConvProofGenerator;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::CDPOverwrite;
use crate::proof::proof_generator::ProofGenerator;
use crate::proof::proof_node::Pf;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::util::hash::HashMap;

/// Proof generator fot bit-blast proofs.
pub struct BitblastProofGenerator {
    base: EnvObj,
    /// The associated term conversion proof generator, which tracks the
    /// individual bit-blast steps.
    d_tcpg: Weak<TConvProofGenerator>,
    /// Cache that maps equalities to information required to reconstruct the
    /// proof for given equality.
    d_cache: RefCell<HashMap<Node, (Node, Node)>>,
}

impl BitblastProofGenerator {
    pub fn new(env: &Rc<Env>, tcpg: &Weak<TConvProofGenerator>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_tcpg: tcpg.clone(),
            d_cache: RefCell::new(HashMap::default()),
        }
    }

    /// Record bit-blast step for bit-vector atom t.
    ///
    /// @param t Bit-vector atom
    /// @param bbt The bit-blasted term obtained from bit-blasting t without
    ///            applying any rewriting.
    /// @param eq The equality that needs to be justified,
    ///           i.e.,t = rewrite(bb(rewrite(t)))
    pub fn addBitblastStep(&self, t: &TNode, bbt: &TNode, eq: &TNode) {
        self.d_cache
            .borrow_mut()
            .entry(Node::from(eq))
            .or_insert_with(|| (Node::from(t), Node::from(bbt)));
    }
}

impl ProofGenerator for BitblastProofGenerator {
    /// Get proof for, which expects an equality of the form t = bb(t).
    /// This returns a proof based on the term conversion proof generator
    /// utility.
    fn getProofFor(&self, eq: &Node) -> Option<Pf> {
        let (t, bbt) = self
            .d_cache
            .borrow()
            .get(eq)
            .cloned()
            .expect("a bit-blast step for the equality");

        let pnm = self
            .base
            .env()
            .getProofNodeManager()
            .expect("a proof without a proof node manager");
        let cdp = CDProof::new(&pnm, None, "CDProof", true);
        // Coarse-grained bit-blast step.
        if t.isNull() {
            cdp.addStep(
                eq,
                ProofRule::MACRO_BV_BITBLAST,
                &[],
                std::slice::from_ref(eq),
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        } else {
            // Fine-grained bit-blast step for bit-blasting bit-vector atoms
            // (bbAtom()). Bit-blasting atoms involves three steps:
            //
            // 1) pre-rewrite: rewrite atom
            // 2) bit-blast rewritten atom
            // 3) post-rewrite: rewrite bit-blasted atom
            //
            // The CDProof is used for constructing the following proof of
            // transitivity:
            //
            // --------- RW  ----------- BB ------------- RW
            //  t = rwt       rwt = bbt      bbt = rwbbt
            // ---------------------------------------------- TRANS
            //                  t = rwbbt
            //
            //
            // where BB corresponds to the conversion proof PI_1 and a
            // bit-blasting step.  Note that if t and bbt remain the same after
            // rewriting the transitivity proof is not needed.
            //
            // The full proof tree is as follows:
            //
            // ------------------- RW        ------------------ BB ------------ RW
            //  P(x,y) = P(x',y')      PI_1   P(x'',y'') = bbt      bbt = rwbbt
            // ------------------------------------------------------------------ TRANS
            //                     P(x,y) = rwbbt
            //
            //
            //      PI_1 :=     -------- BB* ---------- BB*
            //                   x' = x''     y' = y''
            //                  ----------------------- CONG
            //                   P(x',y') = P(x'',y'')
            //
            //
            // where P is an arbitrary bit-vector atom and t := P(x,y), rwt :=
            // P(x',y'). BB* corresponds to recursively applying bit-blasting
            // to all the sub-terms and recording these bit-blast steps in the
            // conversion proof.

            let rwt = self.base.rewrite(&t);

            let mut transSteps: Vec<Node> = Vec::new();

            // Record pre-rewrite of bit-vector atom.
            if t != rwt {
                cdp.addStep(
                    &t.eqNode(&rwt),
                    ProofRule::MACRO_REWRITE,
                    &[],
                    std::slice::from_ref(&t),
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                transSteps.push(t.eqNode(&rwt));
            }

            // Add bit-blast proof from conversion generator.
            let pf = self
                .d_tcpg
                .get()
                .getProofFor(&rwt.eqNode(&bbt))
                .expect("a proof of the bit-blast step");
            cdp.addProof(&pf, CDPOverwrite::ASSUME_ONLY, false);
            transSteps.push(rwt.eqNode(&bbt));

            // Record post-rewrite of bit-blasted term.
            let rwbbt = self.base.rewrite(&bbt);
            if bbt != rwbbt {
                cdp.addStep(
                    &bbt.eqNode(&rwbbt),
                    ProofRule::MACRO_REWRITE,
                    &[],
                    std::slice::from_ref(&bbt),
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                transSteps.push(bbt.eqNode(&rwbbt));
            }

            // If pre- and post-rewrite did not apply, no rewrite steps need to
            // be recorded and the given equality `eq` is already justified by
            // the proof given by the conversion proof generator.
            if transSteps.len() > 1 {
                cdp.addStep(
                    eq,
                    ProofRule::TRANS,
                    &transSteps,
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            }
        }

        Some(cdp.getProofFor(eq))
    }

    fn identify(&self) -> String {
        "BitblastStepProofGenerator".to_owned()
    }
}
