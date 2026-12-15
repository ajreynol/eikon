//! Port of src/smt/difficulty_post_processor.{h,cpp}.
//!
//! Implementation of module for processing the difficulty of input
//! assumptions based on proof nodes. Tracing is omitted.

use std::collections::BTreeMap;

use crate::proof::proof_node::Pf;
use crate::proof::proof_node_updater::ProofNodeUpdaterCallback;
use crate::util::rational::Rational;
use crate::{Assert, Node, NodeManager, ProofRule};

/// A postprocess callback that computes difficulty based on the structure of
/// the proof. In particular, this class assesses what the source of an
/// assertion was by considering the shape of the proof. For instance, if
/// assertion A entails x=t, and this was used to derive a substitution
/// { x -> t } to assertion B, then B is the source of B*{ x -> t }. The
/// difficulty of this assertion is carried to B and not A. The reason is
/// that A can be understood as a definition, and is eliminated, whereas B
/// was persistent if B*{ x -> t } was a prepreprocessed assertion.
///
/// Note that this postprocess callback is intended to be run on the proof
/// of a single preprocessed assertion C. If C was derived by proof with
/// free assumptions A_1, ..., A_n, then for each A_i that is a "source" as
/// described above, we increment the difficulty of A_i by the difficulty
/// value assigned to C.
///
/// This means that the user should:
/// (1) call setCurrentDifficulty(d) with the current difficulty value d of
/// the preprocessed assertion C they are considering,
/// (2) Run a proof node updater with this callback on the proof of C,
/// (3) call getDifficultyMap after processing the proofs for all preprocessed
/// assertions, to compute the difficulty for each source assertion A_i.
#[derive(Default)]
pub struct DifficultyPostprocessCallback {
    /// The current difficulty of the assertion whose proof of preprocessing
    /// we are considering.
    d_currDifficulty: u64,
    /// The current accumulated difficulty map
    d_accMap: BTreeMap<Node, u64>,
}

impl DifficultyPostprocessCallback {
    pub fn new() -> Self {
        Self::default()
    }

    /// Set current difficulty of the next proof to process to the (integer)
    /// value stored in Node d. This value will be assigned to all the free
    /// assumptions of the proof we traverse next. This value is stored in
    /// d_currDifficulty.
    ///
    /// @return true if the difficulty value was successfully extracted
    pub fn setCurrentDifficulty(&mut self, d: &Node) -> bool {
        if d.isConst()
            && d.getType(None).isInteger()
            && d.getConst::<Rational>().sgn() >= 0
            && d.getConst::<Rational>().getNumerator().fitsUnsignedInt()
        {
            self.d_currDifficulty =
                u64::from(d.getConst::<Rational>().getNumerator().toUnsignedInt());
            return true;
        }
        false
    }

    /// Get the (acculumated) difficulty map for the last processed proof node
    pub fn getDifficultyMap(&self, nm: &NodeManager, dmap: &mut BTreeMap<Node, Node>) {
        Assert!(dmap.is_empty());
        for (n, d) in &self.d_accMap {
            dmap.insert(n.clone(), nm.mkConstInt(&Rational::from(*d)));
        }
    }
}

impl ProofNodeUpdaterCallback for DifficultyPostprocessCallback {
    /// Should proof pn be updated? This is used to selectively traverse to
    /// e.g. the source of an assertion.
    fn shouldUpdate(&mut self, pn: &Pf, _fa: &[Node], continueUpdate: &mut bool) -> bool {
        let r = pn.getRule();
        if r == ProofRule::ASSUME {
            *self.d_accMap.entry(pn.getResult()).or_insert(0) += self.d_currDifficulty;
        } else if r == ProofRule::MACRO_SR_EQ_INTRO || r == ProofRule::MACRO_SR_PRED_INTRO {
            // premise is just a substitution, ignore
            *continueUpdate = false;
            return false;
        }
        true
    }
}
