//! Port of src/theory/uf/conversions_solver.{h,cpp}.
//!
//! Arith-bitvector conversions solver.
//!
//! Left out, for an option value that safe mode never has: the model-based
//! refinement of `checkReduction`, which `--model-based-arith-bv-conv`
//! (expert, off) turns on, with the inference `UF_ARITH_BV_CONV_VALUE_REFINE`
//! that only it makes. Trace output is omitted, as in the safe build.

use std::rc::{Rc, Weak};

use crate::ProofRule;
use crate::base::pointer::Pointer;
use crate::context::cdhashset::CDHashSet;
use crate::context::cdlist::CDList;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::proof::eager_proof_generator::EagerProofGenerator;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::arith::arith_utilities as arith;
use crate::theory::inference_id::InferenceId;
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::theory::theory_state::TheoryState;

/// Arith-bitvector conversions solver.
///
/// This implements a lazy reduction schema for bv2nat and int2bv terms,
/// where lemmas of the form e.g. `(bv2nat x) = t` are added on demand
/// where `t` is the reduced form of `(bv2nat x)`.
pub struct ConversionsSolver {
    /// eikon: nothing reads it, as the one option the solver reads is fixed
    /// (see the header)
    #[allow(dead_code)]
    base: EnvObj,
    /// Reference to the state object
    d_state: Weak<dyn TheoryState>,
    /// Reference to the inference manager
    d_im: Weak<dyn TheoryInferenceManager>,
    /// Conversion terms that have been registered
    d_preRegistered: CDList<Node>,
    /// Conversion terms that have been given reduction lemmas
    d_reduced: CDHashSet<Node>,
    /// Conversion terms that have been given range lemmas
    d_rangeLemma: CDHashSet<Node>,
    /// Proof generator for range lemmas, if proofs are enabled
    d_epg: Option<Rc<EagerProofGenerator>>,
}

impl ConversionsSolver {
    pub fn new(
        env: &Rc<Env>,
        state: &Weak<dyn TheoryState>,
        im: &Weak<dyn TheoryInferenceManager>,
    ) -> Self {
        let base = EnvObj::new(env);
        let u = base.userContext();
        Self {
            d_state: state.clone(),
            d_im: im.clone(),
            d_preRegistered: CDList::new(&u, None, None),
            d_reduced: CDHashSet::new(&u),
            d_rangeLemma: CDHashSet::new(&u),
            d_epg: env.isTheoryProofProducing().then(|| {
                Rc::new(EagerProofGenerator::new(
                    &env.getProofNodeManager()
                        .expect("proofs without a proof node manager"),
                    Some(&u),
                    "uf::ConversionsSolver::epg",
                ))
            }),
            base,
        }
    }

    /// Preregister term, called when a conversions application term is
    /// preregistered to the UF theory.
    pub fn preRegisterTerm(&self, term: &TNode) {
        self.d_preRegistered.push_back(&Node::from(term));
    }

    /// Check. Run at last call effort. Adds lemms to theory inference manager
    /// corresponding to range constraints and reduction equalities for
    /// conversion terms.
    pub fn check(&self) {
        // Add the range constraints for all ubv_to_int terms first. These are
        // small lemmas that often suffice to show a conflict, in which case we
        // avoid the (much larger) reduction lemmas below.
        // eikon: as cvc5's range-based loop, to the length at its start, by
        // index, as lemmas may preregister more terms
        let mut addedRangeLemma = false;
        for i in 0..self.d_preRegistered.size() {
            let a = self.d_preRegistered.index(i).clone();
            if self.checkRange(&a) {
                addedRangeLemma = true;
            }
        }
        if addedRangeLemma {
            return;
        }
        // check reductions for all bv conversion terms
        for i in 0..self.d_preRegistered.size() {
            let a = self.d_preRegistered.index(i).clone();
            self.checkReduction(&a);
        }
    }

    /// Send the range lemma for the ubv_to_int term n, if it has not already
    /// been sent. Returns true if a lemma was sent.
    fn checkRange(&self, n: &Node) -> bool {
        // the range of int2bv terms is implied by their type
        if n.getKind() != Kind::BITVECTOR_UBV_TO_INT {
            return false;
        }
        if self.d_rangeLemma.contains(n) {
            return false;
        }
        self.d_rangeLemma.insert(n);
        let lem = arith::ubvToIntRange(&TNode::from(n));
        let im = self.d_im.get();
        if let Some(epg) = &self.d_epg {
            let trn = epg.mkTrustNode_step(
                &lem,
                ProofRule::UBV_TO_INT_RANGE,
                &[],
                std::slice::from_ref(n),
                false,
            );
            return im.trustedLemma(&trn, InferenceId::UF_ARITH_BV_CONV_RANGE, None);
        }
        im.lemma(
            &TNode::from(&lem),
            InferenceId::UF_ARITH_BV_CONV_RANGE,
            None,
        )
    }

    /// Check whether the BV conversion term n should be reduced
    fn checkReduction(&self, n: &Node) {
        if self.d_reduced.contains(n) {
            return;
        }
        // check whether it already has the correct value in the model?
        let state = self.d_state.get();
        let val = state
            .getModel()
            .expect("a model at last call effort")
            .getValue(&TNode::from(n));
        let uval = Node::from(&state.getRepresentative(&TNode::from(n)));
        if val == uval {
            // "model-based reduction" strategy, do not reduce things that
            // already have correct model values
            return;
        }
        // eikon: the model-based refinement of --model-based-arith-bv-conv is
        // left out (see the header)

        let mut lem = Node::null();
        let k = n.getKind();
        if k == Kind::BITVECTOR_UBV_TO_INT {
            lem = arith::eliminateBv2Nat(&TNode::from(n));
        } else if k == Kind::INT_TO_BITVECTOR {
            lem = arith::eliminateInt2Bv(&TNode::from(n));
        }
        lem = n.eqNode(&lem);
        self.d_im.get().lemma(
            &TNode::from(&lem),
            InferenceId::UF_ARITH_BV_CONV_REDUCTION,
            None,
        );
        self.d_reduced.insert(n);
    }
}
