//! Port of src/smt/proof_post_processor_dsl.{h,cpp}.
//!
//! The module for post-processing proof nodes for DSL rewrite
//! reconstruction. Tracing is omitted, and with it the theory and method of a
//! TRUST_THEORY_REWRITE step, which `update` reads only to trace them.

use std::rc::Rc;

use crate::proof::proof::CDProof;
use crate::proof::proof_ensure_closed::pfgEnsureClosed;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::Pf;
use crate::proof::proof_node_updater::{ProofNodeUpdater, ProofNodeUpdaterCallback};
use crate::proof::trust_id::{TrustId, getTrustId};
use crate::rewriter::basic_rewrite_rcons::TheoryRewriteMode;
use crate::rewriter::rewrite_db::RewriteDb;
use crate::rewriter::rewrite_db_proof_cons::RewriteDbProofCons;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::{Assert, Kind, Node, ProofRule};

/// A class for running RARE proof reconstruction for rewrite rules.
pub struct ProofPostprocessDsl {
    base: EnvObj,
    /// Common constants
    d_true: Node,
    /// The rewrite database proof generator
    d_rdbPc: RewriteDbProofCons,
    /// The default mode for if/when to try theory rewrites
    d_tmode: TheoryRewriteMode,
    /// The current proofs we are traversing
    d_traversing: Vec<Pf>,
}

impl ProofPostprocessDsl {
    pub fn new(env: &Rc<Env>, rdb: &Rc<RewriteDb>) -> Self {
        let base = EnvObj::new(env);
        let d_true = base.nodeManager().mkConst(&true);
        let d_tmode = if base.options().borrow().proof().proofGranularityMode
            == crate::options::proof_options::ProofGranularityMode::DSL_REWRITE_STRICT
        {
            TheoryRewriteMode::RESORT
        } else {
            TheoryRewriteMode::STANDARD
        };
        Self {
            base,
            d_true,
            d_rdbPc: RewriteDbProofCons::new(env, rdb),
            d_tmode,
            d_traversing: Vec::new(),
        }
    }

    /// Run the DSL reconstruction on each proof in pfs. This updates pfs
    /// in-place based on the rewrite rule reconstruction algorithm.
    pub fn reconstruct(&mut self, pfs: &[Pf]) {
        if pfs.is_empty() {
            return;
        }
        // Run an updater for this callback. We do subproof merging, as we may
        // encounter "subgoals" of theory rewrites that are the same. Moreover,
        // since subproof merging is only in scope for a single run of an updater,
        // we tie the proofs in pfs together with an AND_INTRO step, if necessary.
        self.d_traversing.clear();
        let env = self.base.env();
        let pfn = if pfs.len() > 1 {
            let pnm = env
                .getProofNodeManager()
                .expect("DSL reconstruction produces proofs");
            pnm.mkNode(ProofRule::AND_INTRO, pfs, &[], &Node::null())
                .expect("AND_INTRO of the trusted steps")
        } else {
            pfs[0].clone()
        };
        let mut pnu = ProofNodeUpdater::new(&env, self, Some(true), None);
        pnu.process(&pfn);
    }
}

impl ProofNodeUpdaterCallback for ProofPostprocessDsl {
    /// Should proof pn be updated?
    fn shouldUpdate(&mut self, pn: &Pf, _fa: &[Node], continueUpdate: &mut bool) -> bool {
        let id = pn.getRule();
        *continueUpdate = true;
        // we should update if we
        // - Have rule TRUST or TRUST_THEORY_REWRITE,
        // - We have no premises
        // - We are not already recursively expanding >= 3 steps of the above form.
        // We check for the third criteria by tracking a d_traversing vector.
        if (id == ProofRule::TRUST || id == ProofRule::TRUST_THEORY_REWRITE)
            && pn.getChildren().is_empty()
            && self.d_traversing.len() < 3
        {
            // note that we may be pushing pn more than once, if it is updated from a
            // trust step to another trust step.
            self.d_traversing.push(pn.clone());
            return true;
        }
        false
    }

    /// Update the proof rule application.
    fn update(
        &mut self,
        res: &Node,
        id: ProofRule,
        children: &[Node],
        args: &[Node],
        cdp: &Rc<CDProof>,
        continueUpdate: &mut bool,
    ) -> bool {
        *continueUpdate = false;
        Assert!(id == ProofRule::TRUST || id == ProofRule::TRUST_THEORY_REWRITE);
        Assert!(children.is_empty());
        Assert!(!res.isNull());
        let mut res = res.clone();
        let mut reqTrueElim = false;
        // if not an equality, make (= res true).
        if res.getKind() != Kind::EQUAL {
            res = res.eqNode(&self.d_true);
            reqTrueElim = true;
        }
        let mut tm = self.d_tmode;
        // eikon: cvc5 reads the theory and method of a TRUST_THEORY_REWRITE
        // step here, only to trace them.
        if id == ProofRule::TRUST {
            let mut trid = TrustId::NONE;
            getTrustId(&args[0], &mut trid);
            if trid == TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE {
                // If we are MACRO_THEORY_REWRITE_RCONS_SIMPLE, we do not use
                // theory rewrites. This policy ensures that macro theory rewrites are
                // disabled on rewrites which we use for their own reconstruction.
                tm = TheoryRewriteMode::NEVER;
            }
        }
        let (recLimit, stepLimit) = {
            let opts = self.base.options();
            let opts = opts.borrow();
            (
                opts.proof().proofRewriteRconsRecLimit as i64,
                opts.proof().proofRewriteRconsStepLimit as i64,
            )
        };
        // Attempt to reconstruct the proof of the equality into cdp using the
        // rewrite database proof reconstructor.
        // We record the subgoals in d_subgoals.
        if self.d_rdbPc.prove(
            cdp,
            &Node::from(&res[0]),
            &Node::from(&res[1]),
            recLimit,
            stepLimit,
            tm,
        ) {
            // we will update this again, in case the elaboration introduced
            // new trust steps
            *continueUpdate = true;
            // If we made (= res true) above, conclude the original res.
            if reqTrueElim {
                cdp.addStep(
                    &Node::from(&res[0]),
                    ProofRule::TRUE_ELIM,
                    std::slice::from_ref(&res),
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                res = Node::from(&res[0]);
            }
            pfgEnsureClosed(
                &self.base.options().borrow(),
                &res,
                Some(&**cdp as &dyn ProofGenerator),
                "check-dsl",
                "check dsl",
                true,
            );
            // if successful, we update the proof
            return true;
        }
        // clean up traversing, since we are setting continueUpdate to false
        Assert!(!self.d_traversing.is_empty());
        self.d_traversing.pop();
        // otherwise no update
        false
    }

    /// Finalize this proof node
    fn finalize(&mut self, pn: &Pf) {
        // clean up d_traversing at post-traversal
        // note we may have pushed multiple copies of pn consecutively if a proof
        // was updated to another trust step.
        while self
            .d_traversing
            .last()
            .is_some_and(|back| Rc::ptr_eq(back, pn))
        {
            self.d_traversing.pop();
        }
    }
}
