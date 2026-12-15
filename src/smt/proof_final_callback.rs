//! Port of src/smt/proof_final_callback.{h,cpp}.
//!
//! The final callback, for statistics and pedantic checking. Tracing is
//! omitted. Safe mode refuses the expert option --check-proof-steps, and
//! cvc5 never sets it, so checking each trusted step with a subsolver is
//! left out (docs/porting.md, "Safe mode decides the scope").
//! --check-proofs-complete is expert too, but safe mode sets it itself when
//! proofs are checked, so the internal error on a step that CPC cannot print
//! is ported.
//!
//! cvc5's ProofChecker::isPedanticFailure writes the failure to a stream;
//! eikon's has no pedantic level to fail (proof/proof_checker), so the
//! stream cvc5 keeps for it (`d_pedanticFailureOut`) is left out.

use std::rc::Rc;

use crate::base::ostream::{endl, ostream, stringstream};
use crate::options::base_options::OutputTag;
use crate::options::proof_options::ProofCheckMode;
use crate::proof::eo::eo_printer::EoPrinter;
use crate::proof::proof_node::Pf;
use crate::proof::proof_node_updater::ProofNodeUpdaterCallback;
use crate::proof::trust_id::{TrustId, getTrustId};
use crate::rewriter::rewrite_db_term_process::IndexedOpFoldNodeConverter;
use crate::rewriter::rewrites::getRewriteRule;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::builtin::proof_checker::BuiltinProofRuleChecker;
use crate::theory::inference_id::{InferenceId, getInferenceId};
use crate::theory::theory_id::{THEORY_BUILTIN, THEORY_LAST, TheoryId};
use crate::util::statistics_stats::{HistogramStat, IntStat};
use crate::{Assert, InternalError, Kind, Node, ProofRewriteRule, ProofRule, stream};

/// Final callback class, for stats and pedantic checking
pub struct ProofFinalCallback {
    base: EnvObj,
    /// Counts number of postprocessed proof nodes for each kind of proof rule
    d_ruleCount: HistogramStat<ProofRule>,
    /// Counts number of proof nodes for each kind of proof rule that cannot
    /// be printed in CPC+Eunoia.
    d_ruleEouCount: HistogramStat<ProofRule>,
    /// Counts number of postprocessed proof nodes of rule INSTANTIATE that
    /// were marked with the given inference id.
    d_instRuleIds: HistogramStat<InferenceId>,
    /// Counts number of postprocessed proof nodes for each kind of DSL proof
    /// rule
    d_dslRuleCount: HistogramStat<ProofRewriteRule>,
    /// Counts number of postprocessed proof nodes for each kind of
    /// THEORY_REWRITE
    d_theoryRewriteRuleCount: HistogramStat<ProofRewriteRule>,
    /// Counts number of proof nodes for each kind of THEORY_REWRITE that
    /// cannot be printed in CPC+Eunoia.
    d_theoryRewriteEouCount: HistogramStat<ProofRewriteRule>,
    /// Counts number of postprocessed proof nodes for each trusted step
    d_trustIds: HistogramStat<TrustId>,
    /// Counts number of theory ids in TRUST_THEORY_REWRITE steps.
    d_trustTheoryRewriteCount: HistogramStat<TheoryId>,
    /// Counts number of theory ids in TRUST / THEORY_LEMMA steps.
    d_trustTheoryLemmaCount: HistogramStat<TheoryId>,
    /// Total number of postprocessed rule applications
    d_totalRuleCount: IntStat,
    /// The minimum pedantic level of any rule encountered
    d_minPedanticLevel: IntStat,
    /// The total number of final proofs
    d_numFinalProofs: IntStat,
    /// Was there a pedantic failure?
    d_pedanticFailure: bool,
    /// Should we check for proof holes? True if statistics are enabled.
    d_checkProofHoles: bool,
}

impl ProofFinalCallback {
    pub fn new(env: &Rc<Env>) -> Self {
        let base = EnvObj::new(env);
        let sr = base.statisticsRegistry();
        let d_minPedanticLevel = sr.registerInt("finalProof::minPedanticLevel", None);
        d_minPedanticLevel.add(10);
        Self {
            d_ruleCount: sr.registerHistogram::<ProofRule>("finalProof::ruleCount", None),
            d_ruleEouCount: sr
                .registerHistogram::<ProofRule>("finalProof::ruleUnhandledEoCount", None),
            d_instRuleIds: sr.registerHistogram::<InferenceId>("finalProof::instRuleId", None),
            d_dslRuleCount: sr
                .registerHistogram::<ProofRewriteRule>("finalProof::dslRuleCount", None),
            d_theoryRewriteRuleCount: sr
                .registerHistogram::<ProofRewriteRule>("finalProof::theoryRewriteRuleCount", None),
            d_theoryRewriteEouCount: sr.registerHistogram::<ProofRewriteRule>(
                "finalProof::theoryRewriteRuleUnhandledEoCount",
                None,
            ),
            d_trustIds: sr.registerHistogram::<TrustId>("finalProof::trustCount", None),
            d_trustTheoryRewriteCount: sr
                .registerHistogram::<TheoryId>("finalProof::trustTheoryRewriteCount", None),
            d_trustTheoryLemmaCount: sr
                .registerHistogram::<TheoryId>("finalProof::trustTheoryLemmaCount", None),
            d_totalRuleCount: sr.registerInt("finalProof::totalRuleCount", None),
            d_minPedanticLevel,
            d_numFinalProofs: sr.registerInt("finalProofs::numFinalProofs", None),
            d_pedanticFailure: false,
            d_checkProofHoles: false,
            base,
        }
    }

    /// Initialize, called once for each new ProofNode to process. This
    /// initializes static information to be used by successive calls to
    /// update.
    pub fn initializeUpdate(&mut self) {
        self.d_pedanticFailure = false;
        self.d_numFinalProofs.inc();
        let opts = self.base.options();
        let opts = opts.borrow();
        self.d_checkProofHoles = opts.base().statisticsInternal || opts.proof().checkProofsComplete;
    }

    /// was pedantic failure
    pub fn wasPedanticFailure(&self, _out: &mut dyn ostream) -> bool {
        self.d_pedanticFailure
    }
}

impl ProofNodeUpdaterCallback for ProofFinalCallback {
    /// Finalize the proof node, which checks assertions and adds to stats.
    fn finalize(&mut self, pn: &Pf) {
        let r = pn.getRule();
        let pnm = self.base.env().getProofNodeManager();
        Assert!(pnm.is_some());
        let pnm = pnm.expect("ProofFinalCallback requires a ProofNodeManager");
        // APPLY_INDEXED_SYMBOLIC should only be used internally during RARE
        // reconstruction
        Assert!(!IndexedOpFoldNodeConverter::hasIndexedSymbolic(
            &(&pn.getResult()).into()
        ));
        let proofCheck = self.base.options().borrow().proof().proofCheck;
        // if not doing eager pedantic checking, fail if below threshold
        if proofCheck != ProofCheckMode::EAGER
            && !self.d_pedanticFailure
            && pnm.getChecker().isPedanticFailure(r)
        {
            self.d_pedanticFailure = true;
        }
        if proofCheck != ProofCheckMode::NONE {
            pnm.ensureChecked(pn);
        }
        let plevel = pnm.getChecker().getPedanticLevel(r);
        if plevel != 0 {
            self.d_minPedanticLevel.minAssign(i64::from(plevel));
        }
        // if not taking statistics, don't bother computing the following
        if self.d_checkProofHoles {
            // record stats for the rule
            self.d_ruleCount.add(r);
            let isHandled = EoPrinter::isHandled(&self.base.options().borrow(), pn);
            if !isHandled {
                self.d_ruleEouCount.add(r);
            }
            self.d_totalRuleCount.inc();
            let mut trustTid = THEORY_BUILTIN;
            let mut trustId = TrustId::NONE;
            let mut dslId = ProofRewriteRule::NONE;
            // if a DSL rewrite, take DSL stat
            if r == ProofRule::DSL_REWRITE || r == ProofRule::THEORY_REWRITE {
                let args = pn.getArguments();
                getRewriteRule(&args[0], &mut dslId);
                Assert!(dslId != ProofRewriteRule::NONE);
                if r == ProofRule::DSL_REWRITE {
                    self.d_dslRuleCount.add(dslId);
                } else {
                    if !isHandled {
                        self.d_theoryRewriteEouCount.add(dslId);
                    }
                    self.d_theoryRewriteRuleCount.add(dslId);
                }
            }
            // take stats on the instantiations in the proof
            else if r == ProofRule::INSTANTIATE {
                let args = pn.getArguments();
                if args.len() > 1
                    && let Some(id) = getInferenceId(&(&args[1]).into())
                {
                    self.d_instRuleIds.add(id);
                }
            } else if r == ProofRule::TRUST {
                let args = pn.getArguments();
                if getTrustId(&args[0], &mut trustId) {
                    self.d_trustIds.add(trustId);
                    if trustId == TrustId::THEORY_LEMMA {
                        if args.len() >= 3 {
                            BuiltinProofRuleChecker::getTheoryId(&(&args[2]).into(), &mut trustTid);
                        }
                        self.d_trustTheoryLemmaCount.add(trustTid);
                    }
                }
            } else if r == ProofRule::TRUST_THEORY_REWRITE {
                let args = pn.getArguments();
                BuiltinProofRuleChecker::getTheoryId(&(&args[1]).into(), &mut trustTid);
                self.d_trustTheoryRewriteCount.add(trustTid);
            }
            // If the rule is not handled, and we are checking for complete
            // proofs
            if !isHandled && self.base.options().borrow().proof().checkProofsComplete {
                // internal error if hardFailure is true
                let mut ss = stringstream::new();
                stream!(&mut ss, "The proof was incomplete");
                if r == ProofRule::TRUST {
                    stream!(&mut ss, " due to a trust step with id ", trustId);
                    if trustId == TrustId::THEORY_LEMMA {
                        stream!(&mut ss, ", from theory ", trustTid);
                    }
                } else if r == ProofRule::TRUST_THEORY_REWRITE {
                    stream!(
                        &mut ss,
                        " due to a trusted theory rewrite from theory ",
                        trustTid
                    );
                } else if r == ProofRule::THEORY_REWRITE {
                    stream!(
                        &mut ss,
                        " due to an unhandled instance of rewrite rule ",
                        dslId
                    );
                } else {
                    stream!(&mut ss, " due to an unhandled instance of proof rule ", r);
                }
                stream!(&mut ss, ".");
                InternalError!("{}", ss.str());
            }
        }

        // cvc5 also checks each trusted step with a subsolver under
        // --check-proof-steps, which safe mode refuses.
        if self.base.isOutputOn(OutputTag::TRUSTED_PROOF_STEPS) {
            let conc = pn.getResult();
            let pc = pnm.getChecker();
            if pc.getPedanticLevel(r) == 0 {
                // no need to check
            } else {
                let premises: Vec<Node> = pn.getChildren().iter().map(|c| c.getResult()).collect();
                let nm = self.base.nodeManager();
                let mut query = conc;
                if !premises.is_empty() {
                    query = nm.mkNode(Kind::IMPLIES, &[nm.mkAnd(&premises), query]);
                }
                // print the trusted step information
                let out = self.base.output(OutputTag::TRUSTED_PROOF_STEPS);
                let out = &mut *out.borrow_mut();
                stream!(out, "(trusted-proof-step ", query, " :rule ", r);
                let mut tid = THEORY_LAST;
                if r == ProofRule::TRUST {
                    let args = pn.getArguments();
                    let mut id = TrustId::NONE;
                    if getTrustId(&args[0], &mut id) {
                        stream!(out, " :trust-id ", id);
                        if id == TrustId::THEORY_LEMMA && args.len() >= 3 {
                            BuiltinProofRuleChecker::getTheoryId(&(&args[2]).into(), &mut tid);
                        }
                    }
                } else if r == ProofRule::TRUST_THEORY_REWRITE {
                    let args = pn.getArguments();
                    BuiltinProofRuleChecker::getTheoryId(&(&args[1]).into(), &mut tid);
                }
                if tid != THEORY_LAST {
                    stream!(out, " :theory ", tid);
                }
                stream!(out, ")", endl);
            }
        }
    }
}
