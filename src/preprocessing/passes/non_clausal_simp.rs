//! Port of src/preprocessing/passes/non_clausal_simp.{h,cpp}.
//!
//! Non-clausal simplification preprocessing pass.
//!
//! Run the nonclausal solver and try to solve all assigned theory literals.
//!
//! eikon: the branch for `--simplification-bcp`, which learns a Boolean
//! equality from a literal that is not an equality, is left out: the option
//! is expert and cvc5 itself only sets it to false, so safe mode never has
//! it on (docs/porting.md, "Safe mode decides the scope"). Proofs are
//! `Option`s, `None` where cvc5 has a null pointer.

use std::rc::Rc;

use crate::context::cdlist::CDList;
use crate::context::context::Context;
use crate::preprocessing::assertion_pipeline::AssertionPipeline;
use crate::preprocessing::preprocessing_pass::{
    PreprocessingPass, PreprocessingPass_data, PreprocessingPassResult,
};
use crate::preprocessing::preprocessing_pass_context::PreprocessingPassContext;
use crate::proof::proof_generator::ProofGenerator;
use crate::proof::trust_node::TrustNode;
use crate::smt::preprocess_proof_generator::PreprocessProofGenerator;
use crate::theory::trust_substitutions::TrustSubstitutionMap;
use crate::util::hash::HashSet;
use crate::util::resource_manager::Resource;
use crate::util::statistics_registry::StatisticsRegistry;
use crate::util::statistics_stats::IntStat;
use crate::{Assert, Kind, Node, TNode};

struct Statistics {
    d_numConstantProps: IntStat,
}

impl Statistics {
    fn new(reg: &StatisticsRegistry) -> Self {
        Self {
            d_numConstantProps: reg.registerInt(
                "preprocessing::passes::NonClausalSimp::NumConstantProps",
                None,
            ),
        }
    }
}

pub struct NonClausalSimp {
    base: PreprocessingPass_data,
    d_statistics: Statistics,
    /// the learned literal preprocess proof generator
    d_llpg: Option<Rc<PreprocessProofGenerator>>,
    /// A context-dependent list of trust substitution maps, which are required
    /// for storing proofs.
    d_tsubsList: CDList<Rc<TrustSubstitutionMap>>,
    /// The context of the trust substitution maps created by applyInternal.
    /// These maps are not modified after the call that creates them, and
    /// their lifetime is determined by d_tsubsList, so they do not need to
    /// depend on the user context. Using this context, which is never pushed
    /// or popped, instead of the user context avoids registering their caches
    /// to be notified on every user pop: d_tsubsList only shrinks on pops
    /// below the level where the maps were added, so in incremental runs the
    /// maps of all calls at the base level would otherwise accumulate and
    /// make each pop linear in their number.
    ///
    /// eikon: declared after d_tsubsList, where cvc5 declares it before, so
    /// that it is dropped after the maps, as cvc5 destroys it
    /// (docs/porting.md, "Order of destruction").
    d_tsubsContext: Rc<Context>,
}

impl NonClausalSimp {
    pub fn new(preprocContext: &Rc<PreprocessingPassContext>) -> Self {
        let base = PreprocessingPass_data::new(preprocContext, "non-clausal-simp");
        let d_statistics = Statistics::new(&base.base.statisticsRegistry());
        let userContext = base.base.userContext();
        let d_llpg = if base.base.options().borrow().smt().produceProofs {
            let pnm = base
                .base
                .env()
                .getProofNodeManager()
                .expect("a proof node manager when proofs are produced");
            Some(Rc::new(PreprocessProofGenerator::new(
                &pnm,
                Some(&userContext),
                Some("NonClausalSimp::llpg"),
            )))
        } else {
            None
        };
        Self {
            base,
            d_statistics,
            d_llpg,
            d_tsubsList: CDList::new(&userContext, None, None),
            d_tsubsContext: Context::new(),
        }
    }

    /// eikon: `d_llpg.get()`, as a proof generator.
    fn llpg(&self) -> Option<Rc<dyn ProofGenerator>> {
        self.d_llpg.clone().map(|g| g as Rc<dyn ProofGenerator>)
    }

    /// Is proof enabled?
    fn isProofEnabled(&self) -> bool {
        self.base.base.options().borrow().smt().produceProofs
    }

    /// Transform learned literal lit. We apply substitutions in subs once and
    /// then apply constant propagations cp to fixed point. Return the
    /// rewritten form of lit.
    ///
    /// If proofs are enabled, then we require that the learned literal
    /// preprocess proof generator (d_llpg) has a proof of lit when this method
    /// is called, and ensure that the return literal also has a proof in
    /// d_llpg.
    fn processLearnedLit(
        &self,
        mut lit: Node,
        subs: Option<&TrustSubstitutionMap>,
        cp: Option<&TrustSubstitutionMap>,
    ) -> Node {
        let rw = self.base.base.env().getRewriter();
        if let Some(subs) = subs {
            let tlit = subs.applyTrusted(&lit, Some(&rw));
            if !tlit.isNull() {
                lit = self.processRewrittenLearnedLit(tlit);
            }
        }
        // apply to fixed point
        if let Some(cp) = cp {
            loop {
                let tlit = cp.applyTrusted(&lit, Some(&rw));
                if tlit.isNull() {
                    break;
                }
                Assert!(lit != tlit.getNode());
                lit = self.processRewrittenLearnedLit(tlit);
                self.d_statistics.d_numConstantProps.add(1);
            }
        }
        lit
    }

    /// Process rewritten learned literal. This is called when we have a
    /// learned literal lit that is rewritten to litr based on the proof
    /// generator contained in trn (if it exists). The trust node trn should be
    /// of kind REWRITE and proving (= lit litr).
    ///
    /// This tracks the proof in the learned literal preprocess proof generator
    /// d_llpg below and returns the rewritten learned literal.
    fn processRewrittenLearnedLit(&self, trn: TrustNode) -> Node {
        if self.isProofEnabled() {
            self.d_llpg
                .as_ref()
                .expect("proofs enabled")
                .notifyTrustedPreprocessed(trn.clone(), None);
        }
        // return the node
        trn.getNode()
    }
}

impl PreprocessingPass for NonClausalSimp {
    fn PreprocessingPass_data(&self) -> &PreprocessingPass_data {
        &self.base
    }

    fn applyInternal(
        &self,
        assertionsToPreprocess: &mut AssertionPipeline,
    ) -> PreprocessingPassResult {
        let preprocContext = self.base.preprocContext();
        preprocContext.spendResource(Resource::PreprocessStep);

        let propagator = preprocContext.getCircuitPropagator();
        propagator.initialize();

        // Assert all the assertions to the propagator
        for i in 0..assertionsToPreprocess.size() {
            Assert!(
                self.base.base.rewrite(&assertionsToPreprocess[i]) == assertionsToPreprocess[i],
                "{}",
                assertionsToPreprocess[i].toString()
            );
            // Don't reprocess substitutions
            if assertionsToPreprocess.isSubstsIndex(i) {
                continue;
            }
            propagator.assertTrue(&assertionsToPreprocess[i]);
        }

        let conf = propagator.propagate();
        if !conf.isNull() {
            // If in conflict, just return false
            assertionsToPreprocess.pushBackTrusted(&conf, None, false);
            return PreprocessingPassResult::CONFLICT;
        }

        // No conflict, go through the literals and solve them
        let env = self.base.base.env();
        let nm = self.base.base.nodeManager();
        let tctx = &self.d_tsubsContext;
        let rw = env.getRewriter();
        let ttls = preprocContext.getTopLevelSubstitutions();
        let top_level_substs = ttls.get();
        // constant propagations
        let constantPropagations =
            TrustSubstitutionMap::new(&env, tctx, Some("NonClausalSimp::cprop"), None, None);
        let cps = constantPropagations.get();
        // new substitutions
        let newSubstitutions =
            TrustSubstitutionMap::new(&env, tctx, Some("NonClausalSimp::newSubs"), None, None);
        let nss = newSubstitutions.get();

        let mut j = 0;
        let learned_literals = propagator.getLearnedLiterals();
        // if proofs are enabled, we will need to track the proofs of learned
        // literals
        if self.isProofEnabled() {
            self.d_tsubsList.push_back(&constantPropagations);
            self.d_tsubsList.push_back(&newSubstitutions);
            let llpg = self.d_llpg.as_ref().expect("proofs enabled");
            let lls = learned_literals.borrow().clone();
            for tll in &lls {
                llpg.notifyNewTrustedAssert(tll, None);
            }
        }
        let size = learned_literals.borrow().len();
        for i in 0..size {
            // Simplify the literal we learned wrt previous substitutions
            let mut learnedLiteral = learned_literals.borrow()[i].getNode();
            Assert!(self.base.base.rewrite(&learnedLiteral) == learnedLiteral);
            Assert!(
                top_level_substs.apply(&learnedLiteral, None) == learnedLiteral,
                "{} after subs is {}",
                learnedLiteral.toString(),
                top_level_substs.apply(&learnedLiteral, None).toString()
            );
            // process the learned literal with substitutions and const
            // propagations
            learnedLiteral = self.processLearnedLit(
                learnedLiteral,
                Some(&newSubstitutions),
                Some(&constantPropagations),
            );
            // It might just simplify to a constant
            if learnedLiteral.isConst() {
                if *learnedLiteral.getConst::<bool>() {
                    // If the learned literal simplifies to true, it's redundant
                    continue;
                } else {
                    // If the learned literal simplifies to false, we're in conflict
                    let n = nm.mkConst(&false);
                    assertionsToPreprocess.push_back(&n, false, self.llpg().as_ref(), None, false);
                    return PreprocessingPassResult::CONFLICT;
                }
            }

            // Solve it with the corresponding theory, possibly adding new
            // substitutions to newSubstitutions
            let tlearnedLiteral = TrustNode::mkTrustLemma(&learnedLiteral, self.llpg().as_ref());
            let solveStatus = preprocContext
                .getTheoryEngine()
                .solve(&tlearnedLiteral, &newSubstitutions);

            if solveStatus {
                // The literal should rewrite to true
                Assert!(
                    self.base
                        .base
                        .rewrite(&nss.apply(&learnedLiteral, None))
                        .isConst()
                );
            } else {
                let mut t = TNode::null();
                let mut c = TNode::null();
                if learnedLiteral.getKind() == Kind::EQUAL
                    && (learnedLiteral[0].isConst() || learnedLiteral[1].isConst())
                {
                    // constant propagation
                    if learnedLiteral[0].isConst() {
                        t = learnedLiteral[1].clone();
                        c = learnedLiteral[0].clone();
                    } else {
                        t = learnedLiteral[0].clone();
                        c = learnedLiteral[1].clone();
                    }
                }
                if !t.isNull() {
                    Assert!(!t.isConst());
                    Assert!(self.base.base.rewrite(&cps.apply(&t, None)) == t);
                    Assert!(top_level_substs.apply(&t, None) == t);
                    Assert!(nss.apply(&t, None) == t);
                    // also add to learned literal
                    let cpg = constantPropagations.addSubstitutionSolved(&t, &c, &tlearnedLiteral);
                    // We need to justify (= t c) as a literal, since it is
                    // reasserted to the assertion pipeline below. We do this
                    // with the proof generator returned by the above call.
                    if self.isProofEnabled() {
                        self.d_llpg
                            .as_ref()
                            .expect("proofs enabled")
                            .notifyNewAssert(&t.eqNode(&c), cpg.as_ref(), None);
                    }
                } else {
                    // Keep the learned literal
                    let ll = learned_literals.borrow()[i].clone();
                    learned_literals.borrow_mut()[j] = ll;
                    j += 1;
                }
                // Its a literal that could not be processed as a substitution
                // or conflict. In this case, we notify the context of the
                // learned literal, which will process it with the learned
                // literal manager.
                preprocContext.notifyLearnedLiteral(&TNode::from(&learnedLiteral));
            }
        }

        #[cfg(feature = "assertions")]
        {
            // NOTE: When debugging this code, consider moving this check
            // inside of the loop over propagator->getLearnedLiterals(). This
            // check has been moved outside because it is costly for certain
            // inputs (see bug 508).
            //
            // Check data structure invariants:
            // 1. for each lhs of top_level_substs, does not appear anywhere in
            // rhs of top_level_substs or anywhere in constantPropagations
            // 2. each lhs of constantPropagations rewrites to itself
            // 3. if l -> r is a constant propagation and l is a subterm of l'
            // with l' -> r' another constant propagation, then l'[l/r] -> r'
            // should be a constant propagation too
            // 4. each lhs of constantPropagations is different from each rhs
            for pos in nss.begin() {
                let first = pos.getKey().clone();
                let second = pos.get().clone();
                Assert!(first.isVar());
                Assert!(top_level_substs.apply(&first, None) == first);
                Assert!(top_level_substs.apply(&second, None) == second);
                let app = nss.apply(&second, None);
                Assert!(nss.apply(&app, None) == app);
            }
            for pos in cps.begin() {
                let first = pos.getKey().clone();
                let second = pos.get().clone();
                Assert!(second.isConst());
                Assert!(self.base.base.rewrite(&first) == first);
                Assert!(cps.apply(&second, None) == second);
            }
        }

        // Resize the learnt
        learned_literals.borrow_mut().truncate(j);

        let mut s: HashSet<Node> = HashSet::default();
        for i in 0..assertionsToPreprocess.size() {
            let mut assertion = assertionsToPreprocess[i].clone();
            let mut assertionNew = newSubstitutions.applyTrusted(&assertion, Some(&rw));
            if !assertionNew.isNull() {
                assertionsToPreprocess.replaceTrusted(i, &assertionNew, None);
                assertion = assertionNew.getNode();
                Assert!(self.base.base.rewrite(&assertion) == assertion);
            }
            loop {
                assertionNew = constantPropagations.applyTrusted(&assertion, Some(&rw));
                if assertionNew.isNull() {
                    break;
                }
                Assert!(assertionNew.getNode() != assertion);
                assertionsToPreprocess.replaceTrusted(i, &assertionNew, None);
                assertion = assertionNew.getNode();
                self.d_statistics.d_numConstantProps.add(1);
            }
            s.insert(assertion);
            if assertionsToPreprocess.isInConflict() {
                return PreprocessingPassResult::CONFLICT;
            }
        }

        // If necessary, add as assertions if needed (when incremental). This
        // is necessary because certain variables cannot truly be eliminated
        // when we are in incremental mode. For example, say our first call to
        // check-sat is a formula F containing variable x. On the second call
        // to check-sat, say we solve a top-level assertion (= x t). Since the
        // solver already has constraints involving x, we must still keep
        // (= x t) as an assertion. However, notice that we do not retract the
        // substitution { x -> t }. This means that all *subsequent* assertions
        // after (= x t) will replace x by t.
        if assertionsToPreprocess.storeSubstsInAsserts() {
            let lhss: Vec<Node> = nss.begin().map(|pos| pos.getKey().clone()).collect();
            for lhs in &lhss {
                // If using incremental, we must check whether this variable
                // has occurred before now. If it has, we must add as an
                // assertion.
                if preprocContext.getSymsInAssertions().contains(lhs) {
                    // if it has, the substitution becomes an assertion
                    let trhs = newSubstitutions.applyTrusted(lhs, Some(&rw));
                    Assert!(!trhs.isNull());
                    // note that trhs.getProven() may not be in rewritten form
                    // (e.g. the rewriter may swap order). This is handled
                    // internally within addSubstitutionNode.
                    assertionsToPreprocess.addSubstitutionNode(
                        &trhs.getProven(),
                        trhs.getGenerator().as_ref(),
                        None,
                    );
                }
            }
        }

        // Learned literals to conjoin. If proofs are enabled, all these are
        // justified by d_llpg.
        let mut learnedLitsToConjoin: Vec<Node> = Vec::new();

        let lls = learned_literals.borrow().clone();
        for ll in &lls {
            let mut learned = ll.getNode();
            Assert!(top_level_substs.apply(&learned, None) == learned);
            // process learned literal
            learned = self.processLearnedLit(
                learned,
                Some(&newSubstitutions),
                Some(&constantPropagations),
            );
            if s.contains(&learned) {
                continue;
            }
            s.insert(learned.clone());
            learnedLitsToConjoin.push(learned);
        }
        learned_literals.borrow_mut().clear();

        let cpsPairs: Vec<(Node, Node)> = cps
            .begin()
            .map(|pos| (pos.getKey().clone(), pos.get().clone()))
            .collect();
        for (first, second) in &cpsPairs {
            let mut cProp = first.eqNode(second);
            Assert!(top_level_substs.apply(&cProp, None) == cProp);
            // process learned literal (substitutions only)
            cProp = self.processLearnedLit(cProp, Some(&newSubstitutions), None);
            if s.contains(&cProp) {
                continue;
            }
            s.insert(cProp.clone());
            learnedLitsToConjoin.push(cProp);
        }

        // Add new substitutions to topLevelSubstitutions
        // Note that we don't have to keep rhs's in full solved form
        // because SubstitutionMap::apply does a fixed-point iteration when
        // substituting
        self.base
            .addSubstitutions(assertionsToPreprocess, &newSubstitutions);

        if !learnedLitsToConjoin.is_empty() {
            let llpg = self.llpg();
            for lit in &learnedLitsToConjoin {
                assertionsToPreprocess.push_back(lit, false, llpg.as_ref(), None, false);
            }
        }

        // Note that typically ttls.apply(assert)==assert here.
        // However, this invariant is invalidated for cases where we use
        // explicit equality assertions for variables solved in incremental
        // mode that already exist in assertions, as described above.

        PreprocessingPassResult::NO_CONFLICT
    }
}
