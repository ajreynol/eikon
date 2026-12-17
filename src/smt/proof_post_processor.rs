//! Port of src/smt/proof_post_processor.{h,cpp}.
//!
//! The module for processing proof nodes: connecting proofs of
//! preprocessing, and expanding macro ProofRule applications. Tracing is
//! omitted.
//!
//! cvc5's `ProofPostprocess` owns its callback and a `ProofNodeUpdater` that
//! refers to it. eikon's updater borrows the callback mutably for as long as
//! it lives, so `ProofPostprocess` keeps what the updater is made with (the
//! merging option and the free assumptions) and makes it in `process`, as
//! `prop::ProofPostprocess` does.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::{Rc, Weak};

use crate::expr::node::{Node, TNode};
use crate::expr::skolem_manager::SkolemManager;
use crate::proof::conv_proof_generator::{TConvCachePolicy, TConvPolicy, TConvProofGenerator};
use crate::proof::method_id::{MethodId, getMethodId, mkMethodId};
use crate::proof::proof::CDProof;
use crate::proof::proof_checker::ProofChecker;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::Pf;
use crate::proof::proof_node_algorithm::getSubproofRules;
use crate::proof::proof_node_converter::ProofNodeConverter;
use crate::proof::proof_node_updater::{ProofNodeUpdater, ProofNodeUpdaterCallback};
use crate::proof::resolution_proofs_util::{eliminateCrowdingLits, isSingletonClause};
use crate::proof::subtype_elim_proof_converter::SubtypeElimConverterCallback;
use crate::proof::theory_proof_step_buffer::TheoryProofStepBuffer;
use crate::proof::trust_id::TrustId;
use crate::rewriter::rewrite_db::RewriteDb;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::proof_post_processor_dsl::ProofPostprocessDsl;
use crate::smt::witness_form::{WitnessFormGenerator, WitnessReq};
use crate::theory::arith::arith_proof_utilities::expandMacroSumUb;
use crate::theory::builtin::proof_checker::BuiltinProofRuleChecker;
use crate::theory::bv::bitblast::proof_bitblaster::BBProof;
use crate::theory::inference_id::InferenceId;
use crate::theory::strings::infer_proof_cons::InferProofCons;
use crate::util::hash::HashSet;
use crate::util::statistics_stats::HistogramStat;
use crate::{AlwaysAssert, Assert, DebugUnhandled, Kind, ProofRule, Rational};

/// A callback class used by SolverEngine for post-processing proof nodes by
/// connecting proofs of preprocessing, and expanding macro ProofRule
/// applications.
///
/// cvc5's `d_wfAssumptions`, which `initializeUpdate` clears and nothing
/// else uses, is left out (docs/cvc5-changes.md, "Code that nothing
/// reaches").
pub struct ProofPostprocessCallback {
    base: EnvObj,
    /// Common constants
    d_true: Node,
    /// The proof checker we are using
    d_pc: Weak<ProofChecker>,
    /// The preprocessing proof generator
    d_pppg: Option<Weak<dyn ProofGenerator>>,
    /// The witness form proof generator
    d_wfpm: WitnessFormGenerator,
    /// Kinds of proof rules we are eliminating
    d_elimRules: HashSet<ProofRule>,
    /// Counts number of proof nodes for each rule that were expanded in macro
    /// elimination by this class.
    d_macroExpand: HistogramStat<ProofRule>,
    /// Whether we post-process assumptions in scope.
    d_updateScopedAssumptions: bool,
    //---------------------------------reset at the begining of each update
    /// Mapping assumptions to their proof from preprocessing
    d_assumpToProof: BTreeMap<Node, Option<Pf>>,
    //---------------------------------end reset at the begining of each update
}

impl ProofPostprocessCallback {
    pub fn new(env: &Rc<Env>, updateScopedAssumptions: bool) -> Self {
        let base = EnvObj::new(env);
        let d_macroExpand = base
            .statisticsRegistry()
            .registerHistogram::<ProofRule>("ProofPostprocessCallback::macroExpandCount", None);
        let d_true = base.nodeManager().mkConst(&true);
        Self {
            base,
            d_true,
            d_pc: Weak::new(),
            d_pppg: None,
            d_wfpm: WitnessFormGenerator::new(env),
            d_elimRules: HashSet::default(),
            d_macroExpand,
            d_updateScopedAssumptions: updateScopedAssumptions,
            d_assumpToProof: BTreeMap::new(),
        }
    }

    /// Initialize, called once for each new ProofNode to process. This
    /// initializes static information to be used by successive calls to
    /// update.
    ///
    /// @param pppg The proof generator that has proofs of preprocessed
    /// assertions (derived from input assertions).
    pub fn initializeUpdate(&mut self, pppg: Option<&Rc<dyn ProofGenerator>>) {
        self.d_pppg = pppg.map(Rc::downgrade);
        self.d_assumpToProof.clear();
        self.d_pc = Rc::downgrade(&self.proofNodeManager().getChecker());
    }

    /// Set eliminate rule, which adds rule to the list of rules we will
    /// eliminate during update. This adds rule to d_elimRules. Supported
    /// rules for elimination include MACRO_*, SUBS and REWRITE. Otherwise,
    /// this method has no effect.
    pub fn setEliminateRule(&mut self, rule: ProofRule) {
        self.d_elimRules.insert(rule);
    }

    /// Update the proof rule application, called during expand macros when
    /// we wish to apply the update method. This method has the same behavior
    /// as update apart from ignoring the continueUpdate flag.
    fn updateInternal(
        &mut self,
        res: &Node,
        id: ProofRule,
        children: &[Node],
        args: &[Node],
        cdp: &Rc<CDProof>,
    ) -> bool {
        let mut continueUpdate = true;
        self.update(res, id, children, args, cdp, &mut continueUpdate)
    }

    /// Return true if id is a proof rule that we should expand
    fn shouldExpand(&self, id: ProofRule) -> bool {
        self.d_elimRules.contains(&id)
    }

    /// Expand rules in the given application, add the expanded proof to cdp.
    /// The set of rules we expand is configured by calls to setEliminateRule
    /// above. This method calls update to perform possible post-processing
    /// in the rules it introduces as a result of the expansion.
    ///
    /// @param id The rule of the application
    /// @param children The children of the application
    /// @param args The arguments of the application
    /// @param cdp The proof to add to
    /// @param res The conclusion of the application, or null (the default)
    /// @return The conclusion of the rule, or null if this rule is not
    /// eliminated.
    fn expandMacros(
        &mut self,
        id: ProofRule,
        children: &[Node],
        args: &[Node],
        cdp: &Rc<CDProof>,
        res: Option<&Node>,
    ) -> Node {
        let null = Node::null();
        let res = res.unwrap_or(&null);
        if !self.shouldExpand(id) {
            // not eliminated
            return Node::null();
        }
        self.d_macroExpand.add(id);
        let env = self.base.env();
        let nm = self.base.nodeManager();
        if id == ProofRule::TRUST {
            // cvc5 reads the trust id of args[0] here into a local it never
            // uses.
            //
            // maybe we can show it rewrites to true based on rewriting
            // modulo original forms (MACRO_SR_PRED_INTRO).
            let psb = TheoryProofStepBuffer::new(Some(&self.pc()), None, None);
            if psb.applyPredIntro(
                res,
                &[],
                Some(MethodId::SB_DEFAULT),
                Some(MethodId::SBA_SEQUENTIAL),
                None,
                None,
            ) {
                cdp.addSteps(&psb, false, CDPOverwrite::ASSUME_ONLY);
                return res.clone();
            }
            return Node::null();
        }
        // macro elimination
        if id == ProofRule::MACRO_SR_EQ_INTRO {
            // (TRANS
            //   (SUBS <children> :args args[0:1])
            //   (REWRITE :args <t.substitute(x1,t1). ... .substitute(xn,tn)> args[2]))
            let mut tchildren = Vec::new();
            let t = args[0].clone();
            let ts;
            if !children.is_empty() {
                let mut sargs = vec![t.clone()];
                let mut ids = MethodId::SB_DEFAULT;
                if args.len() >= 2
                    && let Some(m) = getMethodId(&TNode::from(&args[1]))
                {
                    ids = m;
                    sargs.push(args[1].clone());
                }
                let mut ida = MethodId::SBA_SEQUENTIAL;
                if args.len() >= 3
                    && let Some(m) = getMethodId(&TNode::from(&args[2]))
                {
                    ida = m;
                    sargs.push(args[2].clone());
                }
                ts = BuiltinProofRuleChecker::applySubstitution(&t, children, Some(ids), Some(ida));
                if ts != t {
                    let eq = t.eqNode(&ts);
                    // apply SUBS proof rule if necessary
                    if !self.updateInternal(&eq, ProofRule::SUBS, children, &sargs, cdp) {
                        // if we specified that we did not want to eliminate, add as step
                        cdp.addStep(
                            &eq,
                            ProofRule::SUBS,
                            children,
                            &sargs,
                            false,
                            CDPOverwrite::ASSUME_ONLY,
                        );
                    }
                    tchildren.push(eq);
                }
            } else {
                // no substitute
                ts = t.clone();
            }
            let mut rargs = vec![ts.clone()];
            let mut idr = MethodId::RW_REWRITE;
            if args.len() >= 4
                && let Some(m) = getMethodId(&TNode::from(&args[3]))
            {
                idr = m;
                rargs.push(args[3].clone());
            }
            let mut tr = env.rewriteViaMethod(&TNode::from(&ts), idr);
            if ts != tr {
                let eq = ts.eqNode(&tr);
                // apply REWRITE proof rule
                if !self.updateInternal(&eq, ProofRule::MACRO_REWRITE, &[], &rargs, cdp) {
                    // if not elimianted, add as step
                    cdp.addStep(
                        &eq,
                        ProofRule::MACRO_REWRITE,
                        &[],
                        &rargs,
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                }
                tchildren.push(eq);
            }
            if !res.isNull() && res.getKind() == Kind::EQUAL && res[0] == t && res[1] != tr {
                // The step was recorded with an expected conclusion, which is
                // not required to coincide with the result of applying the
                // substitution and rewriting here. For example,
                // TrustSubstitutionMap computes its conclusion based on
                // substitutions whose ranges were rewritten beforehand, and
                // the rewriter is not guaranteed to give the same normal form
                // in both cases. We justify the remaining equality with a
                // trusted step, which the DSL proof reconstruction may fill in
                // later. Otherwise, the expected conclusion would be unproven
                // here.
                let res1 = Node::from(&res[1]);
                let eq = tr.eqNode(&res1);
                cdp.addTrustedStep(
                    &eq,
                    TrustId::MACRO_SR_EQ_INTRO_MISMATCH,
                    &[],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                tchildren.push(eq);
                tr = res1;
            }
            if t == tr {
                // typically not necessary, but done to be robust
                cdp.addStep(
                    &t.eqNode(&tr),
                    ProofRule::REFL,
                    &[],
                    std::slice::from_ref(&t),
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                return t.eqNode(&tr);
            }
            // must add TRANS if two step
            return Self::addProofForTrans(&tchildren, cdp);
        } else if id == ProofRule::MACRO_SR_PRED_INTRO {
            let mut tchildren = Vec::new();
            let sargs = args.to_vec();
            let mut idr = MethodId::RW_REWRITE;
            if args.len() >= 4
                && let Some(m) = getMethodId(&TNode::from(&args[3]))
            {
                idr = m;
            }
            // take into account witness form, if necessary
            let reqw = self.d_wfpm.requiresWitnessFormIntro(&args[0], idr);
            // (TRUE_ELIM
            // (TRANS
            //    (MACRO_SR_EQ_INTRO <children> :args (t args[1:]))
            //    ... proof of apply_SR(t) = toWitness(apply_SR(t)) ...
            //    (MACRO_SR_EQ_INTRO {} {toWitness(apply_SR(t))})
            // ))
            // Notice this is an optimized, one sided version of the expansion
            // of MACRO_SR_PRED_TRANSFORM below.
            // We call the expandMacros method on MACRO_SR_EQ_INTRO, where
            // notice that this rule application is immediately expanded in the
            // recursive call and not added to the proof.
            let conc = self.addExpandStep(ProofRule::MACRO_SR_EQ_INTRO, children, &sargs, cdp);
            Assert!(!conc.isNull());
            Assert!(conc.getKind() == Kind::EQUAL);
            Assert!(conc[0] == args[0]);
            Self::addToTransChildren(&conc, &mut tchildren, None);
            let mut wc = Node::from(&conc[1]);
            if reqw == WitnessReq::WITNESS || reqw == WitnessReq::WITNESS_AND_REWRITE {
                let weq = self.addProofForWitnessForm(&Node::from(&conc[1]), cdp);
                // note this may be reflexive
                Self::addToTransChildren(&weq, &mut tchildren, None);
                wc = Node::from(&weq[1]);
            }
            if reqw == WitnessReq::REWRITE || reqw == WitnessReq::WITNESS_AND_REWRITE {
                // toWitness(apply_SR(t)) = apply_SR(toWitness(apply_SR(t)))
                // rewrite again, don't need substitution. Also we always use
                // the default rewriter, due to the definition of
                // MACRO_SR_PRED_INTRO.
                let weqr = self.addExpandStep(ProofRule::MACRO_SR_EQ_INTRO, &[], &[wc], cdp);
                Self::addToTransChildren(&weqr, &mut tchildren, None);
            }
            if tchildren.is_empty() {
                // if trivial corner case, go back and add conc (which must be
                // reflexive, since we already tried to add it via
                // addToTransChildren).
                tchildren.push(conc);
            }
            // apply transitivity if necessary
            let eq = Self::addProofForTrans(&tchildren, cdp);
            Assert!(!eq.isNull());
            Assert!(eq.getKind() == Kind::EQUAL);
            Assert!(eq[0] == args[0]);
            Assert!(eq[1] == self.d_true);

            let eq0 = Node::from(&eq[0]);
            cdp.addStep(
                &eq0,
                ProofRule::TRUE_ELIM,
                &[eq],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            return eq0;
        } else if id == ProofRule::MACRO_SR_PRED_ELIM {
            // (EQ_RESOLVE
            //   children[0]
            //   (MACRO_SR_EQ_INTRO children[1:] :args children[0] ++ args))
            let schildren = &children[1..];
            let mut srargs = vec![children[0].clone()];
            srargs.extend_from_slice(args);
            let conc = self.addExpandStep(ProofRule::MACRO_SR_EQ_INTRO, schildren, &srargs, cdp);
            Assert!(!conc.isNull());
            Assert!(conc.getKind() == Kind::EQUAL);
            Assert!(conc[0] == children[0]);
            // apply equality resolve
            let conc1 = Node::from(&conc[1]);
            cdp.addStep(
                &conc1,
                ProofRule::EQ_RESOLVE,
                &[children[0].clone(), conc],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            return conc1;
        } else if id == ProofRule::MACRO_SR_PRED_TRANSFORM {
            // (EQ_RESOLVE
            //   children[0]
            //   (TRANS
            //      (MACRO_SR_EQ_INTRO children[1:] :args (children[0] args[1:]))
            //      ... proof of c = wc
            //      (MACRO_SR_EQ_INTRO {} wc)
            //      (SYMM
            //        (MACRO_SR_EQ_INTRO children[1:] :args <args>)
            //        ... proof of a = wa
            //        (MACRO_SR_EQ_INTRO {} wa))))
            // where
            // wa = toWitness(apply_SR(args[0])) and
            // wc = toWitness(apply_SR(children[0])).
            if CDProof::isSame(&TNode::from(&children[0]), &TNode::from(&args[0])) {
                // nothing to do
                return children[0].clone();
            }
            let mut tchildren = Vec::new();
            let schildren = &children[1..];
            let mut sargs = args.to_vec();
            // first, compute if we need
            let mut idr = MethodId::RW_REWRITE;
            if args.len() >= 4
                && let Some(m) = getMethodId(&TNode::from(&args[3]))
            {
                idr = m;
            }
            let reqw = self
                .d_wfpm
                .requiresWitnessFormTransform(&children[0], &args[0], idr);
            // convert both sides, in three steps, take symmetry of second chain
            for r in 0..2 {
                let mut tchildrenr = Vec::new();
                // first rewrite children[0], then args[0]
                sargs[0] = if r == 0 {
                    children[0].clone()
                } else {
                    args[0].clone()
                };
                // t = apply_SR(t)
                let eq =
                    self.expandMacros(ProofRule::MACRO_SR_EQ_INTRO, schildren, &sargs, cdp, None);
                Assert!(!eq.isNull() && eq.getKind() == Kind::EQUAL && eq[0] == sargs[0]);
                Self::addToTransChildren(&eq, &mut tchildrenr, None);
                // apply_SR(t) = toWitness(apply_SR(t))
                let mut wc = Node::from(&eq[1]);
                if reqw == WitnessReq::WITNESS || reqw == WitnessReq::WITNESS_AND_REWRITE {
                    let weq = self.addProofForWitnessForm(&Node::from(&eq[1]), cdp);
                    // note this may be reflexive
                    Self::addToTransChildren(&weq, &mut tchildrenr, None);
                    wc = Node::from(&weq[1]);
                }
                if reqw == WitnessReq::REWRITE || reqw == WitnessReq::WITNESS_AND_REWRITE {
                    // toWitness(apply_SR(t)) = apply_SR(toWitness(apply_SR(t)))
                    // rewrite again, don't need substitution. Also, we always
                    // use the default rewriter, due to the definition of
                    // MACRO_SR_PRED_TRANSFORM.
                    let weqr = self.addExpandStep(ProofRule::MACRO_SR_EQ_INTRO, &[], &[wc], cdp);
                    Self::addToTransChildren(&weqr, &mut tchildrenr, None);
                }
                // add to overall chain
                if r == 0 {
                    // add the current chain to the overall chain
                    tchildren.extend(tchildrenr);
                } else {
                    // add the current chain to cdp
                    let eqr = Self::addProofForTrans(&tchildrenr, cdp);
                    if !eqr.isNull() {
                        // take symmetry of above and add it to the overall chain
                        Self::addToTransChildren(&eqr, &mut tchildren, Some(true));
                    }
                }
            }
            // apply transitivity if necessary
            let eq = Self::addProofForTrans(&tchildren, cdp);
            if eq.isNull() || eq[1] != args[0] {
                DebugUnhandled!("Failed proof for MACRO_SR_PRED_TRANSFORM");
                return Node::null();
            }
            cdp.addStep(
                &Node::from(&eq[1]),
                ProofRule::EQ_RESOLVE,
                &[children[0].clone(), eq],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            return args[0].clone();
        } else if id == ProofRule::CHAIN_M_RESOLUTION {
            let pnm = self.proofNodeManager();
            // first generate the naive chain_resolution
            Assert!(args.len() == 3);
            Assert!(args[2].getNumChildren() == args[1].getNumChildren());
            Assert!(args[1].getNumChildren() == children.len() - 1);
            let chainResArgs = &args[1..];
            let mut chainConclusion = self.pc().checkDebug(
                ProofRule::CHAIN_RESOLUTION,
                children,
                chainResArgs,
                &Node::null(),
            );
            // There are n cases:
            // - if the conclusion is the same, just replace
            // - if they have the same literals but in different quantity, add a
            //   FACTORING step
            // - if the order is not the same, add a REORDERING step
            // - if there are literals in chainConclusion that are not in the
            //   original conclusion, we need to transform the
            //   CHAIN_M_RESOLUTION into a series of CHAIN_RESOLUTION +
            //   FACTORING steps, so that we explicitly eliminate all these
            //   "crowding" literals. We do this via FACTORING so we avoid
            //   adding an exponential number of premises, which would happen
            //   if we just repeated in the premises the clauses needed for
            //   eliminating crowding literals, which could themselves add
            //   crowding literals.
            if chainConclusion == args[0] {
                cdp.addStep(
                    &chainConclusion,
                    ProofRule::CHAIN_RESOLUTION,
                    children,
                    chainResArgs,
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                return chainConclusion;
            }
            // If we got here, then chainConclusion is NECESSARILY an OR node
            Assert!(chainConclusion.getKind() == Kind::OR);
            // get the literals in the chain conclusion
            let mut chainConclusionLits: Vec<Node> =
                chainConclusion.begin().map(Node::from).collect();
            let chainConclusionLitsSet: BTreeSet<Node> =
                chainConclusionLits.iter().cloned().collect();
            let mut conclusionLits: Vec<Node> = Vec::new();
            // is args[0] a singleton clause? Yes if it's not an OR node. One
            // might also think that it is a singleton if args[0] occurs in
            // chainConclusionLitsSet. However it's not possible to know this
            // only looking at the sets. For example with
            //
            //  args[0]                : (or b c)
            //  chairConclusionLitsSet : {b, c, (or b c)}
            //
            // we have that if args[0] occurs in the set but as a crowding
            // literal, then args[0] is *not* a singleton clause. But if b and
            // c were crowding literals, then args[0] would be a singleton
            // clause. Since our intention is to determine who are the
            // crowding literals exactly based on whether args[0] is a
            // singleton or not, we must determine in another way whether
            // args[0] is a singleton.
            //
            // Thus we rely on the standard utility to determine if args[0] is
            // singleton based on the premises and arguments of the resolution
            let mut chainResArgsOrig = Vec::new();
            // the proof utilities below expect to interleave literals and
            // polarities
            for i in 0..args[1].getNumChildren() {
                chainResArgsOrig.push(Node::from(&args[1][i]));
                chainResArgsOrig.push(Node::from(&args[2][i]));
            }
            if isSingletonClause(&TNode::from(&args[0]), children, &chainResArgsOrig) {
                conclusionLits.push(args[0].clone());
            } else {
                Assert!(args[0].getKind() == Kind::OR);
                conclusionLits.extend(args[0].begin().map(Node::from));
            }
            let conclusionLitsSet: BTreeSet<Node> = conclusionLits.iter().cloned().collect();
            // If the sets are different, there are "crowding" literals, i.e.
            // literals that were removed by implicit multi-usage of premises
            // in the resolution chain.
            if chainConclusionLitsSet != conclusionLitsSet {
                chainResArgsOrig.insert(0, args[0].clone());
                let optResReconSize = self.base.options().borrow().proof().optResReconSize;
                chainConclusion = eliminateCrowdingLits(
                    &nm,
                    optResReconSize,
                    &chainConclusionLits,
                    &conclusionLits,
                    children,
                    &chainResArgsOrig,
                    cdp,
                    &pnm,
                );
                // update vector of lits. Note that the set is no longer used,
                // so we don't need to update it
                //
                // We need again to check whether chainConclusion is a
                // singleton clause. As above, it's a singleton if it's in the
                // original chainConclusionLitsSet.
                chainConclusionLits.clear();
                if chainConclusionLitsSet.contains(&chainConclusion) {
                    chainConclusionLits.push(chainConclusion.clone());
                } else {
                    Assert!(chainConclusion.getKind() == Kind::OR);
                    chainConclusionLits.extend(chainConclusion.begin().map(Node::from));
                }
            } else {
                cdp.addStep(
                    &chainConclusion,
                    ProofRule::CHAIN_RESOLUTION,
                    children,
                    chainResArgs,
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            }
            // Placeholder for running conclusion
            let mut n = chainConclusion;
            // factoring
            if chainConclusionLits.len() != conclusionLits.len() {
                // We build it rather than taking conclusionLits because the
                // order may be different
                let mut factoredLits: Vec<Node> = Vec::new();
                let mut clauseSet: HashSet<Node> = HashSet::default();
                // As cvc5 does, this tests the literals of the clause and takes
                // the children of n, which are the same unless the clause is a
                // single literal.
                for (i, chainConclusionLit) in chainConclusionLits.iter().enumerate() {
                    if clauseSet.contains(chainConclusionLit) {
                        continue;
                    }
                    factoredLits.push(Node::from(&n[i]));
                    clauseSet.insert(Node::from(&n[i]));
                }
                let factored = match factoredLits.len() {
                    0 => nm.mkConst(&false),
                    1 => factoredLits[0].clone(),
                    _ => nm.mkNode(Kind::OR, &factoredLits),
                };
                cdp.addStep(
                    &factored,
                    ProofRule::FACTORING,
                    std::slice::from_ref(&n),
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                n = factored;
            }
            // either same node or n as a clause
            Assert!(n == args[0] || n.getKind() == Kind::OR);
            // reordering
            if n != args[0] {
                cdp.addStep(
                    &args[0],
                    ProofRule::REORDERING,
                    &[n],
                    std::slice::from_ref(&args[0]),
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            }
            return args[0].clone();
        } else if id == ProofRule::SUBS {
            // Notice that a naive way to reconstruct SUBS is to do a term
            // conversion proof for each substitution.
            // The proof of f(a) * { a -> g(b) } * { b -> c } = f(g(c)) is:
            //   TRANS( CONG{f}( a=g(b) ), CONG{f}( CONG{g}( b=c ) ) )
            // Notice that more optimal proofs are possible that do a single
            // traversal over t. This is done by applying later substitutions
            // to the range of previous substitutions, until a final
            // simultaneous substitution is applied to t.  For instance, in the
            // above example, we first prove:
            //   CONG{g}( b = c )
            // by applying the second substitution { b -> c } to the range of
            // the first, giving us a proof of g(b)=g(c). We then construct the
            // updated proof by tranitivity:
            //   TRANS( a=g(b), CONG{g}( b=c ) )
            // We then apply the substitution { a -> g(c), b -> c } to f(a), to
            // obtain:
            //   CONG{f}( TRANS( a=g(b), CONG{g}( b=c ) ) )
            // which notice is more compact than the proof above.
            let t = args[0].clone();
            // get the kind of substitution
            let mut ids = MethodId::SB_DEFAULT;
            if args.len() >= 2
                && let Some(m) = getMethodId(&TNode::from(&args[1]))
            {
                ids = m;
            }
            let mut ida = MethodId::SBA_SEQUENTIAL;
            if args.len() >= 3
                && let Some(m) = getMethodId(&TNode::from(&args[2]))
            {
                ida = m;
            }
            let pnm = self.proofNodeManager();
            let mut vsList: Vec<TNode> = Vec::new();
            let mut ssList: Vec<TNode> = Vec::new();
            let mut fromList: Vec<TNode> = Vec::new();
            // eikon: the generator of each substitution. cvc5 keeps a
            // pointer, which is cdp itself (None here) or a proof it owns in
            // pfs. cdp is lent and not in an Rc, so where it is the generator,
            // the term conversions below are given a local CDProof with the
            // proofs they will ask cdp for, made just before they are asked
            // (docs/porting.md, "Lazy proof generators").
            let mut pgs: Vec<Option<Rc<CDProof>>> = Vec::new();
            // first, compute the entire substitution
            for child in children {
                // get the substitution
                BuiltinProofRuleChecker::getSubstitutionFor(
                    child,
                    &mut vsList,
                    &mut ssList,
                    &mut fromList,
                    Some(ids),
                );
                // ensure proofs for each formula in fromList
                if child.getKind() == Kind::AND && ids == MethodId::SB_DEFAULT {
                    for j in 0..child.getNumChildren() {
                        let nodej = nm.mkConstInt(&Rational::from(j as u64));
                        cdp.addStep(
                            &Node::from(&child[j]),
                            ProofRule::AND_ELIM,
                            std::slice::from_ref(child),
                            &[nodej],
                            false,
                            CDPOverwrite::ASSUME_ONLY,
                        );
                    }
                }
            }
            let mut vvec: Vec<Node> = Vec::new();
            let mut svec: Vec<Node> = Vec::new();
            for i in 0..vsList.len() {
                // Note we process in forward order, since later substitution
                // should be applied to earlier ones, and the last child of a
                // SUBS is processed first.
                let var = Node::from(&vsList[i]);
                let subs = Node::from(&ssList[i]);
                let childFrom = Node::from(&fromList[i]);
                // apply the current substitution to the range
                if !vvec.is_empty() && ida == MethodId::SBA_SEQUENTIAL {
                    let ss = subs.substitute_iter(&vvec, &svec, None);
                    if ss != subs {
                        // make the proof for the tranitivity step
                        let pf = Rc::new(CDProof::new(&pnm, None, "CDProof", false));
                        // prove the updated substitution
                        let tcg = TConvProofGenerator::new(
                            &env,
                            None,
                            Some(TConvPolicy::ONCE),
                            Some(TConvCachePolicy::NEVER),
                            Some("nested_SUBS_TConvProofGenerator"),
                            None,
                            Some(true),
                        );
                        // add previous rewrite steps
                        let lent = Self::lentSteps(&pnm, &vvec, &svec, &pgs, cdp);
                        for j in 0..vvec.len() {
                            // substitutions are pre-rewrites
                            let pg: Rc<dyn ProofGenerator> = pgs[j]
                                .clone()
                                .map(|pg| pg as Rc<dyn ProofGenerator>)
                                .unwrap_or_else(|| lent.clone());
                            tcg.addRewriteStep(
                                &vvec[j],
                                &svec[j],
                                Some(&pg),
                                Some(true),
                                None,
                                None,
                                None,
                            );
                        }
                        // get the proof for the update to the current substitution
                        let seqss = subs.eqNode(&ss);
                        let pfn = tcg.getProofFor(&seqss);
                        Assert!(pfn.is_some());
                        // add the proof
                        pf.addProof(
                            &pfn.expect("a proof of the updated substitution"),
                            CDPOverwrite::ASSUME_ONLY,
                            false,
                        );
                        // get proof for childFrom from cdp
                        let pfn = cdp.getProofFor(&childFrom);
                        pf.addProof(&pfn, CDPOverwrite::ASSUME_ONLY, false);
                        // ensure we have a proof of var = subs
                        let veqs = Self::addProofForSubsStep(&var, &subs, &childFrom, &pf);
                        // transitivity
                        pf.addStep(
                            &var.eqNode(&ss),
                            ProofRule::TRANS,
                            &[veqs, seqss],
                            &[],
                            false,
                            CDPOverwrite::ASSUME_ONLY,
                        );
                        // add to the substitution
                        vvec.push(var);
                        svec.push(ss);
                        pgs.push(Some(pf));
                        continue;
                    }
                }
                // Just use equality from CDProof, but ensure we have a proof
                // in cdp. This may involve a TRUE_INTRO/FALSE_INTRO if the
                // substitution step uses the assumption childFrom as a Boolean
                // assignment (e.g. childFrom = true if we are using
                // MethodId::SB_LITERAL).
                Self::addProofForSubsStep(&var, &subs, &childFrom, cdp);
                vvec.push(var);
                svec.push(subs);
                pgs.push(None);
            }
            // should be implied by the substitution now
            let tcpolicy = if ida == MethodId::SBA_FIXPOINT {
                TConvPolicy::FIXPOINT
            } else {
                TConvPolicy::ONCE
            };
            let tcpg = TConvProofGenerator::new(
                &env,
                None,
                Some(tcpolicy),
                Some(TConvCachePolicy::NEVER),
                Some("SUBS_TConvProofGenerator"),
                None,
                Some(true),
            );
            let lent = Self::lentSteps(&pnm, &vvec, &svec, &pgs, cdp);
            for j in 0..vvec.len() {
                let pg: Rc<dyn ProofGenerator> = pgs[j]
                    .clone()
                    .map(|pg| pg as Rc<dyn ProofGenerator>)
                    .unwrap_or_else(|| lent.clone());
                // substitutions are pre-rewrites
                tcpg.addRewriteStep(&vvec[j], &svec[j], Some(&pg), Some(true), None, None, None);
                if ida == MethodId::SBA_FIXPOINT {
                    // fixed point substitutions are also post-rewrites
                    tcpg.addRewriteStep(
                        &vvec[j],
                        &svec[j],
                        Some(&pg),
                        Some(false),
                        None,
                        None,
                        None,
                    );
                }
            }
            // add the proof constructed by the term conversion utility
            let pfn = tcpg.getProofForRewriting(&t);
            let eq = pfn.getResult();
            let ts = BuiltinProofRuleChecker::applySubstitution(&t, children, Some(ids), Some(ida));
            let eqq = t.eqNode(&ts);
            // should have the same conclusion, if not, then tcpg does not
            // agree with the substitution.
            if eq != eqq {
                // this can happen in very rare cases where e.g. x -> a; f(x) -> b
                // and t*{x -> a} = t*{x -> a}*{f(x) -> b} != t*{x -> a, f(x) -> b}
                if ida == MethodId::SBA_SEQUENTIAL && vsList.len() > 1 {
                    // just do the naive sequential reconstruction,
                    // (SUBS F1 ... Fn t) ---> (TRANS (SUBS F1 t) ... (SUBS Fn tn))
                    let mut curr = t.clone();
                    let mut transChildren = Vec::new();
                    let nvs = vsList.len();
                    for i in 0..nvs {
                        let ii = nvs - 1 - i;
                        let var = Node::from(&vsList[ii]);
                        let subs = Node::from(&ssList[ii]);
                        let next = curr.substitute(&TNode::from(&var), &TNode::from(&subs), None);
                        if next != curr {
                            let eqo = curr.eqNode(&next);
                            transChildren.push(eqo.clone());
                            // ensure the proof for the substitution exists
                            Self::addProofForSubsStep(&var, &subs, &Node::from(&fromList[ii]), cdp);
                            // do the single step SUBS on curr with the default arguments
                            cdp.addStep(
                                &eqo,
                                ProofRule::SUBS,
                                &[var.eqNode(&subs)],
                                std::slice::from_ref(&curr),
                                false,
                                CDPOverwrite::ASSUME_ONLY,
                            );
                            curr = next;
                        }
                    }
                    Assert!(curr == ts);
                    cdp.addStep(
                        &eqq,
                        ProofRule::TRANS,
                        &transChildren,
                        &[],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                } else {
                    cdp.addTrustedStep(
                        &eqq,
                        TrustId::SUBS_NO_ELABORATE,
                        children,
                        &[],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                }
            } else {
                cdp.addProof(&pfn, CDPOverwrite::ASSUME_ONLY, false);
            }
            return eqq;
        } else if id == ProofRule::MACRO_REWRITE {
            // get the kind of rewrite
            let mut idr = MethodId::RW_REWRITE;
            let theoryId = env.theoryOf_node(&TNode::from(&args[0]));
            if args.len() >= 2
                && let Some(m) = getMethodId(&TNode::from(&args[1]))
            {
                idr = m;
            }
            let rr = env.getRewriter();
            let ret = env.rewriteViaMethod(&TNode::from(&args[0]), idr);
            let eq = args[0].eqNode(&ret);
            if idr == MethodId::RW_REWRITE || idr == MethodId::RW_REWRITE_EQ_EXT {
                // rewrites from theory::Rewriter
                let isExtEq = idr == MethodId::RW_REWRITE_EQ_EXT;
                // use rewrite with proof interface
                let trn = rr.rewriteWithProof(&TNode::from(&args[0]), Some(isExtEq));
                match trn.toProofNode() {
                    None => {
                        // did not have a proof of rewriting, probably isExtEq is true
                        if isExtEq {
                            // update to TRUST_THEORY_REWRITE with idr
                            Assert!(!args.is_empty());
                            let tid = BuiltinProofRuleChecker::mkTheoryIdNode(&nm, theoryId);
                            cdp.addStep(
                                &eq,
                                ProofRule::TRUST_THEORY_REWRITE,
                                &[],
                                &[eq.clone(), tid, args[1].clone()],
                                false,
                                CDPOverwrite::ASSUME_ONLY,
                            );
                        } else {
                            // this should never be applied
                            cdp.addTrustedStep(
                                &eq,
                                TrustId::REWRITE_NO_ELABORATE,
                                &[],
                                &[],
                                false,
                                CDPOverwrite::ASSUME_ONLY,
                            );
                        }
                    }
                    Some(pfn) => {
                        cdp.addProof(&pfn, CDPOverwrite::ASSUME_ONLY, false);
                    }
                }
                Assert!(trn.getNode() == ret, "Unexpected rewrite");
            } else if idr == MethodId::RW_EVALUATE {
                // change to evaluate, which is never eliminated
                cdp.addStep(
                    &eq,
                    ProofRule::EVALUATE,
                    &[],
                    std::slice::from_ref(&args[0]),
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            } else {
                let mut retCurr = args[0].clone();
                let mut transEq = Vec::new();
                // try to reconstruct the (extended) rewrite
                // first, use the standard rewriter followed by the extended
                // equality rewriter
                for i in 0..2 {
                    if i == 1 && retCurr.getKind() != Kind::EQUAL {
                        break;
                    }
                    let midi = if i == 0 {
                        MethodId::RW_REWRITE
                    } else {
                        MethodId::RW_REWRITE_EQ_EXT
                    };
                    let retDef = env.rewriteViaMethod(&TNode::from(&retCurr), midi);
                    if retDef != retCurr {
                        // will expand this as a default rewrite if needed
                        let eqd = retCurr.eqNode(&retDef);
                        let mid = mkMethodId(&nm, midi);
                        cdp.addStep(
                            &eqd,
                            ProofRule::MACRO_REWRITE,
                            &[],
                            &[retCurr.clone(), mid],
                            false,
                            CDPOverwrite::ASSUME_ONLY,
                        );
                        transEq.push(eqd);
                    }
                    retCurr = retDef;
                    if retCurr == ret {
                        // already successful
                        break;
                    }
                }
                if retCurr != ret {
                    // We were unable to show it via ordinary rewriting, so we
                    // insert a trusted step. This cannot be
                    // TRUST_THEORY_REWRITE since it is not an ordinary theory
                    // rewrite.
                    let eqp = retCurr.eqNode(&ret);
                    cdp.addTrustedStep(
                        &eqp,
                        TrustId::EXT_THEORY_REWRITE,
                        &[],
                        &[],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                    transEq.push(eqp);
                }
                if transEq.len() > 1 {
                    // put together with transitivity
                    cdp.addStep(
                        &eq,
                        ProofRule::TRANS,
                        &transEq,
                        &[],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                }
            }
            if args[0] == ret {
                // should not be necessary typically
                cdp.addStep(
                    &eq,
                    ProofRule::REFL,
                    &[],
                    std::slice::from_ref(&args[0]),
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            }
            return eq;
        } else if id == ProofRule::MACRO_ARITH_SCALE_SUM_UB {
            let sumBounds = expandMacroSumUb(&nm, children, args, cdp);
            Assert!(!sumBounds.isNull());
            Assert!(res.isNull() || sumBounds == *res);
            return sumBounds;
        } else if id == ProofRule::MACRO_STRING_INFERENCE {
            // get the arguments
            let mut conc = Node::null();
            let mut iid = InferenceId::UNKNOWN;
            let mut isRev = false;
            let mut exp: Vec<Node> = Vec::new();
            if InferProofCons::unpackArgs(args, &mut conc, &mut iid, &mut isRev, &mut exp)
                && InferProofCons::convert(&self.base.env(), iid, isRev, &conc, &exp, cdp)
            {
                return conc;
            }
        } else if id == ProofRule::MACRO_BV_BITBLAST {
            let bb = BBProof::new(&self.base.env(), None, true);
            let eq = args[0].clone();
            Assert!(eq.getKind() == Kind::EQUAL);
            bb.bbAtom(&eq[0]);
            let bbAtom = bb.getStoredBBAtom(&eq[0]);
            bb.getProofGenerator().addProofTo(
                &eq[0].eqNode(&bbAtom),
                cdp,
                CDPOverwrite::ASSUME_ONLY,
                false,
            );
            return eq;
        }
        Node::null()
    }

    /// Called when we require expanding a macro step from within the method
    /// above. This makes a recursive call to the above method.
    /// @param id The rule of the application
    /// @param children The children of the application
    /// @param args The arguments of the application
    /// @param cdp The proof to add to
    /// @return The conclusion of the rule, or null if this rule is not
    /// eliminated.
    fn addExpandStep(
        &mut self,
        id: ProofRule,
        children: &[Node],
        args: &[Node],
        cdp: &Rc<CDProof>,
    ) -> Node {
        // For now, this is a (locally) recursive call to expand macros;
        // alternatively we could add the step to cdp and allow the proof node
        // updater to call us again. This has the advantage that it may be
        // possible to do more aggressive merging, e.g. if a subproof in
        // expanded call was duplicated in multiple expansions, at the cost of
        // generating more intermediate proof nodes. At the moment, this is not
        // worthwhile.
        self.expandMacros(id, children, args, cdp, None)
    }

    /// Add proof for witness form. This returns the equality t = toWitness(t)
    /// and ensures that the proof of this equality has been added to cdp.
    /// Notice the proof of this fact may have open assumptions of the form:
    ///   k = toWitness(k)
    /// where k is a skolem.
    fn addProofForWitnessForm(&self, t: &Node, cdp: &CDProof) -> Node {
        let tw = SkolemManager::getOriginalForm(t);
        let eq = t.eqNode(&tw);
        if *t == tw {
            // not necessary, add REFL step
            cdp.addStep(
                &eq,
                ProofRule::REFL,
                &[],
                std::slice::from_ref(t),
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            return eq;
        }
        match self.d_wfpm.getProofFor(&eq) {
            Some(pn) => {
                // add the proof
                cdp.addProof(&pn, CDPOverwrite::ASSUME_ONLY, false);
            }
            None => {
                DebugUnhandled!(
                    "ProofPostprocessCallback::addProofForWitnessForm: failed to add proof for witness form of {}",
                    t.toString()
                );
            }
        }
        eq
    }

    /// Apply transivity if necessary for the arguments. The nodes in
    /// tchildren have been ordered such that they are legal arguments to
    /// TRANS.
    ///
    /// Returns the conclusion of the transitivity step, which is null if
    /// tchildren is empty. Also note if tchildren contains a single element,
    /// then no TRANS step is necessary to add to cdp.
    ///
    /// @param tchildren The children of a TRANS step
    /// @param cdp The proof to add the TRANS step to
    /// @return The conclusion of the TRANS step.
    fn addProofForTrans(tchildren: &[Node], cdp: &CDProof) -> Node {
        let tsize = tchildren.len();
        if tsize > 1 {
            let lhs = Node::from(&tchildren[0][0]);
            let rhs = Node::from(&tchildren[tsize - 1][1]);
            let eq = lhs.eqNode(&rhs);
            cdp.addStep(
                &eq,
                ProofRule::TRANS,
                tchildren,
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            return eq;
        } else if tsize == 1 {
            return tchildren[0].clone();
        }
        Node::null()
    }

    /// Add proof for substitution step. Some substitutions are derived based
    /// on viewing a formula as a Boolean assignment (see MethodId::SB_LITERAL
    /// for example). This method ensures that the proof of var == subs exists
    /// in cdp, where var, subs were derived from BuiltinProofRuleChecker's
    /// getSubstitution method.
    ///
    /// @param var The variable of the substitution
    /// @param subs The substituted term
    /// @param assump The formula the substitution was derived from
    /// @param cdp The proof to add to
    /// @return var == subs, the conclusion of the substitution step.
    fn addProofForSubsStep(var: &Node, subs: &Node, assump: &Node, cdp: &CDProof) -> Node {
        // ensure we have a proof of var = subs
        let veqs = var.eqNode(subs);
        if veqs != *assump {
            // should be true intro or false intro
            Assert!(subs.isConst());
            cdp.addStep(
                &veqs,
                if *subs.getConst::<bool>() {
                    ProofRule::TRUE_INTRO
                } else {
                    ProofRule::FALSE_INTRO
                },
                std::slice::from_ref(assump),
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        veqs
    }

    /// Add eq (or its symmetry) to transivity children, if not reflexive
    fn addToTransChildren(eq: &Node, tchildren: &mut Vec<Node>, isSymm: Option<bool>) -> bool {
        Assert!(!eq.isNull());
        Assert!(eq.getKind() == Kind::EQUAL);
        if eq[0] == eq[1] {
            return false;
        }
        let equ = if isSymm.unwrap_or(false) {
            eq[1].eqNode(&eq[0])
        } else {
            eq.clone()
        };
        Assert!(
            tchildren.is_empty()
                || (tchildren[tchildren.len() - 1].getKind() == Kind::EQUAL
                    && tchildren[tchildren.len() - 1][1] == equ[0])
        );
        tchildren.push(equ);
        true
    }

    /// eikon: the generator that stands for the lent cdp in a term conversion
    /// of SUBS, holding cdp's proofs of the substitutions var = subs whose
    /// generator is cdp. It has no automatic symmetry (docs/porting.md, "Lazy
    /// proof generators").
    fn lentSteps(
        pnm: &Rc<crate::proof::proof_node_manager::ProofNodeManager>,
        vvec: &[Node],
        svec: &[Node],
        pgs: &[Option<Rc<CDProof>>],
        cdp: &CDProof,
    ) -> Rc<dyn ProofGenerator> {
        let lent = Rc::new(CDProof::new(
            pnm,
            None,
            "smt::ProofPostprocessCallback::SubsSteps",
            false,
        ));
        for ((var, subs), pg) in vvec.iter().zip(svec).zip(pgs) {
            if pg.is_none() {
                lent.addProof(
                    &cdp.getProofFor(&var.eqNode(subs)),
                    CDPOverwrite::ASSUME_ONLY,
                    false,
                );
            }
        }
        lent
    }

    fn pc(&self) -> Rc<ProofChecker> {
        self.d_pc
            .upgrade()
            .expect("ProofPostprocessCallback::initializeUpdate sets the checker")
    }

    fn proofNodeManager(&self) -> Rc<crate::proof::proof_node_manager::ProofNodeManager> {
        self.base
            .env()
            .getProofNodeManager()
            .expect("ProofPostprocessCallback requires a ProofNodeManager")
    }
}

impl ProofNodeUpdaterCallback for ProofPostprocessCallback {
    /// Should proof pn be updated?
    fn shouldUpdate(&mut self, pn: &Pf, fa: &[Node], _continueUpdate: &mut bool) -> bool {
        let id = pn.getRule();
        if self.shouldExpand(id) {
            return true;
        }
        // other than elimination rules, we always update assumptions as long
        // as d_updateScopedAssumptions is true or they are *not* in scope,
        // i.e., not in fa
        if id != ProofRule::ASSUME {
            return false;
        }
        if !self.d_updateScopedAssumptions && fa.contains(&pn.getResult()) {
            return false;
        }
        true
    }

    /// Should proof pn be updated?
    fn shouldUpdatePost(&mut self, _pn: &Pf, _fa: &[Node]) -> bool {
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
        _continueUpdate: &mut bool,
    ) -> bool {
        if id == ProofRule::ASSUME {
            // we cache based on the assumption node, not the proof node, since
            // there may be multiple occurrences of the same node.
            let f = &args[0];
            let pfn = match self.d_assumpToProof.get(f) {
                Some(pfn) => pfn.clone(),
                None => {
                    Assert!(self.d_pppg.is_some());
                    // get proof from preprocess proof generator
                    let pfn = self
                        .d_pppg
                        .as_ref()
                        .and_then(Weak::upgrade)
                        .expect("ProofPostprocessCallback: the preprocessing proof generator")
                        .getProofFor(f);
                    Assert!(pfn.as_ref().is_none_or(|pfn| pfn.getResult() == *f));
                    self.d_assumpToProof.insert(f.clone(), pfn.clone());
                    pfn
                }
            };
            let Some(pfn) = pfn.filter(|pfn| pfn.getRule() != ProofRule::ASSUME) else {
                // no update
                return false;
            };
            // connect the proof
            cdp.addProof(&pfn, CDPOverwrite::ASSUME_ONLY, false);
            return true;
        }
        let ret = self.expandMacros(id, children, args, cdp, Some(res));
        !ret.isNull()
    }
}

/// The proof postprocessor module. This postprocesses the final proof
/// produced by an SolverEngine. Its main two tasks are to:
/// (1) Connect proofs of preprocessing,
/// (2) Expand macro ProofRule applications.
pub struct ProofPostprocess {
    base: EnvObj,
    /// The post process callback
    d_cb: ProofPostprocessCallback,
    /// The DSL post processor
    d_ppdsl: Option<ProofPostprocessDsl>,
    /// Eliminate trusted rules?
    d_elimTrustedRules: bool,
    /// eikon: whether the updater merges subproofs, which cvc5 gives its
    /// updater (`d_updater`) when constructing it.
    d_mergeSubproofs: bool,
    /// eikon: the free assumptions of the updater, which cvc5 sets on it.
    d_freeAssumps: Vec<Node>,
}

impl ProofPostprocess {
    /// @param env The environment we are using
    /// @param updateScopedAssumptions Whether we post-process assumptions in
    /// scope. Since doing so is sound and only problematic depending on who
    /// is consuming the proof, it's true by default.
    pub fn new(
        env: &Rc<Env>,
        rdb: Option<&Rc<RewriteDb>>,
        updateScopedAssumptions: Option<bool>,
    ) -> Self {
        let base = EnvObj::new(env);
        // the update merges subproofs if proofPpMerge is true
        // eikon: --proof-pp-merge is expert, and true.
        let d_mergeSubproofs = true;
        Self {
            d_cb: ProofPostprocessCallback::new(env, updateScopedAssumptions.unwrap_or(true)),
            d_ppdsl: rdb.map(|rdb| ProofPostprocessDsl::new(env, rdb)),
            d_elimTrustedRules: false,
            d_mergeSubproofs,
            d_freeAssumps: Vec::new(),
            base,
        }
    }

    /// post-process
    ///
    /// @param pf The proof to process.
    /// @param pppg The proof generator for pre-processing proofs.
    pub fn process(&mut self, pf: &Pf, pppg: Option<&Rc<dyn ProofGenerator>>) {
        self.expand(pf, pppg);
        // eliminate subtypes if option is specified
        if self.base.options().borrow().proof().proofElimSubtypes {
            let pfc = self.eliminateSubtypes(pf);
            AlwaysAssert!(pfc.is_some());
            // now update
            self.base
                .env()
                .getProofNodeManager()
                .expect("proofs are enabled")
                .updateNode_proof(pf, &pfc.expect("the converted proof"));
        }
        self.reconstructTrusted(pf);
    }

    /// Connect preprocessing proofs and expand macros before eliminating
    /// subtypes. The expansion itself can introduce mixed arithmetic.
    pub(super) fn expand(&mut self, pf: &Pf, pppg: Option<&Rc<dyn ProofGenerator>>) {
        // Initialize the callback, which computes necessary static information
        // about how to process, including how to process assumptions in pf.
        self.d_cb.initializeUpdate(pppg);
        // now, process
        let env = self.base.env();
        let mut updater =
            ProofNodeUpdater::new(&env, &mut self.d_cb, Some(self.d_mergeSubproofs), None);
        updater.setFreeAssumptions(&self.d_freeAssumps);
        updater.process(pf);
    }

    pub(super) fn eliminateSubtypes(&self, pf: &Pf) -> Option<Pf> {
        let env = self.base.env();
        let mut secc = SubtypeElimConverterCallback::new(&env);
        ProofNodeConverter::new(&env, &mut secc, None).process(pf)
    }

    /// Subtype elimination can introduce new trusted steps, including when
    /// exporting a subsolver's proof for pathos after postprocessing.
    pub(super) fn reconstructTrusted(&mut self, pf: &Pf) {
        if self.d_elimTrustedRules
            && let Some(ppdsl) = &mut self.d_ppdsl
        {
            // go back and find the (possibly new) trusted steps
            let mut tproofs = Vec::new();
            let trustRules: HashSet<ProofRule> =
                [ProofRule::TRUST, ProofRule::TRUST_THEORY_REWRITE]
                    .into_iter()
                    .collect();
            getSubproofRules(pf, &trustRules, &mut tproofs);
            ppdsl.reconstruct(&tproofs);
        }
    }

    /// set eliminate rule
    pub fn setEliminateRule(&mut self, rule: ProofRule) {
        self.d_cb.setEliminateRule(rule);
    }

    /// set eliminate all trusted rules via DSL
    pub fn setEliminateAllTrustedRules(&mut self) {
        self.d_elimTrustedRules = true;
    }

    /// Set assertions, which impacts which proofs can be merged during
    /// post-processing. In particular, any proof having only free assumptions
    /// in assertions can be used to replace another subproof of the same
    /// formula.
    ///
    /// cvc5 also takes `doDebug`, whose one caller passes false; eikon's
    /// updater has no such flag (docs/cvc5-changes.md, "Code that nothing
    /// reaches").
    pub fn setAssertions(&mut self, assertions: &[Node]) {
        self.d_freeAssumps.clear();
        self.d_freeAssumps.extend_from_slice(assertions);
    }
}
