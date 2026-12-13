//! Port of src/smt/term_formula_removal.{h,cpp}: removal of term ITEs and
//! of Boolean terms within terms, by skolems that purify them.
//!
//! Left out: `getTConvProofGenerator`, which nothing calls, and
//! `isBooleanTermSkolem`, which is declared and never defined (Env has the
//! one in use); docs/cvc5-changes.md lists both. Tracing is not ported.

use std::rc::Rc;

use crate::context::cdinsert_hashmap::CDInsertHashMap;
use crate::expr::metakind::metakind;
use crate::expr::skolem_manager::SkolemManager;
use crate::expr::term_context::{RtfTermContext, TermContext};
use crate::expr::term_context_stack::TCtxStack;
use crate::proof::conv_proof_generator::{TConvCachePolicy, TConvPolicy, TConvProofGenerator};
use crate::proof::lazy_proof::LazyCDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::trust_node::{TrustNode, TrustNodeKind};
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::logic_exception::LogicException;
use crate::theory::skolem_lemma::SkolemLemma;
use crate::{AlwaysAssert, Assert, Kind, Node, NodeManager, ProofRule, SkolemId, TNode, throw};

type TermFormulaCache = CDInsertHashMap<(Node, u32), Node>;

pub struct RemoveTermFormulas {
    base: EnvObj,
    // Rust drops these caches in declaration order, so list d_skolem_cache
    // first to match cvc5's destruction order.
    /// skolem cache
    ///
    /// This is a cache that maps terms to the skolem we use to replace them.
    ///
    /// Notice that this cache is necessary in addition to d_tfCache, since
    /// we should use the same skolem to replace terms, regardless of the
    /// input arguments to run(...). For example:
    ///
    /// ite( G, a, b ) = c ^ forall x. P( ite( G, a, b ), x )
    ///
    /// should be processed to:
    ///
    /// k = c ^ forall x. P( k, x ) ^ ite( G, k=a, k=b )
    ///
    /// where notice
    ///   d_skolem_cache[ite( G, a, b )] = k, and
    ///   d_tfCache[<ite( G, a, b ),0>] = d_tfCache[<ite( G, a, b ),1>] = k.
    d_skolem_cache: CDInsertHashMap<Node, Node>,
    /// Results of term formula removal, keyed by node and term context.
    d_tfCache: TermFormulaCache,
    /// A proof generator for the term conversion.
    d_tpg: Option<Rc<TConvProofGenerator>>,
    /// A proof generator for the term conversion, not text-context
    /// sensitive.
    d_tpgi: Option<Rc<TConvProofGenerator>>,
    /// A proof generator for skolems we introduce that are based on axioms
    /// that this class is responsible for.
    d_lp: Option<Rc<LazyCDProof>>,
    /// The remove term formula context, which computes hash values for term
    /// contexts.
    d_rtfc: Rc<RtfTermContext>,
}

impl Drop for RemoveTermFormulas {
    fn drop(&mut self) {
        // Release the proof generators before the caches, as in cvc5
        // (docs/porting.md, "Order of destruction").
        drop(self.d_lp.take());
        drop(self.d_tpgi.take());
        drop(self.d_tpg.take());
    }
}

impl RemoveTermFormulas {
    pub fn new(env: &Rc<Env>) -> Self {
        let user = env.getUserContext();
        let d_rtfc = Rc::new(RtfTermContext);
        let mut rtf = RemoveTermFormulas {
            base: EnvObj::new(env),
            d_skolem_cache: CDInsertHashMap::new(&user),
            d_tfCache: CDInsertHashMap::new(&user),
            d_tpg: None,
            d_tpgi: None,
            d_lp: None,
            d_rtfc,
        };
        // enable proofs if necessary
        if let Some(pnm) = env.getProofNodeManager() {
            let rtfc: Rc<dyn TermContext> = rtf.d_rtfc.clone();
            rtf.d_tpg = Some(Rc::new(TConvProofGenerator::new(
                env,
                None,
                Some(TConvPolicy::FIXPOINT),
                Some(TConvCachePolicy::NEVER),
                Some("RemoveTermFormulas::TConvProofGenerator"),
                Some(&rtfc),
                None,
            )));
            rtf.d_tpgi = Some(Rc::new(TConvProofGenerator::new(
                env,
                None,
                Some(TConvPolicy::ONCE),
                Some(TConvCachePolicy::NEVER),
                Some("RemoveTermFormulas::TConvProofGenerator"),
                None,
                None,
            )));
            rtf.d_lp = Some(Rc::new(LazyCDProof::new(
                &pnm,
                None,
                None,
                "RemoveTermFormulas::LazyCDProof",
                true,
                true,
            )));
        }
        rtf
    }

    /// Replace non-Boolean ITEs and Boolean terms in term positions with
    /// skolems, skipping quantifier bodies. Push each new skolem and its
    /// defining lemma into `newAsserts`.
    ///
    /// As an example of (1):
    ///   f( (ite C 0 1)) = 2
    /// becomes
    ///   f( k ) = 2 ^ ite( C, k=0, k=1 )
    ///
    /// As an example of (2):
    ///   g( (and C1 C2) ) = 3
    /// becomes
    ///   g( k ) = 3 ^ ( k <=> (and C1 C2) )
    ///
    /// @param assertion The assertion to remove term formulas from
    /// @param newAsserts The new assertions corresponding to axioms for newly
    /// introduced skolems.
    /// @param fixedPoint Whether to run term formula removal on the lemmas
    /// in newAsserts. This adds new assertions to this vector until a fixed
    /// point is reached. When this option is true, all lemmas in newAsserts
    /// have all term formulas removed.
    /// @return a trust node of kind TrustNodeKind::REWRITE whose
    /// right hand side is assertion after removing term formulas, and the
    /// proof generator (if provided) that can prove the equivalence.
    pub fn run(
        &self,
        assertion: &TNode,
        newAsserts: &mut Vec<SkolemLemma>,
        fixedPoint: Option<bool>,
    ) -> TrustNode {
        let itesRemoved = self.runInternal(assertion, newAsserts);
        if itesRemoved == *assertion {
            return TrustNode::null();
        }
        // if running to fixed point, we run each new assertion through the
        // run lemma method
        if fixedPoint.unwrap_or(false) {
            let mut i = 0;
            while i < newAsserts.len() {
                let trn = newAsserts[i].d_lemma.clone();
                // do not run to fixed point on subcall, since we are
                // processing all lemmas in this loop
                newAsserts[i].d_lemma = self.runLemma(&trn, newAsserts, Some(false));
                i += 1;
            }
        }
        // The rewriting of assertion can be justified by the term conversion
        // proof generator d_tpg.
        let tpg = self.d_tpg.clone().map(|g| g as Rc<dyn ProofGenerator>);
        TrustNode::mkTrustRewrite(&Node::from(assertion), &itesRemoved, tpg.as_ref())
    }

    /// Same as above, but transforms a lemma, returning a LEMMA trust node
    /// that proves the same formula as lem with term formulas removed.
    pub fn runLemma(
        &self,
        lem: &TrustNode,
        newAsserts: &mut Vec<SkolemLemma>,
        fixedPoint: Option<bool>,
    ) -> TrustNode {
        let trn = self.run(&TNode::from(&lem.getProven()), newAsserts, fixedPoint);
        if trn.isNull() {
            // no change
            return lem.clone();
        }
        Assert!(trn.getKind() == TrustNodeKind::REWRITE);
        let newAssertion = trn.getNode();
        if !self.base.env().isTheoryProofProducing() {
            // proofs not enabled, just take result
            return TrustNode::mkTrustLemma(&newAssertion, None);
        }
        let lp = self.d_lp.as_ref().expect("proofs are enabled");
        let assertionPre = lem.getProven();
        let naEq = trn.getProven();
        // this method is applying this method to TrustNode whose generator
        // is already d_lp (from the run method above), in which case this
        // link is not necessary.
        let trnGen = trn.getGenerator();
        let lpGen: Rc<dyn ProofGenerator> = lp.clone();
        if !trnGen.as_ref().is_some_and(|g| Rc::ptr_eq(g, &lpGen)) {
            lp.addLazyStep_trusted(
                &naEq,
                trnGen.as_ref(),
                crate::proof::trust_id::TrustId::NONE,
                false,
                "LazyCDProof::addLazyStep",
                false,
            );
        }
        // ---------------- from input  ------------------------------- from trn
        // assertionPre                 assertionPre = newAssertion
        // ------------------------------------------------------- EQ_RESOLVE
        // newAssertion
        lp.addStep(
            &newAssertion,
            ProofRule::EQ_RESOLVE,
            &[assertionPre, naEq],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        TrustNode::mkTrustLemma(&newAssertion, Some(&lpGen))
    }

    /// Get axiom for term n. This returns the axiom that this class uses to
    /// eliminate the term n, which is determined by its top-most symbol. For
    /// example, if n is (ite n1 n2 n3), this returns the formula:
    ///   (ite n1 (= (ite n1 n2 n3) n2) (= (ite n1 n2 n3) n3))
    pub fn getAxiomFor(n: &Node) -> Node {
        let k = n.getKind();
        if k == Kind::ITE {
            return n.getNodeManager().mkNode(
                Kind::ITE,
                &[Node::from(&n[0]), n.eqNode(&n[1]), n.eqNode(&n[2])][..],
            );
        }
        Node::null()
    }

    /// This is called on a term node that occurs in a term context (see
    /// RtfTermContext) if inTerm is true. If node should be replaced by a
    /// skolem, this method returns this skolem k. If this was the first time
    /// that node was encountered, we set newLem to the lemma for the skolem
    /// that axiomatizes k.
    ///
    /// Otherwise, if t should not be replaced in the term context, this
    /// method returns the null node.
    pub fn runCurrent(&self, node: &TNode, inTerm: bool, newLem: &mut TrustNode) -> TrustNode {
        // use the term conversion generator that is term context insensitive,
        // with cval set to 0.
        let k = self.runCurrentInternal(node, inTerm, newLem, 0, self.d_tpgi.as_deref());
        if !k.isNull() {
            let tpgi = self.d_tpgi.clone().map(|g| g as Rc<dyn ProofGenerator>);
            return TrustNode::mkTrustRewrite(&Node::from(node), &k, tpgi.as_ref());
        }
        TrustNode::null()
    }

    /// gets the skolem for node
    ///
    /// This returns the d_skolem_cache value for node, if it exists as a key
    /// in the above map, or the null node otherwise.
    fn getSkolemForNode(&self, k: &Node) -> Node {
        match self.d_skolem_cache.find(k) {
            Some(itk) => itk.clone(),
            None => Node::null(),
        }
    }

    /// Removes terms of the forms described above from formula assertion.
    /// All additional assertions and their skolems are pushed into output.
    ///
    /// This uses a term-context-sensitive stack to process assertion. It
    /// returns the version of assertion with all term formulas removed.
    fn runInternal(&self, assertion: &TNode, output: &mut Vec<SkolemLemma>) -> Node {
        let nm = self.base.nodeManager();
        let mut ctx = TCtxStack::new(&*self.d_rtfc);
        let mut processedChildren: Vec<bool> = Vec::new();
        ctx.pushInitial(&Node::from(assertion));
        processedChildren.push(false);
        let initial = ctx.getCurrent();
        while !ctx.empty() {
            let curr = ctx.getCurrent();
            let (node, nodeVal) = curr.clone();
            if self.d_tfCache.find(&curr).is_some() {
                ctx.pop();
                processedChildren.pop();
                // already computed
                continue;
            }
            // if we have yet to process children
            if !*processedChildren.last().unwrap() {
                // check if we should replace the current node
                let mut newLem = TrustNode::null();
                let mut inQuant = false;
                let mut inTerm = false;
                RtfTermContext::getFlags(nodeVal, &mut inQuant, &mut inTerm);
                Assert!(!inQuant);
                let currt = self.runCurrentInternal(
                    &TNode::from(&node),
                    inTerm,
                    &mut newLem,
                    nodeVal,
                    self.d_tpg.as_deref(),
                );
                // if we replaced by a skolem, we do not recurse
                if !currt.isNull() {
                    // if this is the first time we've seen this term, we
                    // have a new lemma which we add to our vectors
                    if !newLem.isNull() {
                        output.push(SkolemLemma::new(newLem, currt.clone()));
                    }
                    self.d_tfCache.insert(&curr, &currt);
                    ctx.pop();
                    processedChildren.pop();
                } else if node.isClosure() {
                    // currently, we never do any term formula removal in
                    // quantifier bodies
                    self.d_tfCache.insert(&curr, &node);
                } else {
                    let nchild = node.getNumChildren();
                    if nchild > 0 {
                        // recurse if we have children
                        *processedChildren.last_mut().unwrap() = true;
                        for i in 0..nchild {
                            ctx.pushChild(&node, nodeVal, i);
                            processedChildren.push(false);
                        }
                    } else {
                        self.d_tfCache.insert(&curr, &node);
                        ctx.pop();
                        processedChildren.pop();
                    }
                }
                continue;
            }
            // otherwise, we are now finished processing children, pop the
            // current node and compute the result
            ctx.pop();
            processedChildren.pop();
            // if we have not already computed the result
            let mut newChildren: Vec<Node> = Vec::new();
            let mut childChanged = false;
            if node.getMetaKind() == metakind::PARAMETERIZED {
                newChildren.push(node.getOperator());
            }
            // reconstruct from the children
            for i in 0..node.getNumChildren() {
                // recompute the value of the child
                let val = self.d_rtfc.computeValue(&TNode::from(&node), nodeVal, i);
                let currChild = (Node::from(&node[i]), val);
                let itc = self.d_tfCache.find(&currChild);
                Assert!(itc.is_some());
                let newChild = itc.expect("a child is computed first").clone();
                Assert!(!newChild.isNull());
                childChanged |= newChild != node[i];
                newChildren.push(newChild);
            }
            // If changes, we reconstruct the node
            let mut ret = node.clone();
            if childChanged {
                ret = nm.mkNode(node.getKind(), &newChildren[..]);
            }
            // cache
            self.d_tfCache.insert(&curr, &ret);
        }
        let itc = self.d_tfCache.find(&initial);
        Assert!(itc.is_some());
        itc.expect("the assertion is computed").clone()
    }

    /// This is called on a term node that occurs in a term context (see
    /// RtfTermContext) if inTerm is true. If node should be replaced by a
    /// skolem, this method returns this skolem k. If this was the first time
    /// that node was encountered, we set newLem to the lemma for the skolem
    /// that axiomatizes k.
    ///
    /// Otherwise, if t should not be replaced in the term context, this
    /// method returns the null node.
    ///
    /// @param node The node under consideration
    /// @param inTerm Whether we are in a term context (see RtfTermContext)
    /// @param newLem The new lemma axiomatizing the return value
    /// @param cval The term context identifier to cache the proof in pg, if
    /// it exists
    /// @param pg The proof generator to store the proof step
    /// @return the skolem that node should be replaced with, if applicable,
    /// or the null node otherwise.
    fn runCurrentInternal(
        &self,
        node: &TNode,
        inTerm: bool,
        newLem: &mut TrustNode,
        cval: u32,
        pg: Option<&TConvProofGenerator>,
    ) -> Node {
        AlwaysAssert!(
            node.getKind() != Kind::WITNESS,
            "WITNESS should never appear in asserted terms"
        );
        let nodeManager: Rc<NodeManager> = self.base.nodeManager();
        let sm = nodeManager.getSkolemManager();
        let env = self.base.env();

        let nodeType = node.getType(None);
        let mut skolem = Node::null();
        let mut newAssertion = Node::null();
        // the exists form of the assertion
        let mut newAssertionPg: Option<Rc<dyn ProofGenerator>> = None;
        // Handle non-Boolean ITEs here. Boolean ones (within terms) are
        // handled in the "non-variable Boolean term within term" case below.
        if node.getKind() == Kind::ITE && !nodeType.isBoolean() {
            if !env.isFirstClassType(&nodeType) {
                throw!(LogicException::new(format!(
                    "ITE branches of type {} are currently not supported.\n",
                    nodeType.toString()
                )));
            }
            // Here, we eliminate the ITE if we are not Boolean and if we are
            // not in a quantified formula. This policy should be in sync with
            // the policy for when to apply theory preprocessing to terms, see
            // PR #5497.
            skolem = self.getSkolemForNode(&Node::from(node));
            if skolem.isNull() {
                // Make the skolem to represent the ITE
                skolem = SkolemManager::mkPurifySkolem(&Node::from(node));
                self.d_skolem_cache.insert(&Node::from(node), &skolem);

                // Notice that in very rare cases, two different terms may
                // have the same purification skolem (see
                // SkolemManager::mkPurifySkolem) For such cases, for
                // simplicity, we repeat the work of constructing the
                // assertion and proofs below. This is so that the proof for
                // the new form of the lemma is used.

                // The new assertion
                newAssertion = nodeManager.mkNode(
                    Kind::ITE,
                    &[
                        Node::from(&node[0]),
                        skolem.eqNode(&node[1]),
                        skolem.eqNode(&node[2]),
                    ][..],
                );

                // we justify it internally
                if self.isProofEnabled() {
                    // ---------------------- ITE_EQ
                    // (ite node[0]
                    //      (= node node[1])            ------------- MACRO_SR_PRED_INTRO
                    //      (= node node[2]))           node = skolem
                    // ------------------------------------------ MACRO_SR_PRED_TRANSFORM
                    // (ite node[0] (= skolem node[1]) (= skolem node[2]))
                    //
                    // Note that the MACRO_SR_PRED_INTRO step holds due to
                    // conversion of skolem into its witness form, which is
                    // node.
                    let lp = self.d_lp.as_ref().expect("proofs are enabled");
                    let axiom = Self::getAxiomFor(&Node::from(node));
                    lp.addStep(
                        &axiom,
                        ProofRule::ITE_EQ,
                        &[],
                        &[Node::from(node)],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                    let eq = node.eqNode(&skolem);
                    lp.addStep(
                        &eq,
                        ProofRule::MACRO_SR_PRED_INTRO,
                        &[],
                        std::slice::from_ref(&eq),
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                    lp.addStep(
                        &newAssertion,
                        ProofRule::MACRO_SR_PRED_TRANSFORM,
                        &[axiom, eq],
                        std::slice::from_ref(&newAssertion),
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                    newAssertionPg = Some(lp.clone());
                }
            }
        } else if nodeType.isBoolean() && inTerm && !env.isBooleanTermSkolem(node) {
            // if a purification skolem already, just use itself
            if sm.getId(node) == SkolemId::PURIFY {
                env.registerBooleanTermSkolem(&Node::from(node));
                return Node::null();
            }
            // if a non-variable Boolean term within another term, replace it
            skolem = self.getSkolemForNode(&Node::from(node));
            if skolem.isNull() {
                // Make the skolem to represent the Boolean term
                // Skolems introduced for Boolean formulas appearing in terms
                // are purified here (SkolemId::PURIFY), which ensures they
                // are handled properly in theory combination.
                skolem = SkolemManager::mkPurifySkolem(&Node::from(node));
                self.d_skolem_cache.insert(&Node::from(node), &skolem);
                env.registerBooleanTermSkolem(&skolem);

                // The new assertion
                newAssertion = skolem.eqNode(node);

                // Boolean term removal is trivial to justify, hence we don't
                // set a proof generator here. It is trivial to justify since
                // it is an instance of purification, which is justified by
                // conversion to witness forms.
            }
        }

        // if the term should be replaced by a skolem
        if !skolem.isNull() {
            // this must be done regardless of whether the assertion was new
            // below, since a formula-term may rewrite to the same skolem in
            // multiple contexts.
            if self.isProofEnabled() {
                // justify the introduction of the skolem
                // ------------------- MACRO_SR_PRED_INTRO
                // t = witness x. x=t
                // The above step is trivial, since the skolems introduced
                // above are all purification skolems. We record this
                // equality in the term conversion proof generator.
                pg.expect("proofs are enabled").addRewriteStep_rule(
                    &Node::from(node),
                    &skolem,
                    ProofRule::MACRO_SR_PRED_INTRO,
                    &[],
                    &[node.eqNode(&skolem)],
                    Some(true),
                    Some(cval),
                );
            }

            // if the skolem was introduced in this call
            if !newAssertion.isNull() {
                // if proofs are enabled
                if self.isProofEnabled() {
                    // justify the axiom that defines the skolem, if not
                    // already done so
                    if newAssertionPg.is_none() {
                        // Should have trivial justification if not yet
                        // provided. This is the case of lambda lifting and
                        // Boolean term removal.
                        // ---------------- MACRO_SR_PRED_INTRO
                        // newAssertion
                        self.d_lp.as_ref().expect("proofs are enabled").addStep(
                            &newAssertion,
                            ProofRule::MACRO_SR_PRED_INTRO,
                            &[],
                            std::slice::from_ref(&newAssertion),
                            false,
                            CDPOverwrite::ASSUME_ONLY,
                        );
                    }
                }
                let lp = self.d_lp.clone().map(|g| g as Rc<dyn ProofGenerator>);
                *newLem = TrustNode::mkTrustLemma(&newAssertion, lp.as_ref());

                newLem.debugCheckClosed(
                    &self.base.options().borrow(),
                    "rtf-proof-debug",
                    "RemoveTermFormulas::run:new_assert",
                    true,
                );
            }

            // The representation is now the skolem
            return skolem;
        }

        // return null, indicating we will traverse children within
        // runInternal
        Node::null()
    }

    /// Is proof enabled? True if proofs are enabled in any mode.
    fn isProofEnabled(&self) -> bool {
        self.d_tpg.is_some()
    }
}
