//! Port of src/theory/theory_preprocessor.{h,cpp}.
//!
//! eikon: the preprocessor points at the theory engine that owns it with a
//! `Weak` (docs/porting.md, "Where Rust forces a difference"). The unused
//! typedef `NodeMap` is not ported, nor is tracing.

use std::rc::{Rc, Weak};

use crate::context::cdinsert_hashmap::CDInsertHashMap;
use crate::expr::metakind::metakind;
use crate::expr::term_context::{RtfTermContext, TermContext};
use crate::expr::term_context_stack::TCtxStack;
use crate::proof::conv_proof_generator::{TConvCachePolicy, TConvPolicy, TConvProofGenerator};
use crate::proof::conv_seq_proof_generator::TConvSeqProofGenerator;
use crate::proof::lazy_proof::LazyCDProof;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::trust_id::TrustId;
use crate::proof::trust_node::{TrustNode, TrustNodeKind};
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::term_formula_removal::RemoveTermFormulas;
use crate::theory::skolem_lemma::SkolemLemma;
use crate::theory::theory_engine::TheoryEngine;
use crate::util::hash::HashMap;
use crate::{Assert, Kind, Node, ProofRule, TNode};

type TppCache = CDInsertHashMap<(Node, u32), Node>;

/// The preprocessor used in TheoryEngine.
///
/// A summary of the steps taken by the method preprocess:
///
/// [1]
/// apply rewriter
/// [2]
/// TRAVERSE(
///   prerewrite:
///     apply term formula removal to the current node
///   postrewrite:
///     apply rewriter
///     apply ppRewrite
///       if changed
///         apply rewriter
///         REPEAT traversal
/// )
///
/// Note that the rewriter must be applied beforehand, since the rewriter may
/// rewrite a theory atom into a formula, e.g. quantifiers miniscoping. This
/// impacts what the inner traversal is applied to.
pub struct TheoryPreprocessor {
    base: EnvObj,
    /// Reference to owning theory engine
    d_engine: Weak<dyn TheoryEngine>,
    /// term formula removal cache
    ///
    /// This stores the results of theory preprocessing using the
    /// theoryPreprocess method, where the integer in the pair we hash on is
    /// the result of cacheVal of the rtf term context.
    d_cache: TppCache,
    /// The term formula remover
    d_tfr: RemoveTermFormulas,
    /// A term conversion proof generator storing preprocessing and rewriting
    /// steps, which is done until fixed point in the inner traversal of this
    /// class for theory atoms in step [2] above.
    d_tpg: Option<Rc<TConvProofGenerator>>,
    /// A term conversion proof generator storing rewriting steps, which is
    /// used for top-level rewriting before the preprocessing pass, step [1]
    /// above.
    d_tpgRew: Option<Rc<TConvProofGenerator>>,
    /// A term conversion sequence generator, which applies rewriting,
    /// (theory-preprocessing + rewriting + term formula removal), rewriting
    /// again in sequence, given by d_tpgRew and d_tpgRtf.
    d_tspg: Option<Rc<TConvSeqProofGenerator>>,
    /// A lazy proof, for additional lemmas.
    d_lp: Option<Rc<LazyCDProof>>,
    /// The remove term formula context, which computes hash values for term
    /// contexts.
    d_rtfc: Rc<RtfTermContext>,
}

impl TheoryPreprocessor {
    /// Constructs a theory preprocessor
    pub fn new(env: &Rc<Env>, engine: &Weak<dyn TheoryEngine>) -> Self {
        let base = EnvObj::new(env);
        let d_rtfc = Rc::new(RtfTermContext);
        let mut tpp = TheoryPreprocessor {
            d_engine: engine.clone(),
            d_cache: CDInsertHashMap::new(&base.userContext()),
            d_tfr: RemoveTermFormulas::new(env),
            d_tpg: None,
            d_tpgRew: None,
            d_tspg: None,
            d_lp: None,
            d_rtfc,
            base,
        };
        // proofs are enabled in the theory preprocessor regardless of the
        // proof mode
        if let Some(pnm) = env.getProofNodeManager() {
            let u = tpp.base.userContext();
            let rtfc: Rc<dyn TermContext> = tpp.d_rtfc.clone();
            let d_tpg = Rc::new(TConvProofGenerator::new(
                env,
                Some(&u),
                Some(TConvPolicy::FIXPOINT),
                Some(TConvCachePolicy::NEVER),
                Some("TheoryPreprocessor::preprocess_rewrite"),
                Some(&rtfc),
                None,
            ));
            let d_tpgRew = Rc::new(TConvProofGenerator::new(
                env,
                Some(&u),
                Some(TConvPolicy::ONCE),
                Some(TConvCachePolicy::NEVER),
                Some("TheoryPreprocessor::pprew"),
                None,
                None,
            ));
            tpp.d_lp = Some(Rc::new(LazyCDProof::new(
                &pnm,
                None,
                Some(&u),
                "TheoryPreprocessor::LazyCDProof",
                true,
                true,
            )));
            // Make the main term conversion sequence generator, which tracks
            // up to three conversions made in succession:
            // (1) rewriting
            // (2) (theory preprocessing+rewriting until fixed point)+term
            // formula removal+rewriting.
            let ts: Vec<Rc<dyn ProofGenerator>> = vec![d_tpgRew.clone(), d_tpg.clone()];
            tpp.d_tspg = Some(Rc::new(TConvSeqProofGenerator::new(
                &pnm,
                &ts,
                &u,
                Some("TheoryPreprocessor::sequence"),
            )));
            tpp.d_tpg = Some(d_tpg);
            tpp.d_tpgRew = Some(d_tpgRew);
        }
        tpp
    }

    /// Preprocesses the given assertion node. It returns a TrustNode of kind
    /// TrustNodeKind::REWRITE indicating the preprocessed form of node. It
    /// stores additional lemmas in newLemmas, which are trust nodes of kind
    /// TrustNodeKind::LEMMA. These correspond to e.g. lemmas corresponding
    /// to ITE removal. For each lemma in newLemmas, we add the corresponding
    /// skolem that the lemma defines.
    ///
    /// @param node The assertion to preprocess,
    /// @param newLemmas The lemmas to add to the set of assertions,
    /// @return The (REWRITE) trust node corresponding to rewritten node via
    /// preprocessing.
    pub fn preprocess(&self, node: &TNode, newLemmas: &mut Vec<SkolemLemma>) -> TrustNode {
        self.preprocessInternal(node, newLemmas, true)
    }

    /// Internal helper for preprocess, which also optionally preprocesses
    /// the new lemmas generated until a fixed point is reached based on
    /// argument procLemmas.
    fn preprocessInternal(
        &self,
        node: &TNode,
        newLemmas: &mut Vec<SkolemLemma>,
        procLemmas: bool,
    ) -> TrustNode {
        // In this method, all rewriting steps of node are stored in d_tpg.

        // We must rewrite before preprocessing, because some terms when
        // rewritten may introduce new terms that are not top-level and
        // require preprocessing. An example of this is
        // (forall ((x Int)) (and (tail L) (P x))) which rewrites to
        // (and (tail L) (forall ((x Int)) (P x))). The subterm (tail L) must
        // be preprocessed as a child here.
        let irNode = self.rewriteWithProof(&Node::from(node), self.d_tpgRew.as_ref(), true, 0);

        // run theory preprocessing
        let tpp = self.theoryPreprocess(&TNode::from(&irNode), newLemmas);
        let ppNode = tpp.getNode();

        if procLemmas {
            // Also must preprocess the new lemmas. This is especially
            // important for formulas containing witness terms whose bodies
            // are not in preprocessed form, as term formula removal
            // introduces new lemmas for these that require
            // theory-preprocessing.
            let mut i = 0;
            while i < newLemmas.len() {
                let cur = newLemmas[i].d_lemma.clone();
                newLemmas[i].d_lemma = self.preprocessLemmaInternal(&cur, newLemmas, false);
                i += 1;
            }
        }

        if *node == ppNode {
            // no change
            return TrustNode::null();
        }

        // Now, sequence the conversion steps if proofs are enabled.
        if let Some(tspg) = &self.d_tspg {
            // We have that:
            // node -> irNode via rewriting
            // irNode -> ppNode via theory-preprocessing + rewriting + tf
            // removal
            let cterms = [Node::from(node), irNode, ppNode];
            let tret = tspg.mkTrustRewriteSequence(&cterms);
            tret.debugCheckClosed(
                &self.base.options().borrow(),
                "tpp-debug",
                "TheoryPreprocessor::lemma_ret",
                true,
            );
            tret
        } else {
            TrustNode::mkTrustRewrite(&Node::from(node), &ppNode, None)
        }
    }

    /// Same as above, but transforms the proof of node into a proof of the
    /// preprocessed node and returns the LEMMA trust node.
    ///
    /// @param node The assertion to preprocess,
    /// @param newLemmas The lemmas to add to the set of assertions,
    /// @return The (LEMMA) trust node corresponding to the proof of the
    /// rewritten form of the proven field of node.
    pub fn preprocessLemma(&self, node: &TrustNode, newLemmas: &mut Vec<SkolemLemma>) -> TrustNode {
        self.preprocessLemmaInternal(node, newLemmas, true)
    }

    /// Internal helper for preprocessLemma, which also optionally
    /// preprocesses the new lemmas generated until a fixed point is reached
    /// based on argument procLemmas.
    fn preprocessLemmaInternal(
        &self,
        node: &TrustNode,
        newLemmas: &mut Vec<SkolemLemma>,
        procLemmas: bool,
    ) -> TrustNode {
        // what was originally proven
        let lemma = node.getProven();
        let tplemma = self.preprocessInternal(&TNode::from(&lemma), newLemmas, procLemmas);
        if tplemma.isNull() {
            // no change needed
            return node.clone();
        }
        Assert!(tplemma.getKind() == TrustNodeKind::REWRITE);
        // what it was preprocessed to
        let lemmap = tplemma.getNode();
        Assert!(lemmap != node.getProven());
        // process the preprocessing
        if self.isProofEnabled() {
            let lp = self.d_lp.as_ref().expect("the lazy proof for lemmas");
            // add the original proof to the lazy proof
            lp.addLazyStep_trusted(
                &node.getProven(),
                node.getGenerator().as_ref(),
                TrustId::THEORY_PREPROCESS_LEMMA,
                false,
                "LazyCDProof::addLazyStep",
                false,
            );
            // only need to do anything if lemmap changed in a non-trivial way
            if !CDProof::isSame(&TNode::from(&lemmap), &TNode::from(&lemma)) {
                lp.addLazyStep_trusted(
                    &tplemma.getProven(),
                    tplemma.getGenerator().as_ref(),
                    TrustId::THEORY_PREPROCESS,
                    true,
                    "TheoryEngine::lemma_pp",
                    false,
                );
                // ---------- from node -------------- from theory preprocess
                // lemma                lemma = lemmap
                // ------------------------------------------ EQ_RESOLVE
                // lemmap
                let pfChildren = [lemma, tplemma.getProven()];
                lp.addStep(
                    &lemmap,
                    ProofRule::EQ_RESOLVE,
                    &pfChildren,
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            }
        }
        let lp = self.d_lp.clone().map(|g| g as Rc<dyn ProofGenerator>);
        TrustNode::mkTrustLemma(&lemmap, lp.as_ref())
    }

    /// Get the term formula removal utility
    pub fn getRemoveTermFormulas(&self) -> &RemoveTermFormulas {
        &self.d_tfr
    }

    /// Runs theory specific preprocessing (Theory::ppRewrite) on the
    /// non-Boolean parts of the node.
    fn theoryPreprocess(&self, assertion: &TNode, newLemmas: &mut Vec<SkolemLemma>) -> TrustNode {
        // Map from (term, term context identifier) to the term that it was
        // theory-preprocessed to. This is used when the result of the current
        // node should be set to the final result of converting its
        // theory-preprocessed form.
        let mut wasPreprocessed: HashMap<(Node, u32), Node> = HashMap::default();
        let nm = self.base.nodeManager();
        let mut ctx = TCtxStack::new(&*self.d_rtfc);
        let mut processedChildren: Vec<bool> = Vec::new();
        ctx.pushInitial(&Node::from(assertion));
        processedChildren.push(false);
        let initial = ctx.getCurrent();
        while !ctx.empty() {
            let curr = ctx.getCurrent();
            let (node, nodeVal) = curr.clone();
            if self.d_cache.find(&curr).is_some() {
                ctx.pop();
                processedChildren.pop();
                // already computed
                continue;
            }
            // if we have yet to process children
            if !*processedChildren.last().unwrap() {
                // check if we should replace the current node by a Skolem
                let mut newLem = TrustNode::null();
                let mut inQuant = false;
                let mut inTerm = false;
                RtfTermContext::getFlags(nodeVal, &mut inQuant, &mut inTerm);
                Assert!(!inQuant);
                let currTrn = self
                    .d_tfr
                    .runCurrent(&TNode::from(&node), inTerm, &mut newLem);
                // if we replaced by a skolem, we do not recurse
                if !currTrn.isNull() {
                    let ret = currTrn.getNode();
                    // if this is the first time we've seen this term, we have
                    // a new lemma which we add to our vectors
                    if !newLem.isNull() {
                        newLemmas.push(SkolemLemma::new(newLem, ret.clone()));
                    }
                    // register the rewrite into the proof generator
                    if self.isProofEnabled() {
                        self.registerTrustedRewrite(&currTrn, self.d_tpg.as_ref(), true, nodeVal);
                    }
                    self.d_cache.insert(&curr, &ret);
                    continue;
                }
                let nchild = node.getNumChildren();
                if nchild > 0 {
                    if node.isClosure() {
                        // currently, we never do any term formula removal in
                        // quantifier bodies
                    } else {
                        // recurse if we have children
                        *processedChildren.last_mut().unwrap() = true;
                        for i in 0..nchild {
                            ctx.pushChild(&node, nodeVal, i);
                            processedChildren.push(false);
                        }
                        continue;
                    }
                }
            }
            // otherwise, we are now finished processing children, pop the
            // current node and compute the result
            ctx.pop();
            processedChildren.pop();
            // if this was preprocessed previously, we set our result to the
            // final form of the preprocessed form of this.
            if let Some(itw) = wasPreprocessed.get(&curr) {
                // we preprocessed it to something else, carry that
                let key = (itw.clone(), nodeVal);
                let result = self
                    .d_cache
                    .find(&key)
                    .map(|itc| itc.clone())
                    .expect("the preprocessed form was converted");
                self.d_cache.insert(&curr, &result);
                wasPreprocessed.remove(&curr);
                continue;
            }
            let mut ret = node.clone();
            let mut pret = node.clone();
            if !node.isClosure() && node.getNumChildren() > 0 {
                // if we have not already computed the result
                let mut newChildren: Vec<Node> = Vec::new();
                let mut childChanged = false;
                if node.getMetaKind() == metakind::PARAMETERIZED {
                    newChildren.push(node.getOperator());
                }
                // reconstruct from the children
                for i in 0..node.getNumChildren() {
                    // recompute the value of the child
                    let val = self.d_rtfc.computeValue(&node, nodeVal, i);
                    let currChild = (Node::from(&node[i]), val);
                    let newChild = self
                        .d_cache
                        .find(&currChild)
                        .map(|itc| itc.clone())
                        .expect("the child was converted");
                    Assert!(!newChild.isNull());
                    childChanged |= newChild != node[i];
                    newChildren.push(newChild);
                }
                // If changes, we reconstruct the node
                if childChanged {
                    ret = nm.mkNode(node.getKind(), &newChildren);
                }
                // Finish the conversion by rewriting. Notice that we must
                // consider this a pre-rewrite since we do not recursively
                // register the rewriting steps of subterms of rtfNode. For
                // example, if this step rewrites (not A) ---> B, then if
                // registered a pre-rewrite, it will apply when reconstructing
                // proofs via d_tpg. However, if it is a post-rewrite it will
                // fail to apply if another call to this class registers
                // A -> C, in which case (not C) will be returned instead of B
                // (see issue 6754).
                pret = self.rewriteWithProof(&ret, self.d_tpg.as_ref(), false, nodeVal);
            }
            // if we did not rewrite above, we are ready to theory preprocess
            if pret == ret {
                pret = self.preprocessWithProof(&ret, newLemmas, nodeVal);
            }
            // if we changed due to rewriting or preprocessing, we traverse
            // again
            if pret != ret {
                // must restart
                ctx.push(&node, nodeVal);
                processedChildren.push(true);
                ctx.push(&pret, nodeVal);
                processedChildren.push(false);
                wasPreprocessed.insert(curr, pret);
                continue;
            }
            // cache
            self.d_cache.insert(&curr, &ret);
        }
        let result = self
            .d_cache
            .find(&initial)
            .map(|itc| itc.clone())
            .expect("the assertion was converted");
        let tpg = self.d_tpg.clone().map(|g| g as Rc<dyn ProofGenerator>);
        TrustNode::mkTrustRewrite(&Node::from(assertion), &result, tpg.as_ref())
    }

    /// Rewrite with proof, which stores a REWRITE step in pg if necessary
    /// and returns the rewritten form of term.
    ///
    /// @param term The term to rewrite
    /// @param pg The proof generator to register to
    /// @param isPre Whether the rewrite is a pre-rewrite
    /// @param tctx The term context identifier we should store the proof in
    /// pg
    fn rewriteWithProof(
        &self,
        term: &Node,
        pg: Option<&Rc<TConvProofGenerator>>,
        isPre: bool,
        tctx: u32,
    ) -> Node {
        let termr = self.base.rewrite(&TNode::from(term));
        // store rewrite step if tracking proofs and it rewrites
        if self.isProofEnabled() {
            // may rewrite the same term more than once, thus check
            // hasRewriteStep
            if termr != *term {
                pg.expect("a proof generator when proofs are enabled")
                    .addRewriteStep_rule(
                        term,
                        &termr,
                        ProofRule::MACRO_REWRITE,
                        &[],
                        std::slice::from_ref(term),
                        Some(isPre),
                        Some(tctx),
                    );
            }
        }
        termr
    }

    /// Preprocess with proof, which calls the appropriate ppRewrite method,
    /// stores the corresponding rewrite step in d_tpg if necessary and
    /// returns the preprocessed and rewritten form of term. It should be the
    /// case that term is already in rewritten form.
    fn preprocessWithProof(&self, term: &Node, lems: &mut Vec<SkolemLemma>, tctx: u32) -> Node {
        // Important that it is in rewritten form, to ensure that the rewrite
        // steps recorded in d_tpg are functional. In other words, there
        // should not be steps from the same term to multiple rewritten forms,
        // which would be the case if we registered a preprocessing step for a
        // non-rewritten term.
        Assert!(*term == self.base.rewrite(&TNode::from(term)));
        // We never call ppRewrite on equalities here, since equalities have a
        // special status. In particular, notice that theory preprocessing can
        // be called on all formulas asserted to theory engine, including
        // those generated as new literals appearing in lemmas. Calling
        // ppRewrite on equalities is incompatible with theory combination
        // where a split on equality requested by a theory could be
        // preprocessed to something else, thus making theory combination
        // either non-terminating or result in solution soundness. Notice that
        // an alternative solution is to ensure that certain lemmas (e.g.
        // splits from theory combination) can never have theory preprocessing
        // applied to them. However, it is more uniform to say that theory
        // preprocessing is applied to all formulas. This makes it so that
        // e.g. theory solvers do not need to specify whether they want their
        // lemmas to be theory-preprocessed or not.
        if term.getKind() == Kind::EQUAL {
            return term.clone();
        }
        // call ppRewrite for the given theory
        let mut newLems: Vec<SkolemLemma> = Vec::new();
        let trn = self.engine().ppRewrite(&TNode::from(term), &mut newLems);
        lems.extend(newLems);
        if trn.isNull() {
            // no change, return
            return term.clone();
        }
        let termr = trn.getNode();
        Assert!(*term != termr);
        if self.isProofEnabled() {
            self.registerTrustedRewrite(&trn, self.d_tpg.as_ref(), false, tctx);
        }
        // Rewrite again here, which notice is a *pre* rewrite.
        self.rewriteWithProof(&termr, self.d_tpg.as_ref(), true, tctx)
    }

    /// Proofs enabled
    fn isProofEnabled(&self) -> bool {
        self.d_tpg.is_some()
    }

    /// Register rewrite trn based on trust node into term conversion
    /// generator pg, which uses THEORY_PREPROCESS as a step if no proof
    /// generator is provided in trn.
    ///
    /// @param trn The REWRITE trust node
    /// @param pg The proof generator to register to
    /// @param isPre Whether the rewrite is a pre-rewrite
    /// @param tctx The term context identifier we should store the proof in
    /// pg
    fn registerTrustedRewrite(
        &self,
        trn: &TrustNode,
        pg: Option<&Rc<TConvProofGenerator>>,
        isPre: bool,
        tctx: u32,
    ) {
        if !self.isProofEnabled() || trn.isNull() {
            return;
        }
        Assert!(trn.getKind() == TrustNodeKind::REWRITE);
        let eq = trn.getProven();
        let term = Node::from(&eq[0]);
        let termr = Node::from(&eq[1]);
        let generator = trn.getGenerator();
        if generator.is_some() {
            trn.debugCheckClosed(
                &self.base.options().borrow(),
                "tpp-debug",
                "TheoryPreprocessor::preprocessWithProof",
                true,
            );
        }
        // always use term context hash 0 (default)
        pg.expect("a proof generator when proofs are enabled")
            .addRewriteStep(
                &term,
                &termr,
                generator.as_ref(),
                Some(isPre),
                Some(TrustId::THEORY_PREPROCESS),
                Some(true),
                Some(tctx),
            );
    }

    fn engine(&self) -> Rc<dyn TheoryEngine> {
        self.d_engine
            .upgrade()
            .expect("the theory engine must outlive its preprocessor")
    }
}
