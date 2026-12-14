//! Port of src/preprocessing/passes/static_rewrite.{h,cpp}.
//!
//! The static rewrite preprocessing pass.

use std::rc::Rc;

use crate::expr::metakind::metakind;
use crate::preprocessing::assertion_pipeline::AssertionPipeline;
use crate::preprocessing::preprocessing_pass::{
    PreprocessingPass, PreprocessingPass_data, PreprocessingPassResult,
};
use crate::preprocessing::preprocessing_pass_context::PreprocessingPassContext;
use crate::proof::conv_proof_generator::{TConvCachePolicy, TConvPolicy, TConvProofGenerator};
use crate::proof::proof_generator::ProofGenerator;
use crate::proof::trust_id::TrustId;
use crate::proof::trust_node::TrustNode;
use crate::util::hash::{HashMap, HashSet};
use crate::{Assert, Node, TNode};

/// Implements the preprocessing pass for calling ppStaticRewrite on all terms
/// in the input. This is required to be a preprocessing pass since it is not
/// recommended that ppRewrite is called on equalities generated in lemmas (e.g.
/// it may interfere with equality splitting in theory combination).
pub struct StaticRewrite {
    base: PreprocessingPass_data,
    /// A term conversion proof generator
    d_tpg: Option<Rc<TConvProofGenerator>>,
}

impl StaticRewrite {
    pub fn new(preprocContext: &Rc<PreprocessingPassContext>) -> Self {
        let base = PreprocessingPass_data::new(preprocContext, "static-rewrite");
        let mut d_tpg = None;
        if base.base.options().borrow().smt().produceProofs {
            d_tpg = Some(Rc::new(TConvProofGenerator::new(
                &base.base.env(),
                Some(&base.base.userContext()),
                Some(TConvPolicy::FIXPOINT),
                Some(TConvCachePolicy::NEVER),
                Some("StaticRewrite::tpg"),
                None,
                None,
            )));
        }
        Self { base, d_tpg }
    }

    /// Rewrite the assertion based on rewriting equalities based on theory
    /// specific rewriting.
    /// An example is removing arithmetic equalities via:
    ///   (= x y) ---> (and (>= x y) (<= x y))
    /// Returns the trust node corresponding to the rewrite.
    fn rewriteAssertion(&self, n: &TNode) -> TrustNode {
        let nm = self.base.base.nodeManager();
        let te = self.base.preprocContext().getTheoryEngine();
        let mut visited: HashMap<TNode, Node> = HashMap::default();
        let mut rewrittenTo: HashMap<TNode, Node> = HashMap::default();
        // to ensure all nodes are ref counted
        let mut keep: HashSet<Node> = HashSet::default();
        let mut visit: Vec<TNode> = Vec::new();
        visit.push(n.clone());
        loop {
            let cur = visit.last().expect("a node to visit").clone();

            match visited.get(&cur).cloned() {
                None => {
                    if cur.getNumChildren() == 0 {
                        visit.pop();
                        visited.insert(cur.clone(), Node::from(&cur));
                    } else {
                        visited.insert(cur.clone(), Node::null());
                        visit.extend(cur.begin().cloned());
                    }
                }
                Some(v) if v.isNull() => {
                    if let Some(to) = rewrittenTo.get(&cur).cloned() {
                        // rewritten form is the rewritten form of what it was rewritten to
                        let toT = TNode::from(&to);
                        Assert!(visited.contains_key(&toT));
                        let r = visited[&toT].clone();
                        visited.insert(cur.clone(), r);
                        visit.pop();
                        if visit.is_empty() {
                            break;
                        }
                        continue;
                    }
                    let mut ret = Node::from(&cur);
                    let mut childChanged = false;
                    let mut children: Vec<Node> = Vec::new();
                    if cur.getMetaKind() == metakind::PARAMETERIZED {
                        children.push(cur.getOperator());
                    }
                    for cn in cur.begin() {
                        let it = visited.get(cn);
                        Assert!(it.is_some());
                        let it = it.expect("a visited child");
                        Assert!(!it.isNull());
                        childChanged = childChanged || *cn != **it;
                        children.push(it.clone());
                    }
                    if childChanged {
                        ret = nm.mkNode(cur.getKind(), &children);
                        keep.insert(ret.clone());
                    }
                    let mut wasRewritten = false;
                    // For example, (= x y) ---> (and (>= x y) (<= x y))
                    let trn = te.ppStaticRewrite(&TNode::from(&ret));
                    // can make proof producing by using proof generator from trn
                    if !trn.isNull() && trn.getNode() != ret {
                        wasRewritten = true;
                        let retr = trn.getNode();
                        keep.insert(retr.clone());
                        rewrittenTo.insert(cur.clone(), retr.clone());
                        rewrittenTo.insert(TNode::from(&ret), retr.clone());
                        visit.push(TNode::from(&retr));
                        if let Some(tpg) = &self.d_tpg {
                            tpg.addRewriteStep(
                                &ret,
                                &trn.getNode(),
                                trn.getGenerator().as_ref(),
                                Some(false),
                                Some(TrustId::PP_STATIC_REWRITE),
                                None,
                                None,
                            );
                        }
                    }
                    if !wasRewritten {
                        visit.pop();
                        visited.insert(cur.clone(), ret);
                    }
                }
                Some(_) => {
                    visit.pop();
                }
            }
            if visit.is_empty() {
                break;
            }
        }
        Assert!(visited.contains_key(n));
        Assert!(!visited[n].isNull());
        let ret = visited[n].clone();
        if ret == *n {
            return TrustNode::null();
        }
        // use the term conversion proof generator if it exists
        let tpg = self.d_tpg.clone().map(|g| g as Rc<dyn ProofGenerator>);
        TrustNode::mkTrustRewrite(&Node::from(n), &ret, tpg.as_ref())
    }
}

impl PreprocessingPass for StaticRewrite {
    fn PreprocessingPass_data(&self) -> &PreprocessingPass_data {
        &self.base
    }

    fn applyInternal(&self, assertions: &mut AssertionPipeline) -> PreprocessingPassResult {
        // apply ppRewrite to all equalities in assertions
        for i in 0..assertions.size() {
            let assertion = assertions[i].clone();
            let trn = self.rewriteAssertion(&TNode::from(&assertion));
            if !trn.isNull() {
                // replace based on the trust node
                assertions.replaceTrusted(i, &trn, None);
                if assertions.isInConflict() {
                    return PreprocessingPassResult::CONFLICT;
                }
            }
        }
        PreprocessingPassResult::NO_CONFLICT
    }
}
