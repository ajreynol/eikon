//! Port of src/theory/theory_rewriter.{h,cpp}.
//!
//! The theory rewriter interface, without proof production. Not yet ported:
//! TrustRewriteResponse and the WithProof methods, which wait for proof
//! generators. Named rewrite dispatch and registration are ported for UF,
//! BV, arithmetic, strings, arrays, sets, datatypes, quantifiers and independent Boolean rules; the remaining
//! implementations wait.
//! The class and its data follow the inheritance convention in docs/porting.md.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::fmt;
use std::rc::Rc;

use crate::ProofRewriteRule;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::smt::logic_exception::SafeLogicException;
use crate::theory::rewriter::Rewriter;
use crate::theory::theory_id::TheoryId;
use crate::throw;

#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum TheoryRewriteCtx {
    PRE_DSL,
    DSL_SUBCALL,
    POST_DSL,
}

impl fmt::Display for TheoryRewriteCtx {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum RewriteStatus {
    REWRITE_DONE,
    REWRITE_AGAIN,
    REWRITE_AGAIN_FULL,
}
pub use RewriteStatus::*;

impl fmt::Display for RewriteStatus {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            REWRITE_DONE => "DONE",
            REWRITE_AGAIN => "AGAIN",
            REWRITE_AGAIN_FULL => "AGAIN_FULL",
        })
    }
}

pub struct RewriteResponse {
    pub d_status: RewriteStatus,
    pub d_node: Node,
}

impl RewriteResponse {
    pub fn new(status: RewriteStatus, n: Node) -> Self {
        Self {
            d_status: status,
            d_node: n,
        }
    }
}

pub struct TheoryRewriter_data {
    pub d_nm: Rc<NodeManager>,
    d_pfTheoryRewrites: RefCell<BTreeMap<TheoryRewriteCtx, Vec<ProofRewriteRule>>>,
}

impl TheoryRewriter_data {
    pub fn new(nm: &NodeManager) -> Self {
        Self {
            d_nm: nm.this(),
            d_pfTheoryRewrites: RefCell::default(),
        }
    }
}

pub trait TheoryRewriter {
    fn TheoryRewriter_data(&self) -> &TheoryRewriter_data;
    fn registerRewrites(&self, _rewriter: &Rewriter) {}
    fn postRewrite(&self, node: &TNode) -> RewriteResponse;
    fn preRewrite(&self, node: &TNode) -> RewriteResponse;
    fn rewriteEqualityExt(&self, node: &Node) -> Node {
        node.clone()
    }
    fn expandDefinition(&self, _node: &Node) -> Node {
        Node::null()
    }
    fn rewriteViaRule(&self, _id: ProofRewriteRule, n: &Node) -> Node {
        n.clone()
    }
    fn findRule(&self, a: &Node, b: &Node, ctx: TheoryRewriteCtx) -> ProofRewriteRule {
        let rules = self
            .TheoryRewriter_data()
            .d_pfTheoryRewrites
            .borrow_mut()
            .entry(ctx)
            .or_default()
            .clone();
        for r in rules {
            if self.rewriteViaRule(r, a) == *b {
                return r;
            }
        }
        ProofRewriteRule::NONE
    }
    fn registerProofRewriteRule(&self, id: ProofRewriteRule, ctx: TheoryRewriteCtx) {
        let mut rules = self.TheoryRewriter_data().d_pfTheoryRewrites.borrow_mut();
        rules.entry(ctx).or_default().push(id);
        if ctx == TheoryRewriteCtx::DSL_SUBCALL {
            rules.entry(TheoryRewriteCtx::PRE_DSL).or_default().push(id);
        }
    }
    fn nodeManager(&self) -> &NodeManager {
        &self.TheoryRewriter_data().d_nm
    }
}

pub struct NoOpTheoryRewriter {
    pub base: TheoryRewriter_data,
    d_tid: TheoryId,
}

impl NoOpTheoryRewriter {
    pub fn new(nm: &NodeManager, tid: TheoryId) -> Self {
        Self {
            base: TheoryRewriter_data::new(nm),
            d_tid: tid,
        }
    }
}

impl TheoryRewriter for NoOpTheoryRewriter {
    fn TheoryRewriter_data(&self) -> &TheoryRewriter_data {
        &self.base
    }
    fn postRewrite(&self, node: &TNode) -> RewriteResponse {
        RewriteResponse::new(REWRITE_DONE, Node::from(node))
    }
    fn preRewrite(&self, _node: &TNode) -> RewriteResponse {
        throw!(SafeLogicException::new(format!(
            "The theory {} is disabled in this configuration, but got a constraint in that theory.",
            self.d_tid
        )))
    }
}
