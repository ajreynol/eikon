//! Port of src/theory/builtin/theory_builtin_rewriter.{h,cpp}.
//!
//! Rewriting of builtin terms, including witnesses and symbolic indexed
//! applications. Trace output is omitted, as in the safe build.

use crate::expr::elim_shadow_converter::ElimShadowNodeConverter;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm::hasSubterm;
use crate::expr::node_manager::NodeManager;
use crate::theory::builtin::generic_op::GenericOp;
use crate::theory::theory_rewriter::*;
use crate::{Assert, Kind};

pub struct TheoryBuiltinRewriter {
    pub base: TheoryRewriter_data,
}

impl TheoryBuiltinRewriter {
    pub fn new(nm: &NodeManager) -> Self {
        Self {
            base: TheoryRewriter_data::new(nm),
        }
    }

    pub fn doRewrite(&self, node: &TNode) -> RewriteResponse {
        match node.getKind() {
            Kind::WITNESS => return RewriteResponse::new(REWRITE_DONE, self.rewriteWitness(node)),
            Kind::APPLY_INDEXED_SYMBOLIC => {
                let rnode = Self::rewriteApplyIndexedSymbolic(node);
                if *rnode != *node {
                    return RewriteResponse::new(REWRITE_AGAIN_FULL, rnode);
                }
            }
            _ => {}
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(node))
    }

    pub fn rewriteWitness(&self, node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::WITNESS);
        if node[1].getKind() == Kind::EQUAL {
            for i in 0..2 {
                if node[1][i] == node[0][0]
                    && !hasSubterm(&node[1][1 - i], &node[0][0], None)
                    && node[1][i].getType(None) == node[0][0].getType(None)
                {
                    return Node::from(&node[1][1 - i]);
                }
            }
        } else if node[1] == node[0][0] {
            return self.nodeManager().mkConst(&true);
        } else if node[1].getKind() == Kind::NOT && node[1][0] == node[0][0] {
            return self.nodeManager().mkConst(&false);
        }
        ElimShadowNodeConverter::eliminateShadow(&Node::from(node))
    }

    /// Concretize a symbolic indexed application when all children are constant.
    pub fn rewriteApplyIndexedSymbolic(node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::APPLY_INDEXED_SYMBOLIC);
        Assert!(node.getNumChildren() > 1);
        for nc in node {
            if !nc.isConst() {
                return Node::from(node);
            }
        }
        GenericOp::getConcreteApp(&Node::from(node))
    }
}

impl TheoryRewriter for TheoryBuiltinRewriter {
    fn TheoryRewriter_data(&self) -> &TheoryRewriter_data {
        &self.base
    }
    fn preRewrite(&self, node: &TNode) -> RewriteResponse {
        self.doRewrite(node)
    }
    fn postRewrite(&self, node: &TNode) -> RewriteResponse {
        self.doRewrite(node)
    }
}
