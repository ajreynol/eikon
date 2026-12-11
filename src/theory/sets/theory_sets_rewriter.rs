//! Port of src/theory/sets/theory_sets_rewriter.{h,cpp}.
//!
//! Safe-mode set rewriting. d_cardEnabled and d_relsEnabled are always false:
//! cardinality terms, which finite model finding builds internally, are left
//! unchanged. Relations, complement, comprehension, and the operators taking
//! functions are excluded by safe mode, with their helper methods. Tracing is
//! omitted. Trait overrides are grouped together, in their source order.

use std::collections::BTreeSet;

use crate::expr::emptyset::EmptySet;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::theory::sets::normal_form::NormalForm;
use crate::theory::theory_rewriter::*;
use crate::{Assert, DebugUnhandled, Kind, ProofRewriteRule};

pub struct TheorySetsRewriter {
    pub base: TheoryRewriter_data,
}

impl TheorySetsRewriter {
    pub fn new(nm: &NodeManager) -> Self {
        let ret = Self {
            base: TheoryRewriter_data::new(nm),
        };
        ret.registerProofRewriteRule(ProofRewriteRule::SETS_EVAL_OP, TheoryRewriteCtx::POST_DSL);
        ret
    }

    /// Rewrite an equality using the ordinary post-rewrite rules.
    pub fn rewriteEquality(&self, equality: &TNode) -> Node {
        self.postRewrite(equality).d_node
    }

    fn checkConstantMembership(&self, elementTerm: &TNode, setTerm: &TNode) -> bool {
        if setTerm.getKind() == Kind::SET_EMPTY {
            return false;
        }
        if setTerm.getKind() == Kind::SET_SINGLETON {
            return *elementTerm == setTerm[0];
        }
        Assert!(
            setTerm.getKind() == Kind::SET_UNION && setTerm[0].getKind() == Kind::SET_SINGLETON
        );
        *elementTerm == setTerm[0][0] || self.checkConstantMembership(elementTerm, &setTerm[1])
    }

    /// Rewrite membership in a union, intersection, or difference into a
    /// Boolean combination of memberships in its operands.
    pub fn rewriteMembershipBinaryOp(&self, node: &Node) -> Node {
        Assert!(node.getKind() == Kind::SET_MEMBER);
        Assert!(matches!(
            node[1].getKind(),
            Kind::SET_UNION | Kind::SET_INTER | Kind::SET_MINUS
        ));
        let nm = self.nodeManager();
        let mut children = Vec::new();
        for i in 0..node[1].getNumChildren() {
            let mut nc = nm.mkNode(Kind::SET_MEMBER, (&node[0], &node[1][i]));
            if node[1].getKind() == Kind::SET_MINUS && i == 1 {
                nc = nc.negate();
            }
            children.push(nc);
        }
        nm.mkNode(
            if node[1].getKind() == Kind::SET_UNION {
                Kind::OR
            } else {
                Kind::AND
            },
            &children,
        )
    }
}

impl TheoryRewriter for TheorySetsRewriter {
    fn TheoryRewriter_data(&self) -> &TheoryRewriter_data {
        &self.base
    }

    fn rewriteViaRule(&self, id: ProofRewriteRule, n: &Node) -> Node {
        if id == ProofRewriteRule::SETS_EVAL_OP {
            if n.getNumChildren() != 2 || !n[0].isConst() || !n[1].isConst() {
                return Node::null();
            }
            let k = n.getKind();
            if matches!(k, Kind::SET_INTER | Kind::SET_MINUS | Kind::SET_UNION) {
                let left = NormalForm::getElementsFromNormalConstant(&n[0]);
                let right = NormalForm::getElementsFromNormalConstant(&n[1]);
                let newSet: BTreeSet<Node> = match k {
                    Kind::SET_INTER => left.intersection(&right).cloned().collect(),
                    Kind::SET_MINUS => left.difference(&right).cloned().collect(),
                    _ => left.union(&right).cloned().collect(),
                };
                return NormalForm::elementsToSet(&newSet, &n.getType(None));
            }
        }
        Node::null()
    }

    fn postRewrite(&self, node: &TNode) -> RewriteResponse {
        let nm = self.nodeManager();
        if node.isConst() {
            return RewriteResponse::new(REWRITE_DONE, Node::from(node));
        }
        match node.getKind() {
            Kind::SET_MEMBER => {
                if node[0].isConst() && node[1].isConst() {
                    let S = (*self.preRewrite(&node[1]).d_node).clone();
                    let isMember = self.checkConstantMembership(&node[0], &S);
                    return RewriteResponse::new(REWRITE_DONE, nm.mkConst(&isMember));
                } else if node[1].getKind() == Kind::SET_EMPTY {
                    return RewriteResponse::new(REWRITE_DONE, nm.mkConst(&false));
                } else if node[1].getKind() == Kind::SET_SINGLETON {
                    return RewriteResponse::new(
                        REWRITE_AGAIN_FULL,
                        nm.mkNode(Kind::EQUAL, (&node[0], &node[1][0])),
                    );
                } else if matches!(
                    node[1].getKind(),
                    Kind::SET_UNION | Kind::SET_INTER | Kind::SET_MINUS
                ) {
                    let ret = self.rewriteMembershipBinaryOp(&Node::from(node));
                    return RewriteResponse::new(REWRITE_AGAIN_FULL, ret);
                }
            }
            Kind::SET_SUBSET => {
                DebugUnhandled!("TheorySets::postRewrite: subset is handled in preRewrite");
                let A = node[0].clone();
                let B = node[1].clone();
                let union = nm.mkNode(Kind::SET_UNION, (&A, &B));
                return RewriteResponse::new(
                    REWRITE_AGAIN_FULL,
                    nm.mkNode(Kind::EQUAL, (&union, &B)),
                );
            }
            Kind::EQUAL => {
                if node[0] == node[1] {
                    return RewriteResponse::new(REWRITE_DONE, nm.mkConst(&true));
                } else if node[0].isConst() && node[1].isConst() {
                    return RewriteResponse::new(REWRITE_DONE, nm.mkConst(&false));
                } else if node[0] > node[1] {
                    let newNode = nm.mkNode(node.getKind(), (&node[1], &node[0]));
                    return RewriteResponse::new(REWRITE_DONE, newNode);
                }
            }
            Kind::SET_MINUS => {
                if node[0] == node[1] {
                    let newNode = nm.mkConst(&EmptySet::new(&node[0].getType(None)));
                    return RewriteResponse::new(REWRITE_DONE, newNode);
                } else if node[0].getKind() == Kind::SET_EMPTY
                    || node[1].getKind() == Kind::SET_EMPTY
                {
                    return RewriteResponse::new(REWRITE_AGAIN, Node::from(&node[0]));
                } else if node[0].isConst() && node[1].isConst() {
                    let newNode =
                        self.rewriteViaRule(ProofRewriteRule::SETS_EVAL_OP, &Node::from(node));
                    Assert!(newNode.isConst());
                    return RewriteResponse::new(REWRITE_DONE, newNode);
                }
            }
            Kind::SET_INTER => {
                if node[0] == node[1] || node[0].getKind() == Kind::SET_EMPTY {
                    return RewriteResponse::new(REWRITE_AGAIN, Node::from(&node[0]));
                } else if node[1].getKind() == Kind::SET_EMPTY {
                    return RewriteResponse::new(REWRITE_AGAIN, Node::from(&node[1]));
                } else if node[0].isConst() && node[1].isConst() {
                    let newNode =
                        self.rewriteViaRule(ProofRewriteRule::SETS_EVAL_OP, &Node::from(node));
                    Assert!(newNode.isConst() && newNode.getType(None) == node.getType(None));
                    return RewriteResponse::new(REWRITE_DONE, newNode);
                } else if node[0] > node[1] {
                    let newNode = nm.mkNode(node.getKind(), (&node[1], &node[0]));
                    return RewriteResponse::new(REWRITE_DONE, newNode);
                }
            }
            Kind::SET_UNION => {
                if node[0] == node[1] {
                    return RewriteResponse::new(REWRITE_AGAIN, Node::from(&node[0]));
                } else if node[0].getKind() == Kind::SET_EMPTY {
                    return RewriteResponse::new(REWRITE_AGAIN, Node::from(&node[1]));
                } else if node[1].getKind() == Kind::SET_EMPTY {
                    return RewriteResponse::new(REWRITE_AGAIN, Node::from(&node[0]));
                } else if node[0].isConst() && node[1].isConst() {
                    let newNode =
                        self.rewriteViaRule(ProofRewriteRule::SETS_EVAL_OP, &Node::from(node));
                    Assert!(newNode.isConst());
                    return RewriteResponse::new(REWRITE_DONE, newNode);
                } else if node[0] > node[1] {
                    let newNode = nm.mkNode(node.getKind(), (&node[1], &node[0]));
                    return RewriteResponse::new(REWRITE_DONE, newNode);
                }
            }
            // Safe mode fixes d_cardEnabled to false, including for set.card
            // terms introduced internally by bounded integer reasoning.
            Kind::SET_CARD => return RewriteResponse::new(REWRITE_DONE, Node::from(node)),
            Kind::SET_CHOOSE => {
                if node[0].getKind() == Kind::SET_SINGLETON {
                    return RewriteResponse::new(REWRITE_AGAIN, Node::from(&node[0][0]));
                }
            }
            Kind::SET_IS_EMPTY => {
                let empty = nm.mkConst(&EmptySet::new(&node[0].getType(None)));
                let eq = nm.mkNode(Kind::EQUAL, (&node[0], &empty));
                return RewriteResponse::new(REWRITE_AGAIN, eq);
            }
            Kind::SET_IS_SINGLETON => {
                let nk = node[0].getKind();
                if nk == Kind::SET_EMPTY {
                    return RewriteResponse::new(REWRITE_DONE, nm.mkConst(&false));
                }
                if nk == Kind::SET_SINGLETON {
                    return RewriteResponse::new(REWRITE_DONE, nm.mkConst(&true));
                }
                let choose = nm.mkNode(Kind::SET_CHOOSE, &node[0]);
                let singleton = nm.mkNode(Kind::SET_SINGLETON, &choose);
                return RewriteResponse::new(
                    REWRITE_AGAIN_FULL,
                    nm.mkNode(Kind::EQUAL, (&node[0], &singleton)),
                );
            }
            _ => {}
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(node))
    }

    fn preRewrite(&self, node: &TNode) -> RewriteResponse {
        let nm = self.nodeManager();
        let k = node.getKind();
        if k == Kind::EQUAL {
            if node[0] == node[1] {
                return RewriteResponse::new(REWRITE_DONE, nm.mkConst(&true));
            }
        } else if k == Kind::SET_INSERT {
            let singleton = nm.mkNode(Kind::SET_SINGLETON, &node[0]);
            let ret = nm.mkNode(Kind::SET_UNION, (&singleton, &node[1]));
            return RewriteResponse::new(REWRITE_AGAIN, ret);
        } else if k == Kind::SET_SUBSET {
            let union = nm.mkNode(Kind::SET_UNION, (&node[0], &node[1]));
            return RewriteResponse::new(REWRITE_AGAIN, nm.mkNode(Kind::EQUAL, (&union, &node[1])));
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(node))
    }
}
