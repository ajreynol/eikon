//! Port of src/theory/booleans/theory_bool_rewriter.{h,cpp}.
//!
//! Ported: ordinary pre/post rewriting and its helpers. Not yet ported:
//! proof-rule registration, rewriteViaRule, computeNnfNorm and getBvInvertSolve,
//! which wait for the proof rules, proof generators and bit-vector inverter.
//! Trace output is omitted, as in the safe build.

use crate::expr::node::{Node, TNode};
use crate::expr::node_builder::NodeBuilder;
use crate::expr::node_manager::NodeManager;
use crate::expr::node_value::NodeValue;
use crate::theory::theory_rewriter::*;
use crate::util::hash::HashSet;
use crate::{Assert, Kind};

pub struct TheoryBoolRewriter {
    pub base: TheoryRewriter_data,
    d_true: Node,
    d_false: Node,
}

impl TheoryBoolRewriter {
    pub fn new(nm: &NodeManager) -> Self {
        Self {
            base: TheoryRewriter_data::new(nm),
            d_true: nm.mkConst(&true),
            d_false: nm.mkConst(&false),
        }
    }

    fn flattenNode(&self, n: &TNode, trivialNode: &TNode, skipNode: &TNode) -> RewriteResponse {
        let mut visited = HashSet::default();
        visited.insert(skipNode.clone());
        let mut toProcess = vec![n.clone()];
        let k = n.getKind();
        let mut childList = Vec::new();
        let mut i = 0;
        while i < toProcess.len() {
            let current = toProcess[i].clone();
            for child in &current {
                if visited.contains(child) {
                    continue;
                } else if child == trivialNode {
                    return RewriteResponse::new(REWRITE_DONE, Node::from(trivialNode));
                } else {
                    visited.insert(child.clone());
                    if child.getKind() == k {
                        toProcess.push(child.clone());
                    } else {
                        childList.push(child.clone());
                    }
                }
            }
            i += 1;
        }
        if childList.is_empty() {
            return RewriteResponse::new(REWRITE_DONE, Node::from(skipNode));
        }
        if childList.len() == 1 {
            return RewriteResponse::new(REWRITE_AGAIN, Node::from(&childList[0]));
        }
        let nm = self.nodeManager();
        if childList.len() < NodeValue::MAX_CHILDREN as usize {
            RewriteResponse::new(REWRITE_DONE, nm.mkNode(k, &childList))
        } else {
            Assert!(
                childList.len()
                    < NodeValue::MAX_CHILDREN as usize * NodeValue::MAX_CHILDREN as usize
            );
            let mut nb = NodeBuilder::new(nm, Some(k));
            for chunk in childList.chunks(NodeValue::MAX_CHILDREN as usize) {
                let _ = &mut nb << &nm.mkNode(k, chunk);
            }
            RewriteResponse::new(REWRITE_DONE, nb.constructNode())
        }
    }

    fn makeNegation(&self, n: &TNode) -> Node {
        let mut n = n.clone();
        let mut even = false;
        while n.getKind() == Kind::NOT {
            n = n[0].clone();
            even = !even;
        }
        if even {
            Node::from(&n)
        } else if n.isConst() {
            self.nodeManager().mkConst(&!*n.getConst::<bool>())
        } else {
            n.notNode()
        }
    }

    fn rewriteViaEqConstEq(&self, n: &TNode) -> Node {
        if n[0].getKind() == Kind::EQUAL && n[1].getKind() == Kind::EQUAL {
            let mut t = TNode::default();
            let mut c = TNode::default();
            if n[0][0].isConst() {
                c = n[0][0].clone();
                t = n[0][1].clone();
            } else if n[0][1].isConst() {
                c = n[0][1].clone();
                t = n[0][0].clone();
            }
            let mut matchesForm = false;
            let mut constantsEqual = false;
            if !c.isNull() {
                if n[1][0] == t && n[1][1].isConst() {
                    matchesForm = true;
                    constantsEqual = n[1][1] == c;
                } else if n[1][1] == t && n[1][0].isConst() {
                    matchesForm = true;
                    constantsEqual = n[1][0] == c;
                }
            }
            if matchesForm {
                if constantsEqual {
                    return self.d_true.clone();
                }
                Assert!(!t.getType(None).isCardinalityLessThan(2));
                return n[0].notNode().andNode(&n[1].notNode());
            }
        }
        Node::null()
    }
}

impl Drop for TheoryBoolRewriter {
    fn drop(&mut self) {
        drop(std::mem::take(&mut self.d_false));
        drop(std::mem::take(&mut self.d_true));
    }
}

fn equalityParity(a: &TNode, b: &TNode) -> u32 {
    if a == b {
        1
    } else if a.getKind() == Kind::NOT && a[0] == *b {
        2
    } else if b.getKind() == Kind::NOT && b[0] == *a {
        3
    } else {
        0
    }
}

// Keep the separate complement cases in cvc5's order.
#[allow(clippy::if_same_then_else)]
impl TheoryRewriter for TheoryBoolRewriter {
    fn TheoryRewriter_data(&self) -> &TheoryRewriter_data {
        &self.base
    }
    fn postRewrite(&self, node: &TNode) -> RewriteResponse {
        self.preRewrite(node)
    }
    fn preRewrite(&self, n: &TNode) -> RewriteResponse {
        let nm = self.nodeManager();
        let d_true = &*self.d_true;
        let d_false = &*self.d_false;
        match n.getKind() {
            Kind::NOT => {
                if n[0] == *d_true {
                    return RewriteResponse::new(REWRITE_DONE, self.d_false.clone());
                }
                if n[0] == *d_false {
                    return RewriteResponse::new(REWRITE_DONE, self.d_true.clone());
                }
                if n[0].getKind() == Kind::NOT {
                    return RewriteResponse::new(REWRITE_AGAIN, Node::from(&n[0][0]));
                }
            }
            Kind::OR => {
                let mut done = true;
                for child in n {
                    if child == d_true {
                        return RewriteResponse::new(REWRITE_DONE, self.d_true.clone());
                    }
                    if child == d_false || child.getKind() == Kind::OR {
                        done = false;
                    }
                }
                if !done {
                    return self.flattenNode(n, d_true, d_false);
                }
                if (0..n.getNumChildren() - 1).all(|i| n[i] == n[i + 1]) {
                    return RewriteResponse::new(REWRITE_AGAIN, Node::from(&n[0]));
                }
            }
            Kind::AND => {
                let mut done = true;
                for child in n {
                    if child == d_false {
                        return RewriteResponse::new(REWRITE_DONE, self.d_false.clone());
                    }
                    if child == d_true || child.getKind() == Kind::AND {
                        done = false;
                    }
                }
                if !done {
                    return self.flattenNode(n, d_false, d_true);
                }
                if (0..n.getNumChildren() - 1).all(|i| n[i] == n[i + 1]) {
                    return RewriteResponse::new(REWRITE_AGAIN, Node::from(&n[0]));
                }
            }
            Kind::IMPLIES => {
                if n[0] == *d_false || n[1] == *d_true {
                    return RewriteResponse::new(REWRITE_DONE, self.d_true.clone());
                }
                if n[0] == *d_true && n[1] == *d_false {
                    return RewriteResponse::new(REWRITE_DONE, self.d_false.clone());
                }
                if n[0] == *d_true {
                    return RewriteResponse::new(REWRITE_AGAIN, Node::from(&n[1]));
                }
                if n[1] == *d_false {
                    return RewriteResponse::new(REWRITE_AGAIN, self.makeNegation(&n[0]));
                }
            }
            Kind::EQUAL => {
                if n[0] == *d_true {
                    return RewriteResponse::new(REWRITE_AGAIN, Node::from(&n[1]));
                } else if n[1] == *d_true {
                    return RewriteResponse::new(REWRITE_AGAIN, Node::from(&n[0]));
                } else if n[0] == *d_false {
                    return RewriteResponse::new(REWRITE_AGAIN, self.makeNegation(&n[1]));
                } else if n[1] == *d_false {
                    return RewriteResponse::new(REWRITE_AGAIN, self.makeNegation(&n[0]));
                } else if n[0] == n[1] {
                    return RewriteResponse::new(REWRITE_DONE, self.d_true.clone());
                } else if n[0].getKind() == Kind::NOT && n[0][0] == n[1] {
                    return RewriteResponse::new(REWRITE_DONE, self.d_false.clone());
                } else if n[1].getKind() == Kind::NOT && n[1][0] == n[0] {
                    return RewriteResponse::new(REWRITE_DONE, self.d_false.clone());
                }
                let ret = self.rewriteViaEqConstEq(n);
                if !ret.isNull() {
                    return RewriteResponse::new(
                        if ret.isConst() {
                            REWRITE_DONE
                        } else {
                            REWRITE_AGAIN
                        },
                        ret,
                    );
                }
                if n[0].getId() > n[1].getId() {
                    return RewriteResponse::new(
                        REWRITE_AGAIN,
                        nm.mkNode(Kind::EQUAL, (&n[1], &n[0])),
                    );
                }
                return RewriteResponse::new(REWRITE_DONE, Node::from(n));
            }
            Kind::XOR => {
                if n[0] == *d_true {
                    return RewriteResponse::new(REWRITE_AGAIN, self.makeNegation(&n[1]));
                } else if n[1] == *d_true {
                    return RewriteResponse::new(REWRITE_AGAIN, self.makeNegation(&n[0]));
                } else if n[0] == *d_false {
                    return RewriteResponse::new(REWRITE_AGAIN, Node::from(&n[1]));
                } else if n[1] == *d_false {
                    return RewriteResponse::new(REWRITE_AGAIN, Node::from(&n[0]));
                } else if n[0] == n[1] {
                    return RewriteResponse::new(REWRITE_DONE, self.d_false.clone());
                } else if n[0].getKind() == Kind::NOT && n[0][0] == n[1] {
                    return RewriteResponse::new(REWRITE_DONE, self.d_true.clone());
                } else if n[1].getKind() == Kind::NOT && n[1][0] == n[0] {
                    return RewriteResponse::new(REWRITE_DONE, self.d_true.clone());
                }
            }
            Kind::ITE => {
                if n[0].isConst() {
                    if n[0] == *d_true {
                        return RewriteResponse::new(REWRITE_AGAIN, Node::from(&n[1]));
                    } else {
                        Assert!(n[0] == *d_false);
                        return RewriteResponse::new(REWRITE_AGAIN, Node::from(&n[2]));
                    }
                } else if n[1].isConst() {
                    if n[1] == *d_true && n[2] == *d_false {
                        return RewriteResponse::new(REWRITE_AGAIN, Node::from(&n[0]));
                    } else if n[1] == *d_false && n[2] == *d_true {
                        return RewriteResponse::new(REWRITE_AGAIN, self.makeNegation(&n[0]));
                    }
                }
                if n[0].getKind() == Kind::NOT {
                    return RewriteResponse::new(
                        REWRITE_AGAIN,
                        nm.mkNode(Kind::ITE, (&n[0][0], &n[2], &n[1])),
                    );
                }
                let parityTmp = equalityParity(&n[1], &n[2]);
                if parityTmp != 0 {
                    let resp = if parityTmp == 1 {
                        Node::from(&n[1])
                    } else {
                        n[0].eqNode(&n[1])
                    };
                    return RewriteResponse::new(REWRITE_AGAIN, resp);
                }
                let parityTmp = equalityParity(&n[0], &n[1]);
                if !n[1].isConst() && parityTmp != 0 {
                    return RewriteResponse::new(
                        REWRITE_AGAIN,
                        n[0].iteNode(if parityTmp == 1 { d_true } else { d_false }, &n[2]),
                    );
                }
                let parityTmp = equalityParity(&n[0], &n[2]);
                if !n[2].isConst() && parityTmp != 0 {
                    return RewriteResponse::new(
                        REWRITE_AGAIN,
                        n[0].iteNode(&n[1], if parityTmp == 1 { d_false } else { d_true }),
                    );
                }
                if n[1].getKind() == Kind::ITE {
                    let parityTmp = equalityParity(&n[0], &n[1][0]);
                    if parityTmp != 0 {
                        return RewriteResponse::new(
                            REWRITE_AGAIN,
                            n[0].iteNode(if parityTmp == 1 { &n[1][1] } else { &n[1][2] }, &n[2]),
                        );
                    }
                }
                if n[2].getKind() == Kind::ITE {
                    let parityTmp = equalityParity(&n[0], &n[2][0]);
                    if parityTmp != 0 {
                        return RewriteResponse::new(
                            REWRITE_AGAIN,
                            n[0].iteNode(&n[1], if parityTmp == 1 { &n[2][2] } else { &n[2][1] }),
                        );
                    }
                }
                if n[1].isConst() && (n[1] == *d_true || n[1] == *d_false) {
                    let resp = if n[1] == *d_true {
                        n[0].orNode(&n[2])
                    } else {
                        n[0].negate().andNode(&n[2])
                    };
                    return RewriteResponse::new(REWRITE_AGAIN, resp);
                } else if n[2].isConst() && (n[2] == *d_true || n[2] == *d_false) {
                    let resp = if n[2] == *d_true {
                        n[0].negate().orNode(&n[1])
                    } else {
                        n[0].andNode(&n[1])
                    };
                    return RewriteResponse::new(REWRITE_AGAIN, resp);
                }
            }
            _ => return RewriteResponse::new(REWRITE_DONE, Node::from(n)),
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(n))
    }
}
