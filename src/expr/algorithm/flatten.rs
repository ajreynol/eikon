//! Port of src/expr/algorithm/flatten.h.
//!
//! Homogeneous variadic Kind arguments are a slice; an empty slice selects
//! the input kind. The flatten overloads are methods of their first type.

use crate::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;

impl TNode {
    pub fn flatten(&self, children: &mut Vec<TNode>, kinds: &[Kind]) {
        let mut queue = vec![self.clone()];
        while let Some(cur) = queue.pop() {
            let recurse = if kinds.is_empty() {
                self.getKind() == cur.getKind()
            } else {
                kinds.contains(&cur.getKind())
            };
            if recurse {
                queue.extend(cur.begin().rev().cloned());
            } else {
                children.push(cur);
            }
        }
    }
}

pub fn canFlatten(t: &TNode, kinds: &[Kind]) -> bool {
    if kinds.is_empty() {
        t.begin().any(|child| child.getKind() == t.getKind())
    } else {
        kinds.contains(&t.getKind()) && t.begin().any(|child| kinds.contains(&child.getKind()))
    }
}

impl NodeManager {
    pub fn flatten(&self, t: &TNode, kinds: &[Kind]) -> Node {
        if !canFlatten(t, kinds) {
            return Node::from(t);
        }
        let mut children = Vec::new();
        t.flatten(&mut children, kinds);
        self.mkNode(t.getKind(), &children)
    }
}
