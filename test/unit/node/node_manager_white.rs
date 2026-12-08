//! Port of test/unit/node/node_manager_white.cpp.
//!
//! Not ported: `oversized_node_builder`, which tests `NodeBuilder::realloc`,
//! and `topological_sort`, which tests `NodeManager::TopologicalSort`; eikon
//! has neither (src/expr/node_builder.rs, src/expr/node_manager_template.rs).

use eikon::{Kind, Rational};

use crate::test_node::TestNode;

#[test]
fn mkConst_rational() {
    let t = TestNode::SetUp();
    let i = Rational::new_str("3", None);
    let n = t.d_nodeManager.mkConstInt(&i);
    let m = t.d_nodeManager.mkConstInt(&i);
    assert_eq!(n.getId(), m.getId());
}

#[test]
fn reclaim_zombies_transitively() {
    let t = TestNode::SetUp();
    // Build the chain n_1 = (not x), ..., n_depth = (not n_{depth-1}), in which
    // each node is only referenced by its parent. Once the chain is released,
    // only n_depth is a zombie.
    let depth = 10;
    let mid = depth / 2;
    let x = t
        .d_skolemManager()
        .mkDummySkolem("x", &t.d_boolTypeNode, None);
    let mut midId = 0;
    {
        let mut n = x.clone();
        for i in 1..=depth {
            n = t.d_nodeManager.mkNode(Kind::NOT, &n);
            if i == mid {
                midId = n.getId();
            }
        }
    }
    // Create and release enough nodes to exceed the zombie threshold (5000, see
    // NodeManager::markForDeletion()), which triggers a single collection pass.
    {
        let mut nodes = Vec::new();
        for i in 0..=5000 {
            nodes.push(t.d_nodeManager.mkConstInt(&Rational::from(i)));
        }
    }
    // The pass must have reclaimed the whole chain, not only n_depth, so
    // rebuilding n_mid creates a new node instead of finding the old one.
    let mut n = x.clone();
    for _ in 1..=mid {
        n = t.d_nodeManager.mkNode(Kind::NOT, &n);
    }
    assert_ne!(n.getId(), midId);
}
