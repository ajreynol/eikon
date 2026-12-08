//! Port of test/unit/test_node.h: the fixture of the tests of nodes.

use std::rc::Rc;

use eikon::{NodeManager, SkolemManager, TypeNode};

/// `class TestNode : public TestInternal`
// Some types are used only by tests not yet ported.
#[allow(dead_code)]
pub struct TestNode {
    pub d_nodeManager: Rc<NodeManager>,
    pub d_boolTypeNode: TypeNode,
    pub d_bvTypeNode: TypeNode,
    pub d_intTypeNode: TypeNode,
    pub d_realTypeNode: TypeNode,
}

impl TestNode {
    pub fn SetUp() -> TestNode {
        let d_nodeManager = NodeManager::new();
        let d_boolTypeNode = d_nodeManager.booleanType();
        let d_bvTypeNode = d_nodeManager.mkBitVectorType(2);
        let d_intTypeNode = d_nodeManager.integerType();
        let d_realTypeNode = d_nodeManager.realType();
        TestNode {
            d_nodeManager,
            d_boolTypeNode,
            d_bvTypeNode,
            d_intTypeNode,
            d_realTypeNode,
        }
    }

    /// `d_skolemManager`, which cvc5 sets to `d_nodeManager->getSkolemManager()`.
    pub fn d_skolemManager(&self) -> &SkolemManager {
        self.d_nodeManager.getSkolemManager()
    }
}
