//! Port of test/unit/test_smt.h: the fixture of the tests that need a
//! `SolverEngine`.
//!
//! Not yet ported: the `SolverEngine` `d_slvEngine`, which waits for
//! src/smt, and with it `TestSmtNoFinishInit` and the helpers (the dummy
//! output channel and theory). The tests ported so far use only the node
//! manager.

use std::rc::Rc;

use eikon::{NodeManager, SkolemManager};

/// `class TestSmt : public TestInternal`
pub struct TestSmt {
    pub d_nodeManager: Rc<NodeManager>,
}

impl TestSmt {
    pub fn SetUp() -> TestSmt {
        let d_nodeManager = NodeManager::new();
        TestSmt { d_nodeManager }
    }

    /// `d_skolemManager`, which cvc5 sets to `d_nodeManager->getSkolemManager()`.
    // Used only by tests not yet ported.
    #[allow(dead_code)]
    pub fn d_skolemManager(&self) -> &SkolemManager {
        self.d_nodeManager.getSkolemManager()
    }
}
