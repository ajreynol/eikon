//! Port of test/unit/test_context.h: the fixture of the tests of contexts.

use std::rc::Rc;

use eikon::context::context::Context;

/// `class TestContext : public TestInternal`
pub struct TestContext {
    /// eikon: an `Option`, so that a test can destroy the context early
    /// (`d_context.reset(nullptr)`).
    pub d_context: Option<Rc<Context>>,
}

impl TestContext {
    pub fn SetUp() -> TestContext {
        TestContext {
            d_context: Some(Context::new()),
        }
    }

    /// `d_context.get()`
    pub fn context(&self) -> &Context {
        self.d_context.as_ref().unwrap()
    }
}
