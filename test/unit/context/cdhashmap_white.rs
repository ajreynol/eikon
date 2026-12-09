//! Port of test/unit/context/cdhashmap_white.cpp.
//!
//! eikon: `map.update()` is not tested, since `ContextObj::update` is
//! private to src/context/context.rs (docs/porting.md, "White tests' access
//! to private members"); the last statement reaches it through
//! `makeCurrent`.

use eikon::context::cdhashmap::CDHashMap;
use eikon::context::context::ContextObj;

use crate::test_context::TestContext;
use crate::{ASSERT_DEATH, ASSERT_NO_THROW};

#[test]
fn unreachable_save_and_restore() {
    let t = TestContext::SetUp();
    let d_context = t.context();
    let map: CDHashMap<i32, i32> = CDHashMap::new(d_context);

    ASSERT_NO_THROW!(map.makeCurrent());

    ASSERT_DEATH!(1, map.save(), "Unreachable code reached");
    ASSERT_DEATH!(2, map.restore(), "Unreachable code reached");

    d_context.push();
    ASSERT_DEATH!(3, map.makeCurrent(), "Unreachable code reached");
}
