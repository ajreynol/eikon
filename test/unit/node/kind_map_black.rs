//! Port of test/unit/node/kind_map_black.cpp.

use eikon::Kind;
use eikon::expr::kind_map::KindMap;
#[cfg(feature = "assertions")]
use {crate::ASSERT_THROW, eikon::base::check::AssertArgumentException};

#[test]
fn simple() {
    let mut map = KindMap::default();
    assert!(!map.test(Kind::AND));
    map.set(Kind::AND);
    assert!(map.test(Kind::AND));
    map.reset(Kind::AND);
    assert!(!map.test(Kind::AND));
    #[cfg(feature = "assertions")]
    ASSERT_THROW!(map.set(Kind::LAST_KIND), AssertArgumentException);
}
