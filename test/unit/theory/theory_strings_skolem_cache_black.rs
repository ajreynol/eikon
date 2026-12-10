//! Port of test/unit/theory/theory_strings_skolem_cache_black.cpp. The last
//! test has no upstream counterpart.

use eikon::theory::strings::skolem_cache::SkolemCache;
use eikon::theory::strings::skolem_cache::StringSkolemId::*;
use eikon::{Kind, NodeManager, Rational, SkolemManager};

#[test]
fn mkSkolemCached() {
    let nm = NodeManager::new();
    let sm = nm.getSkolemManager();
    let a = sm.mkDummySkolem("a", &nm.stringType(), None);
    let b = sm.mkDummySkolem("b", &nm.stringType(), None);

    let sk = SkolemCache::new(&nm, None);

    // Check that skolems are shared between:
    //
    // SK_FIRST_CTN(a, b)
    //
    // SK_FIRST_CTN(a, b)
    {
        let s1 = sk.mkSkolemCached(&a, &b, SK_FIRST_CTN_PRE, "foo");
        let s2 = sk.mkSkolemCached(&a, &b, SK_FIRST_CTN_PRE, "foo");
        assert_eq!(s1, s2);
    }
}

#[test]
fn skolems_are_shared_by_what_they_purify() {
    let nm = NodeManager::new();
    let sm = nm.getSkolemManager();
    let a = sm.mkDummySkolem("a", &nm.stringType(), None);
    let b = sm.mkDummySkolem("b", &nm.stringType(), None);
    let sk = SkolemCache::new(&nm, None);

    // the prefix before the first occurrence of b, by its length
    let zero = nm.mkConstInt(&Rational::from(0));
    let idof = nm.mkNode(Kind::STRING_INDEXOF, (&a, &b, &zero));
    let pre = sk.mkSkolemCached(&a, &b, SK_FIRST_CTN_PRE, "pre");
    assert_eq!(pre, sk.mkSkolemCached(&a, &idof, SK_PREFIX, "other"));
    assert_eq!(
        SkolemManager::getOriginalForm(&pre),
        nm.mkNode(Kind::STRING_SUBSTR, (&a, &zero, &idof))
    );
    // another cache gives the same skolem, but has not allocated it before
    let other = SkolemCache::new(&nm, None);
    assert!(sk.isSkolem(&pre));
    assert!(!other.isSkolem(&pre));
    assert_eq!(pre, other.mkSkolemCached(&a, &b, SK_FIRST_CTN_PRE, "pre"));
    assert!(other.isSkolem(&pre));
    // an uncached skolem is fresh each time
    let w = sk.mkSkolem("w");
    assert!(sk.isSkolem(&w));
    assert_ne!(w, sk.mkSkolem("w"));
}
