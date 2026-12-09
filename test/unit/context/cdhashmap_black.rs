//! Port of test/unit/context/cdhashmap_black.cpp.

use std::collections::BTreeMap;

use eikon::context::cdhashmap::CDHashMap;

use crate::test_context::TestContext;

/// Returns the elements in a CDHashMap.
fn get_elements(map: &CDHashMap<i32, i32>) -> BTreeMap<i32, i32> {
    map.begin().map(|e| (*e.getKey(), *e.get())).collect()
}

/// Returns true if the elements in map are the same as expected.
/// NOTE: This is mostly to help the type checker for matching expected
///       within a ASSERT_*.
fn elements_are(map: &CDHashMap<i32, i32>, expected: &[(i32, i32)]) -> bool {
    get_elements(map) == expected.iter().copied().collect::<BTreeMap<i32, i32>>()
}

#[test]
fn simple_sequence() {
    let t = TestContext::SetUp();
    let d_context = t.context();
    let map: CDHashMap<i32, i32> = CDHashMap::new(d_context);
    assert!(elements_are(&map, &[]));

    map.insert(&3, &4);
    assert!(elements_are(&map, &[(3, 4)]));

    {
        d_context.push();
        assert!(elements_are(&map, &[(3, 4)]));

        map.insert(&5, &6);
        map.insert(&9, &8);
        assert!(elements_are(&map, &[(3, 4), (5, 6), (9, 8)]));

        {
            d_context.push();
            assert!(elements_are(&map, &[(3, 4), (5, 6), (9, 8)]));

            map.insert(&1, &2);
            assert!(elements_are(&map, &[(1, 2), (3, 4), (5, 6), (9, 8)]));

            {
                d_context.push();
                assert!(elements_are(&map, &[(1, 2), (3, 4), (5, 6), (9, 8)]));

                map.insert(&1, &45);

                assert!(elements_are(&map, &[(1, 45), (3, 4), (5, 6), (9, 8)]));

                map.insert(&23, &324);

                assert!(elements_are(
                    &map,
                    &[(1, 45), (3, 4), (5, 6), (9, 8), (23, 324)]
                ));
                d_context.pop();
            }

            assert!(elements_are(&map, &[(1, 2), (3, 4), (5, 6), (9, 8)]));
            d_context.pop();
        }

        assert!(elements_are(&map, &[(3, 4), (5, 6), (9, 8)]));
        d_context.pop();
    }

    assert!(elements_are(&map, &[(3, 4)]));
}

#[test]
fn simple_sequence_fewer_finds() {
    let t = TestContext::SetUp();
    let d_context = t.context();
    // no intervening find() in this one (under the theory that this could
    // trigger a bug)
    let map: CDHashMap<i32, i32> = CDHashMap::new(d_context);
    map.insert(&3, &4);

    {
        d_context.push();

        map.insert(&5, &6);
        map.insert(&9, &8);

        {
            d_context.push();

            map.insert(&1, &2);

            assert!(elements_are(&map, &[(1, 2), (3, 4), (5, 6), (9, 8)]));
            {
                d_context.push();
                d_context.pop();
            }

            d_context.pop();
        }

        d_context.pop();
    }
}

#[test]
fn insert_at_context_level_zero() {
    let t = TestContext::SetUp();
    let d_context = t.context();
    let map: CDHashMap<i32, i32> = CDHashMap::new(d_context);

    map.insert(&3, &4);

    assert!(elements_are(&map, &[(3, 4)]));

    {
        d_context.push();
        assert!(elements_are(&map, &[(3, 4)]));

        map.insert(&5, &6);
        map.insert(&9, &8);

        assert!(elements_are(&map, &[(3, 4), (5, 6), (9, 8)]));

        {
            d_context.push();

            assert!(elements_are(&map, &[(3, 4), (5, 6), (9, 8)]));

            map.insert(&1, &2);

            assert!(elements_are(&map, &[(1, 2), (3, 4), (5, 6), (9, 8)]));

            assert!(elements_are(&map, &[(1, 2), (3, 4), (5, 6), (9, 8)]));

            map.insert(&23, &472);

            assert!(elements_are(
                &map,
                &[(1, 2), (3, 4), (5, 6), (9, 8), (23, 472)]
            ));

            {
                d_context.push();

                assert!(elements_are(
                    &map,
                    &[(1, 2), (3, 4), (5, 6), (9, 8), (23, 472)]
                ));

                map.insert(&23, &1024);

                assert!(elements_are(
                    &map,
                    &[(1, 2), (3, 4), (5, 6), (9, 8), (23, 1024)]
                ));

                d_context.pop();
            }

            assert!(elements_are(
                &map,
                &[(1, 2), (3, 4), (5, 6), (9, 8), (23, 472)]
            ));

            d_context.pop();
        }

        assert!(elements_are(&map, &[(3, 4), (5, 6), (9, 8)]));

        map.insert(&23, &477);

        assert!(elements_are(&map, &[(3, 4), (5, 6), (9, 8), (23, 477)]));

        d_context.pop();
    }

    assert!(elements_are(&map, &[(3, 4)]));
}
