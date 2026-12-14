//! eikon: no counterpart in cvc5. libc++'s `std::map`: its red-black tree
//! and the post-order in which it destroys it.

use eikon::base::std_map::map;
use std::cell::RefCell;
use std::rc::Rc;

/// Records when it is dropped.
struct Tracked(u32, Rc<RefCell<Vec<u32>>>);

impl Drop for Tracked {
    fn drop(&mut self) {
        self.1.borrow_mut().push(self.0);
    }
}

fn destroyed(keys: &[u32]) -> Vec<u32> {
    let log = Rc::new(RefCell::new(Vec::new()));
    {
        let mut m = map::new();
        for &k in keys {
            m.insert(k, Tracked(k, log.clone()));
        }
        let sorted: Vec<u32> = m.iter().map(|(k, _)| *k).collect();
        let mut expected = keys.to_vec();
        expected.sort();
        expected.dedup();
        assert_eq!(sorted, expected);
    }
    log.take()
}

#[test]
fn ascending_insertions_build_libcxx_tree() {
    // Inserting 1..=10 in order gives the red-black tree
    //         4
    //     2       6
    //    1 3    5   8
    //              7  9
    //                   10
    // which libc++ destroys in post-order.
    assert_eq!(
        destroyed(&[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
        vec![1, 3, 2, 5, 7, 10, 9, 8, 6, 4]
    );
}

#[test]
fn descending_and_mixed_insertions() {
    assert_eq!(destroyed(&[3, 2, 1]), vec![1, 3, 2]);
    assert_eq!(destroyed(&[1, 3, 2]), vec![1, 3, 2]);
    assert_eq!(destroyed(&[5, 1, 4, 2, 3]), vec![1, 3, 2, 5, 4]);
}

#[test]
fn a_present_key_is_not_replaced() {
    let mut m = map::new();
    assert!(m.insert(1, "a"));
    assert!(!m.insert(1, "b"));
    assert_eq!(m.get(&1), Some(&"a"));
    *m.get_mut(&1).unwrap() = "c";
    assert_eq!(m.get(&1), Some(&"c"));
    assert_eq!(m.len(), 1);
}
