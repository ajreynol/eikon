//! Port of test/unit/util/binary_heap_black.cpp.
//!
//! eikon's BinaryHeap has no default comparator (src/util/bin_heap.rs), so
//! the test gives `std::less<int32_t>`, cvc5's default, as `Less`. An
//! iterator is a Rust iterator, which `begin() == end()` checks for being
//! exhausted; the check that an iterator held across a `pop()` is not at
//! the new end is not ported, as the heap cannot change while it is
//! borrowed. The death tests expect `Assert` to fire, so they run only with
//! the `assertions` feature.
//!
//! The updates in `large_heap` overflow `int32_t`, which is undefined in
//! C++ and wraps in the compiled test; the port wraps (docs/cvc5-changes.md,
//! "Signed overflow in the binary heap's unit test").

use eikon::util::bin_heap::{BinaryHeap, CmpFcn, handle};

#[cfg(feature = "assertions")]
use crate::ASSERT_DEATH;

#[derive(Clone)]
struct Elem {
    d_x: i32,
}

impl Elem {
    fn new(y: i32) -> Elem {
        Elem { d_x: y }
    }
}

struct Cmp {
    d_valid: bool,
}

impl Cmp {
    fn new(_: i32) -> Cmp {
        Cmp { d_valid: true }
    }
}

impl CmpFcn<Elem> for Cmp {
    fn call(&self, x: &Elem, y: &Elem) -> bool {
        // ensure BinaryHeap<> calls our Cmp instance and not some fresh one
        assert!(self.d_valid);
        x.d_x > y.d_x
    }
}

/// `std::less<int32_t>`
struct Less;

impl CmpFcn<i32> for Less {
    fn call(&self, a: &i32, b: &i32) -> bool {
        a < b
    }
}

/// Test a a series of simple heaps (push a few then pop all then do
/// others). Done as a series to test if the heap structure falls into a bad
/// state after prolonged use.
#[test]
fn heap_series() {
    let mut heap: BinaryHeap<i32, Less> = BinaryHeap::new(Less);

    // First test a heap of 1 element
    assert_eq!(heap.size(), 0);
    assert!(heap.empty());
    #[cfg(feature = "assertions")]
    {
        ASSERT_DEATH!(1, heap.top(), "!self.empty()");
        ASSERT_DEATH!(2, heap.pop(), "!self.empty()");
    }
    assert!(heap.begin().next().is_none());

    let mut h5 = heap.push(&5);
    assert!(h5 == h5);
    assert_eq!(*heap.top(), 5);
    assert_eq!(heap.size(), 1);
    assert!(!heap.empty());
    assert!(heap.begin().next().is_some());
    assert_eq!(h5.star(), 5);
    assert_eq!(heap.begin().next(), Some(5));
    heap.erase(&h5);
    assert!(heap.empty());
    assert_eq!(heap.size(), 0);
    #[cfg(feature = "assertions")]
    {
        ASSERT_DEATH!(3, heap.top(), "!self.empty()");
        ASSERT_DEATH!(4, heap.pop(), "!self.empty()");
    }

    // Next test a heap of 4 elements
    h5 = heap.push(&5);
    let mut h3 = heap.push(&3);
    let mut h10 = heap.push(&10);
    let mut h2 = heap.push(&2);
    assert!(h5 != h3);
    assert!(h5 != h10);
    assert!(h5 != h2);
    assert!(h3 != h10);
    assert!(h3 != h2);
    assert!(h10 != h2);
    assert!(heap.begin().next().is_some());
    assert_eq!(heap.begin().next(), Some(10));
    assert_eq!(h2.star(), 2);
    assert_eq!(h3.star(), 3);
    assert_eq!(h5.star(), 5);
    assert_eq!(h10.star(), 10);
    assert_eq!(*heap.top(), 10);
    // test the iterator (note the order of elements isn't guaranteed!)
    {
        let mut i = heap.begin();
        assert!(i.next().is_some());
        assert!(i.next().is_some());
        assert!(i.next().is_some());
        assert!(i.next().is_some());
        assert!(i.next().is_none());
    }
    assert!(!heap.empty());
    assert_eq!(heap.size(), 4);
    heap.pop();
    assert_eq!(heap.begin().next(), Some(5));
    assert_eq!(*heap.top(), 5);
    assert!(!heap.empty());
    assert_eq!(heap.size(), 3);
    heap.pop();
    assert!(heap.begin().next().is_some());
    assert_eq!(heap.begin().next(), Some(3));
    assert_eq!(*heap.top(), 3);
    assert!(!heap.empty());
    assert_eq!(heap.size(), 2);
    heap.pop();
    assert!(heap.begin().next().is_some());
    assert_eq!(heap.begin().next(), Some(2));
    assert_eq!(*heap.top(), 2);
    assert!(!heap.empty());
    assert_eq!(heap.size(), 1);
    heap.pop();
    assert!(heap.begin().next().is_none());
    assert!(heap.empty());
    assert_eq!(heap.size(), 0);
    #[cfg(feature = "assertions")]
    {
        ASSERT_DEATH!(5, heap.top(), "!self.empty()");
        ASSERT_DEATH!(6, heap.pop(), "!self.empty()");
    }

    // Now with a few updates
    h5 = heap.push(&5);
    h3 = heap.push(&3);
    h10 = heap.push(&10);
    h2 = heap.push(&2);

    assert_eq!(h5.star(), 5);
    assert_eq!(h3.star(), 3);
    assert_eq!(h10.star(), 10);
    assert_eq!(h2.star(), 2);

    assert_eq!(*heap.top(), 10);
    heap.update_val(&h10, &-10);
    assert_eq!(h10.star(), -10);
    assert_eq!(*heap.top(), 5);
    heap.erase(&h2);
    assert_eq!(*heap.top(), 5);
    heap.update_val(&h3, &-20);
    assert_eq!(h3.star(), -20);
    assert_eq!(*heap.top(), 5);
    heap.pop();
    assert_eq!(*heap.top(), -10);
    heap.pop();
    assert_eq!(*heap.top(), -20);
}

#[test]
fn large_heap() {
    let mut heap: BinaryHeap<Elem, Cmp> = BinaryHeap::new(Cmp::new(0));
    let mut handles: Vec<handle<Elem>> = Vec::new();
    assert!(heap.empty());
    for x in 0..1000 {
        handles.push(heap.push(&Elem::new(x)));
    }
    assert!(!heap.empty());
    assert_eq!(heap.size(), 1000);
    heap.update_val(&handles[100], &Elem::new(50));
    heap.update_val(&handles[100], &Elem::new(-50));
    heap.update_val(&handles[600], &Elem::new(2));
    heap.update_val(&handles[184], &Elem::new(-9));
    heap.update_val(&handles[987], &Elem::new(9555));
    heap.update_val(&handles[672], &Elem::new(-1003));
    heap.update_val(&handles[781], &Elem::new(481));
    heap.update_val(&handles[9], &Elem::new(9619));
    heap.update_val(&handles[919], &Elem::new(111));
    assert_eq!(heap.size(), 1000);
    heap.erase(&handles[10]);
    assert_eq!(heap.size(), 999);
    assert!(!heap.empty());
    handles.clear();
    let mut last = heap.top().clone();
    for x in 0..800 {
        assert!(last.d_x <= heap.top().d_x);
        last = heap.top().clone();
        heap.pop();
        assert_eq!(heap.size(), 998 - x);
        assert!(!heap.empty());
    }
    assert_eq!(heap.size(), 199);
    for x in 0..10000i32 {
        // two-thirds of the time insert large value, one-third insert small
        // value
        handles.push(heap.push(&Elem::new(4 * if x % 3 == 0 { -x } else { x })));
        if x % 10 == 6 {
            // also every tenth insert somewhere in the middle
            handles.push(heap.push(&Elem::new(x / 10)));
        }
        // change a few
        let x = x as usize;
        heap.update_val(
            &handles[x / 10],
            &Elem::new(4i32.wrapping_mul(handles[x / 10].star().d_x)),
        );
        heap.update_val(
            &handles[x / 105],
            &Elem::new(handles[x / 4].star().d_x.wrapping_sub(294)),
        );
        heap.update_val(
            &handles[x / 33],
            &Elem::new((6i32.wrapping_mul(handles[x / 82].star().d_x) / 5).wrapping_sub(1)),
        );
        assert_eq!(heap.size(), x + (x + 4) / 10 + 200);
    }
    assert_eq!(heap.size(), 11199);
    assert!(!heap.empty());
    last = heap.top().clone();
    while !heap.empty() {
        assert!(last.d_x <= heap.top().d_x);
        last = heap.top().clone();
        heap.pop();
    }
    assert!(heap.empty());
    heap.clear();
    assert!(heap.empty());
}
