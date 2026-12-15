//! Port of src/util/bin_heap.h.
//!
//! BinaryHeap that orders its elements greatest-first (i.e., in the opposite
//! direction of the provided comparator).  Update of elements is permitted
//! via handles, which are not invalidated by mutation (pushes and pops etc.).
//! Handles are invalidted when their element is no longer a member of the
//! heap.  Iteration over elements is supported but iteration is unsorted and
//! iterators are immutable.
//!
//! The heap owns its elements, each in an `Rc`, and a handle points to one
//! with a `Weak` (docs/porting.md, "Mutual references"); an element's
//! position and value are in cells. The comparator is a `CmpFcn`, whose
//! `operator()` is `call`; cvc5's default, `std::less`, is not ported, as
//! its one user gives its own. `begin()` is a Rust iterator over copies of
//! the elements, in the heap's order; `end()` is not ported. Of the two
//! `swap`s, the private one, of two positions, is `swap_at`.
//!
//! Left out: `swapPointers`, which nothing calls
//! (docs/cvc5-changes.md, "Code that nothing reaches").

use std::cell::{Cell, Ref, RefCell};
use std::rc::{Rc, Weak};

use crate::Assert;

/// The comparator of a BinaryHeap, which acts like an `operator<`.
pub trait CmpFcn<T> {
    fn call(&self, a: &T, b: &T) -> bool;
}

struct HElement<T> {
    d_pos: Cell<usize>,
    d_elem: RefCell<T>,
}

impl<T> HElement<T> {
    fn new(pos: usize, elem: &T) -> HElement<T>
    where
        T: Clone,
    {
        HElement {
            d_pos: Cell::new(pos),
            d_elem: RefCell::new(elem.clone()),
        }
    }
}

type ElementVector<T> = Vec<Rc<HElement<T>>>;

/// `BinaryHeap<>::handle`.
pub struct handle<T> {
    d_pointer: Option<Weak<HElement<T>>>,
}

impl<T> handle<T> {
    fn new(p: &Rc<HElement<T>>) -> handle<T> {
        handle {
            d_pointer: Some(Rc::downgrade(p)),
        }
    }

    /// eikon: the element pointed to, which must still be in the heap.
    fn element(&self) -> Rc<HElement<T>> {
        self.d_pointer
            .as_ref()
            .and_then(Weak::upgrade)
            .expect("a handle to no element of the heap")
    }

    /// `operator*`.
    pub fn star(&self) -> T
    where
        T: Clone,
    {
        self.element().d_elem.borrow().clone()
    }
}

impl<T> Default for handle<T> {
    fn default() -> handle<T> {
        handle { d_pointer: None }
    }
}

impl<T> Clone for handle<T> {
    fn clone(&self) -> handle<T> {
        handle {
            d_pointer: self.d_pointer.clone(),
        }
    }
}

impl<T> PartialEq for handle<T> {
    fn eq(&self, h: &handle<T>) -> bool {
        match (&self.d_pointer, &h.d_pointer) {
            (None, None) => true,
            (Some(a), Some(b)) => Weak::ptr_eq(a, b),
            _ => false,
        }
    }
}

impl<T> Eq for handle<T> {}

pub struct BinaryHeap<T: Clone, C: CmpFcn<T>> {
    /// A 0 indexed binary heap.
    d_heap: ElementVector<T>,

    /// The comparator.
    d_cmp: C,
}

impl<T: Clone, C: CmpFcn<T>> BinaryHeap<T, C> {
    pub fn new(c: C) -> BinaryHeap<T, C> {
        BinaryHeap {
            d_heap: Vec::new(),
            d_cmp: c,
        }
    }

    pub fn size(&self) -> usize {
        self.d_heap.len()
    }
    pub fn empty(&self) -> bool {
        self.d_heap.is_empty()
    }

    pub fn begin(&self) -> impl Iterator<Item = T> + '_ {
        self.d_heap.iter().map(|he| he.d_elem.borrow().clone())
    }

    pub fn clear(&mut self) {
        self.d_heap.clear();
    }

    pub fn swap(&mut self, heap: &mut BinaryHeap<T, C>) {
        std::mem::swap(&mut self.d_heap, &mut heap.d_heap);
        std::mem::swap(&mut self.d_cmp, &mut heap.d_cmp);
    }

    pub fn push(&mut self, toAdded: &T) -> handle<T> {
        Assert!(self.size() < Self::MAX_SIZE);
        let he = Rc::new(HElement::new(self.size(), toAdded));
        self.d_heap.push(he.clone());
        self.up_heap(&he);
        handle::new(&he)
    }

    pub fn erase(&mut self, h: &handle<T>) {
        Assert!(!self.empty());
        Assert!(self.debugHandle(h));

        let he = h.element();
        let pos = he.d_pos.get();
        if pos == Self::root() {
            // the top element can be efficiently removed by pop
            self.pop();
        } else if pos == self.last() {
            // the last element can be safely removed
            self.d_heap.pop();
        } else {
            // This corresponds to
            // 1) swapping the elements at pos with the element at last:
            // 2) deleting the new last element
            // 3) updating the position of the new element at pos
            self.swapIndices(pos, self.last());
            self.d_heap.pop();
            let at_pos = handle::new(&self.d_heap[pos]);
            self.update(&at_pos);
        }
    }

    pub fn pop(&mut self) {
        Assert!(!self.empty());
        self.swapIndices(Self::root(), self.last());
        self.d_heap.pop();
        if !self.empty() {
            let front = self.d_heap[0].clone();
            self.down_heap(&front);
        }
    }

    pub fn top(&self) -> Ref<'_, T> {
        Assert!(!self.empty());
        self.d_heap[0].d_elem.borrow()
    }

    pub fn update(&mut self, h: &handle<T>) {
        Assert!(!self.empty());
        Assert!(self.debugHandle(h));

        // The relationship between h and its parent, left and right has
        // become unknown. But it is assumed that parent <= left, and parent
        // <= right still hold. Figure out whether to up_heap or down_heap.

        Assert!(!self.empty());
        let he = h.element();

        let pos = he.d_pos.get();
        if pos == Self::root() {
            // no parent
            self.down_heap(&he);
        } else {
            let par = Self::parent(pos);
            let at_parent = self.d_heap[par].clone();
            if self.gt(&he.d_elem.borrow(), &at_parent.d_elem.borrow()) {
                // he > parent
                self.up_heap(&he);
            } else {
                self.down_heap(&he);
            }
        }
    }

    /// The public overload `update(handle h, const T& val)`.
    pub fn update_val(&mut self, h: &handle<T>, val: &T) {
        Assert!(!self.empty());
        Assert!(self.debugHandle(h));
        *h.element().d_elem.borrow_mut() = val.clone();
        self.update(h);
    }

    /// (std::numeric_limits<size_t>::max()-2)/2;
    pub const MAX_SIZE: usize = (usize::MAX - 2) / 2;

    fn gt(&self, a: &T, b: &T) -> bool {
        // cmp acts like an operator<
        self.d_cmp.call(b, a)
    }

    fn lt(&self, a: &T, b: &T) -> bool {
        self.d_cmp.call(a, b)
    }

    fn parent(p: usize) -> usize {
        Assert!(p != Self::root());
        (p - 1) / 2
    }
    fn right(p: usize) -> usize {
        2 * p + 2
    }
    fn left(p: usize) -> usize {
        2 * p + 1
    }
    fn root() -> usize {
        0
    }
    fn last(&self) -> usize {
        Assert!(!self.empty());
        self.size() - 1
    }

    fn swapIndices(&mut self, i: usize, j: usize) {
        let at_i = self.d_heap[i].clone();
        let at_j = self.d_heap[j].clone();
        self.swap_at(i, j, &at_i, &at_j);
    }

    /// The private `swap(size_t i, size_t j, HElement* at_i, HElement*
    /// at_j)`.
    fn swap_at(&mut self, i: usize, j: usize, at_i: &Rc<HElement<T>>, at_j: &Rc<HElement<T>>) {
        // still works if i == j
        Assert!(i == at_i.d_pos.get());
        Assert!(j == at_j.d_pos.get());
        self.d_heap[i] = at_j.clone();
        self.d_heap[j] = at_i.clone();
        at_i.d_pos.set(j);
        at_j.d_pos.set(i);
    }

    fn up_heap(&mut self, he: &Rc<HElement<T>>) {
        // The value of curr changes implicitly during swap operations.
        while he.d_pos.get() != Self::root() {
            let curr = he.d_pos.get();
            // he->d_elem > parent
            let par = Self::parent(curr);
            let at_parent = self.d_heap[par].clone();
            if self.gt(&he.d_elem.borrow(), &at_parent.d_elem.borrow()) {
                self.swap_at(curr, par, he, &at_parent);
            } else {
                break;
            }
        }
    }

    fn down_heap(&mut self, he: &Rc<HElement<T>>) {
        // The value of curr changes implicitly during swap operations.
        let N = self.size();
        let mut r;

        loop {
            r = Self::right(he.d_pos.get());
            if r >= N {
                break;
            }
            let curr = he.d_pos.get();
            let l = Self::left(curr);
            // if at_left == at_right, favor left
            let at_left = self.d_heap[l].clone();
            let at_right = self.d_heap[r].clone();
            if self.lt(&he.d_elem.borrow(), &at_left.d_elem.borrow()) {
                // he < at_left
                if self.lt(&at_left.d_elem.borrow(), &at_right.d_elem.borrow()) {
                    // he < at_left < at_right
                    self.swap_at(curr, r, he, &at_right);
                } else {
                    //       he <  at_left
                    // at_right <= at_left
                    self.swap_at(curr, l, he, &at_left);
                }
            } else {
                // at_left <= he
                if self.lt(&he.d_elem.borrow(), &at_right.d_elem.borrow()) {
                    // at_left <= he < at_right
                    self.swap_at(curr, r, he, &at_right);
                } else {
                    // at_left  <= he
                    // at_right <= he
                    break;
                }
            }
        }
        let curr = he.d_pos.get();
        let l = Self::left(curr);
        if r >= N && l < N {
            // there is a left but not a right
            let at_left = self.d_heap[l].clone();
            if self.lt(&he.d_elem.borrow(), &at_left.d_elem.borrow()) {
                // he < at_left
                self.swap_at(curr, l, he, &at_left);
            }
        }
    }

    fn debugHandle(&self, h: &handle<T>) -> bool {
        match &h.d_pointer {
            None => true,
            Some(p) => match p.upgrade() {
                None => false,
                Some(he) => {
                    let pos = he.d_pos.get();
                    pos < self.size() && Rc::ptr_eq(&he, &self.d_heap[pos])
                }
            },
        }
    }
}
