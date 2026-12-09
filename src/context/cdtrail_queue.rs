//! Port of src/context/cdtrail_queue.h.
//!
//! Context-dependent queue class with an explicit trail of elements
//!
//! The implementation is based on a combination of CDList and a CDO<size_t>
//! for tracking the next element to dequeue from the list.
//! The implementation is currently not full featured.
//!
//! eikon: `front()` and `operator[]` (the method `index`) lend the element
//! as a `Ref`, as CDList's do.

use std::cell::Ref;

use crate::Assert;
use crate::context::cdlist::CDList;
use crate::context::cdo::CDO;
use crate::context::context::Context;

pub struct CDTrailQueue<T: 'static> {
    /// List of elements in the queue.
    d_list: CDList<T>,

    /// Points to the next element in the current context to dequeue.
    d_iter: CDO<usize>,
}

impl<T: 'static> CDTrailQueue<T> {
    /// Creates a new CDTrailQueue associated with the current context.
    pub fn new(context: &Context) -> CDTrailQueue<T> {
        CDTrailQueue {
            d_list: CDList::new(context, None, None),
            d_iter: CDO::new(context, Some(&0)),
        }
    }

    /// Returns true if the queue is empty in the current context.
    pub fn empty(&self) -> bool {
        *self.d_iter.get() >= self.d_list.size()
    }

    /// Enqueues an element in the current context.
    /// Returns its index in the queue.
    pub fn enqueue(&self, data: &T) -> usize
    where
        T: Clone,
    {
        let res = self.d_list.size();
        self.d_list.push_back(data);
        res
    }

    pub fn frontIndex(&self) -> usize {
        *self.d_iter.get()
    }

    pub fn front(&self) -> Ref<'_, T> {
        self.d_list.index(self.frontIndex())
    }

    /// Moves the iterator for the queue forward.
    pub fn dequeue(&self) {
        Assert!(!self.empty(), "Attempting to queue from an empty queue.");
        let next = *self.d_iter.get() + 1;
        self.d_iter.set(&next);
    }

    /// `operator[]`
    pub fn index(&self, index: usize) -> Ref<'_, T> {
        Assert!(index < self.d_list.size());
        self.d_list.index(index)
    }

    pub fn size(&self) -> usize {
        self.d_list.size()
    }
}
