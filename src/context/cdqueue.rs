//! Port of src/context/cdqueue.h.
//!
//! Context-dependent First-In-First-Out queue class.
//!
//! This implementation may discard elements which are enqueued and dequeued
//! at the same context level.
//!
//! The implementation is based on a CDList with one additional size_t for
//! tracking the next element to dequeue from the list and additional size_t
//! for tracking the previous size of the list.
//!
//! eikon: `CDQueue<T, C>` is a handle that owns a `CDQueue_obj<T, C>`, as a
//! `CDList` does (src/context/cdlist.rs), which holds the CDList it derives
//! from as `base`. Its `save` and `restore` call CDList's on `base`, where
//! cvc5 calls `ParentType::save` through the copy constructor and
//! `ParentType::restore`. The template argument `Allocator` is left out, as
//! for CDList. Of the methods CDQueue inherits from CDList and does not
//! hide, only those cvc5 calls on a CDQueue are ported.

use std::cell::{Cell, Ref, RefCell};
use std::ops::Deref;
use std::rc::Rc;

use crate::Assert;
use crate::context::cdlist::{CDList_obj, CleanUp, const_iterator};
use crate::context::context::{Context, ContextObj, ContextObj_data};
use crate::context::default_clean_up::DefaultCleanUp;

/// We don't define a template with Allocator for the first implementation
pub struct CDQueue<T: 'static, C: CleanUp<T> + 'static = DefaultCleanUp> {
    d_obj: Rc<CDQueue_obj<T, C>>,
}

/// eikon: the object that a `CDQueue<T, C>` owns.
pub struct CDQueue_obj<T: 'static, C: CleanUp<T> + 'static = DefaultCleanUp> {
    base: CDList_obj<T, C>,

    /// Points to the next element in the current context to dequeue.
    d_iter: Cell<usize>,

    /// Points to the size at the last save.
    d_lastsave: Cell<usize>,

    /// eikon: the d_iter and d_lastsave of the saved copies, the most recent
    /// last; `base` keeps their d_size.
    d_saved: RefCell<Vec<(usize, usize)>>,
}

impl<T: 'static, C: CleanUp<T> + Default + 'static> CDQueue<T, C> {
    /// Creates a new CDQueue associated with the current context.
    pub fn new(context: &Context, callCleanup: Option<bool>, cleanup: Option<C>) -> CDQueue<T, C> {
        CDQueue {
            d_obj: Rc::new_cyclic(|this| CDQueue_obj {
                base: CDList_obj::new(context, this.clone(), callCleanup, cleanup),
                d_iter: Cell::new(0),
                d_lastsave: Cell::new(0),
                d_saved: RefCell::new(Vec::new()),
            }),
        }
    }
}

impl<T: 'static, C: CleanUp<T> + 'static> Deref for CDQueue<T, C> {
    type Target = CDQueue_obj<T, C>;

    fn deref(&self) -> &CDQueue_obj<T, C> {
        &self.d_obj
    }
}

impl<T: 'static, C: CleanUp<T> + 'static> ContextObj for CDQueue_obj<T, C> {
    fn ContextObj_data(&self) -> &ContextObj_data {
        self.base.ContextObj_data()
    }

    /// Implementation of mandatory ContextObj method save: We assume that
    /// the base class do the job inside their copy constructor.
    fn save(&self) {
        self.base.save();
        self.d_saved
            .borrow_mut()
            .push((self.d_iter.get(), self.d_lastsave.get()));
        // We save the d_size in d_lastsave and we should never destruct
        // below this indices before the corresponding restore.
        self.d_lastsave.set(self.base.d_size.get());
    }

    /// Implementation of mandatory ContextObj method restore: simply
    /// restores the previous size, iter and lastsave indices. Note that the
    /// list pointer and the allocated size are not changed.
    fn restore(&self) {
        let (d_iter, d_lastsave) = self
            .d_saved
            .borrow_mut()
            .pop()
            .expect("a CDQueue restored without a saved copy");
        self.d_iter.set(d_iter);
        self.d_lastsave.set(d_lastsave);
        self.base.restore();
    }
}

impl<T: 'static, C: CleanUp<T> + 'static> CDQueue_obj<T, C> {
    /// Returns true if the queue is empty in the current context.
    pub fn empty(&self) -> bool {
        Assert!(self.d_iter.get() <= self.base.d_size.get());
        self.d_iter.get() == self.base.d_size.get()
    }

    /// Returns the number of elements that have not been dequeued in the
    /// context.
    pub fn size(&self) -> usize {
        self.base.d_size.get() - self.d_iter.get()
    }

    /// Enqueues an element in the current context.
    pub fn push(&self, data: &T)
    where
        T: Clone,
    {
        // eikon: ParentType::push_back, with this object as the one made
        // current.
        self.makeCurrent();
        self.base.d_list.borrow_mut().push(data.clone());
        self.base.d_size.set(self.base.d_size.get() + 1);
    }

    /// Delete next element. The destructor of this object will be called
    /// eventually but not necessarily during the call of this function.
    pub fn pop(&self) {
        Assert!(!self.empty(), "Attempting to pop from an empty queue.");
        self.makeCurrent();
        self.d_iter.set(self.d_iter.get() + 1);
        if self.empty() && self.d_lastsave.get() != self.base.d_size.get() {
            // Some elements have been enqueued and dequeued in the same
            // context and now the queue is empty we can destruct them.
            self.base.truncateList(self.d_lastsave.get());
            Assert!(self.base.d_size.get() == self.d_lastsave.get());
            self.d_iter.set(self.d_lastsave.get());
        }
    }

    /// Returns a reference to the next element on the queue.
    pub fn front(&self) -> Ref<'_, T> {
        Assert!(!self.empty(), "No front in an empty queue.");
        let d_iter = self.d_iter.get();
        Ref::map(self.base.d_list.borrow(), |d_list| &d_list[d_iter])
    }

    /// Returns the most recent item added to the queue.
    pub fn back(&self) -> Ref<'_, T> {
        Assert!(!self.empty(), "CDQueue::back() called on empty list");
        let d_size = self.base.d_size.get();
        Ref::map(self.base.d_list.borrow(), |d_list| &d_list[d_size - 1])
    }

    pub fn begin(&self) -> const_iterator<'_, T> {
        self.base.begin().advance(self.d_iter.get())
    }
}
