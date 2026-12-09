//! Port of src/context/cdlist.h, and of src/context/cdlist_forward.h, which
//! declares CDList with its default template arguments.
//!
//! Context-dependent list class (only supports append).
//!
//! This list only supports appending to the list; on backtrack, the list is
//! simply shortened.
//!
//! eikon: `CDList<T, C>` is a handle that owns a `CDList_obj<T, C>`, as a
//! `CDO` does (src/context/cdo.rs). The template argument `Allocator`, which
//! cvc5 always leaves at `std::allocator<T>`, is left out. The role of the
//! clean up function `CleanUp` is the trait `CleanUp`, whose `call` is its
//! `operator()`. `operator[]` is the method `index`, and it and `back()`
//! lend the element as a `Ref`; `begin()` is a Rust iterator, which is also
//! its end (`end()` is not ported), and lends each element as a `Ref`.
//! Elements are destroyed from the back, as libc++ destroys them in
//! `erase` and in `~vector` (docs/porting.md, "Order of destruction").

use std::cell::{Cell, Ref, RefCell};
use std::ops::Deref;
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::context::context::{Context, ContextObj, ContextObj_data};
use crate::context::default_clean_up::DefaultCleanUp;

/// eikon: the role of CDList's template argument `CleanUp`, a function
/// object called on each element that a pop removes.
pub trait CleanUp<T> {
    /// `operator()(T& elem)`
    fn call(&self, elem: &mut T);
}

/// Generic context-dependent dynamic array. Note that for efficiency, this
/// implementation makes the following assumption: Over time, objects are
/// only added to the list. Objects are only removed when a pop restores the
/// list to a previous state.
pub struct CDList<T: 'static, C: CleanUp<T> + 'static = DefaultCleanUp> {
    d_obj: Rc<CDList_obj<T, C>>,
}

/// eikon: the object that a `CDList<T, C>` owns.
pub struct CDList_obj<T: 'static, C: CleanUp<T> + 'static = DefaultCleanUp> {
    base: ContextObj_data,

    /// d_list is a vector of objects of type T.
    pub(crate) d_list: RefCell<Vec<T>>,

    /// Number of objects in d_list
    pub(crate) d_size: Cell<usize>,

    /// Whether to call the destructor when items are popped from the list.
    /// True by default, but can be set to false by setting the second
    /// argument in the constructor to false.
    d_callCleanup: bool,

    /// The CleanUp functor.
    d_cleanUp: C,

    /// eikon: the d_size of the saved copies, the most recent last.
    d_saved: RefCell<Vec<usize>>,
}

impl<T: 'static, C: CleanUp<T> + Default + 'static> CDList<T, C> {
    /// Main constructor: d_list starts with size 0
    ///
    /// Optionally, a cleanup callback can be specified, which is called on
    /// every element that gets removed during a pop. The callback is only
    /// used when callCleanup is true. Note: the destructor of the elements
    /// in the list is called regardless of whether callCleanup is true or
    /// false.
    pub fn new(context: &Context, callCleanup: Option<bool>, cleanup: Option<C>) -> CDList<T, C> {
        CDList {
            d_obj: Rc::new_cyclic(|this| {
                CDList_obj::new(context, this.clone(), callCleanup, cleanup)
            }),
        }
    }
}

impl<T: 'static, C: CleanUp<T> + 'static> Deref for CDList<T, C> {
    type Target = CDList_obj<T, C>;

    fn deref(&self) -> &CDList_obj<T, C> {
        &self.d_obj
    }
}

impl<T: 'static, C: CleanUp<T> + Default + 'static> CDList_obj<T, C> {
    /// eikon: the constructor, for `CDList::new` and for the classes
    /// derived from CDList, which give the object being made as `this`.
    pub fn new(
        context: &Context,
        this: Weak<dyn ContextObj>,
        callCleanup: Option<bool>,
        cleanup: Option<C>,
    ) -> CDList_obj<T, C> {
        CDList_obj {
            base: ContextObj_data::new(context, this),
            d_list: RefCell::new(Vec::new()),
            d_size: Cell::new(0),
            d_callCleanup: callCleanup.unwrap_or(true),
            d_cleanUp: cleanup.unwrap_or_default(),
            d_saved: RefCell::new(Vec::new()),
        }
    }
}

impl<T: 'static, C: CleanUp<T> + 'static> CDList_obj<T, C> {
    /// Return the current size of (i.e. valid number of objects in) the
    /// list.
    pub fn size(&self) -> usize {
        self.d_list.borrow().len()
    }

    /// Return true iff there are no valid objects in the list.
    pub fn empty(&self) -> bool {
        self.d_list.borrow().is_empty()
    }

    /// Add an item to the end of the list. This method uses the copy
    /// constructor of T, so the type has to support it. As a result, this
    /// method cannot be used with types that do not have a copy constructor
    /// such as std::unique_ptr. Use CDList::emplace_back() instead of
    /// CDList::push_back() to avoid this issue.
    pub fn push_back(&self, data: &T)
    where
        T: Clone,
    {
        self.makeCurrent();
        self.d_list.borrow_mut().push(data.clone());
        self.d_size.set(self.d_size.get() + 1);
    }

    /// Construct an item to the end of the list. This method constructs the
    /// item in-place (similar to std::vector::emplace_back()), so it can be
    /// used for types that do not have a copy constructor such as
    /// std::unique_ptr.
    pub fn emplace_back(&self, data: T) {
        self.makeCurrent();
        self.d_list.borrow_mut().push(data);
        self.d_size.set(self.d_size.get() + 1);
    }

    /// `operator[]`. Access to the ith item in the list.
    pub fn index(&self, i: usize) -> Ref<'_, T> {
        Assert!(
            i < self.d_size.get(),
            "index out of bounds in CDList::operator[]"
        );
        Ref::map(self.d_list.borrow(), |d_list| &d_list[i])
    }

    /// Returns the most recent item added to the list.
    pub fn back(&self) -> Ref<'_, T> {
        Assert!(self.d_size.get() > 0, "CDList::back() called on empty list");
        let d_size = self.d_size.get();
        Ref::map(self.d_list.borrow(), |d_list| &d_list[d_size - 1])
    }

    /// Returns an iterator pointing to the first item in the list.
    pub fn begin(&self) -> const_iterator<'_, T> {
        const_iterator {
            d_list: self.d_list.borrow(),
            d_i: 0,
        }
    }

    /// Given a size parameter smaller than d_size, truncateList() removes
    /// the elements from the end of the list until d_size equals size.
    ///
    /// WARNING! You should only use this function when you know what you
    /// are doing. This is a primitive operation with strange context
    /// dependent behavior! It is up to the user of the function to ensure
    /// that the saved d_size values at lower context levels are less than or
    /// equal to size.
    pub fn truncateList(&self, size: usize) {
        Assert!(size <= self.d_size.get());
        if self.d_callCleanup {
            while self.d_size.get() != size {
                self.d_size.set(self.d_size.get() - 1);
                let mut d_list = self.d_list.borrow_mut();
                self.d_cleanUp.call(&mut d_list[self.d_size.get()]);
            }
        } else {
            self.d_size.set(size);
        }
        // Note that std::vector::resize() would require a default constructor
        // for the elements in std::vector
        //
        // eikon: erased from the back, as libc++ does.
        let erased = {
            let mut d_list = self.d_list.borrow_mut();
            let d_size = self.d_size.get();
            d_list.split_off(d_size)
        };
        destroyFromBack(erased);
    }
}

/// eikon: drops the elements of a vector from the back, as libc++ destroys
/// them.
fn destroyFromBack<T>(mut v: Vec<T>) {
    while let Some(elem) = v.pop() {
        drop(elem);
    }
}

impl<T: 'static, C: CleanUp<T> + 'static> ContextObj for CDList_obj<T, C> {
    fn ContextObj_data(&self) -> &ContextObj_data {
        &self.base
    }

    /// Implementation of mandatory ContextObj method save: simply copies the
    /// current size to a copy using the copy constructor (the pointer and
    /// the allocated size are *not* copied as they are not restored on a
    /// pop). The saved information is allocated using the
    /// ContextMemoryManager.
    fn save(&self) {
        self.d_saved.borrow_mut().push(self.d_size.get());
    }

    /// Implementation of mandatory ContextObj method restore: simply
    /// restores the previous size. Note that the list pointer and the
    /// allocated size are not changed.
    fn restore(&self) {
        let size = self
            .d_saved
            .borrow_mut()
            .pop()
            .expect("a CDList restored without a saved copy");
        self.truncateList(size);
    }
}

impl<T: 'static, C: CleanUp<T> + 'static> Drop for CDList_obj<T, C> {
    /// Destructor: delete the list
    fn drop(&mut self) {
        self.destroy();
        if self.d_callCleanup {
            self.truncateList(0);
        }
        // eikon: ~vector, from the back.
        destroyFromBack(std::mem::take(self.d_list.get_mut()));
    }
}

/// `CDList<T>::const_iterator`, the iterator of the underlying
/// `std::vector<T>`, which lends each element as a `Ref`.
pub struct const_iterator<'a, T> {
    d_list: Ref<'a, Vec<T>>,
    d_i: usize,
}

impl<'a, T> const_iterator<'a, T> {
    /// eikon: the iterator `n` elements on (`begin() + n`).
    pub fn advance(mut self, n: usize) -> const_iterator<'a, T> {
        self.d_i += n;
        self
    }
}

impl<'a, T> Iterator for const_iterator<'a, T> {
    type Item = Ref<'a, T>;

    fn next(&mut self) -> Option<Ref<'a, T>> {
        if self.d_i < self.d_list.len() {
            let i = self.d_i;
            self.d_i += 1;
            Some(Ref::map(Ref::clone(&self.d_list), |d_list| &d_list[i]))
        } else {
            None
        }
    }
}

impl<'a, T: 'static, C: CleanUp<T> + 'static> IntoIterator for &'a CDList<T, C> {
    type Item = Ref<'a, T>;
    type IntoIter = const_iterator<'a, T>;

    fn into_iter(self) -> const_iterator<'a, T> {
        self.begin()
    }
}
