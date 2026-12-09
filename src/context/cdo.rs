//! Port of src/context/cdo.h.
//!
//! A context-dependent object.
//!
//! eikon: `CDO<T>` is a handle that owns the object, a `CDO_obj<T>` in an
//! `Rc`, which the scopes reach through a `Weak` (src/context/context.rs);
//! the handle dereferences to it, which has cvc5's methods. `get()` lends
//! the data as a `Ref`, since a pop changes it through the scope. The
//! copies that `save` makes are kept in the object. `operator T()` is not
//! ported: `*cdo.get()` or `cdo.get().clone()` reads the data, and `set`
//! is `operator=`.

use std::cell::{Ref, RefCell};
use std::ops::Deref;
use std::rc::Rc;

use crate::context::context::{Context, ContextObj, ContextObj_data};

/// Most basic template for context-dependent objects. Simply makes a copy
/// (using the copy constructor) of class T when saving, and copies it back
/// (using operator=) during restore.
pub struct CDO<T: Clone + Default + 'static> {
    d_obj: Rc<CDO_obj<T>>,
}

/// eikon: the object that a `CDO<T>` owns.
pub struct CDO_obj<T: Clone + Default + 'static> {
    base: ContextObj_data,

    /// The data of type T being stored in this context-dependent object.
    d_data: RefCell<T>,

    /// eikon: the data of the saved copies, the most recent last.
    d_saved: RefCell<Vec<T>>,
}

impl<T: Clone + Default + 'static> CDO<T> {
    /// `CDO(Context* context)`: main constructor - uses default constructor
    /// for T to create the initial value of d_data.
    ///
    /// `CDO(Context* context, const T& data)`: constructor from object of
    /// type T. Creates a ContextObj and sets the data to the given data
    /// value. Note that this value is only valid in the current Scope. If
    /// the Scope is popped, the value will revert to whatever is assigned by
    /// the default constructor for T
    pub fn new(context: &Context, data: Option<&T>) -> CDO<T> {
        let d_obj = Rc::new_cyclic(|this| CDO_obj {
            base: ContextObj_data::new(context, this.clone()),
            d_data: RefCell::new(T::default()),
            d_saved: RefCell::new(Vec::new()),
        });
        if let Some(data) = data {
            d_obj.makeCurrent();
            d_obj.assign(data);
        }
        CDO { d_obj }
    }
}

impl<T: Clone + Default + 'static> Deref for CDO<T> {
    type Target = CDO_obj<T>;

    fn deref(&self) -> &CDO_obj<T> {
        &self.d_obj
    }
}

impl<T: Clone + Default + 'static> CDO_obj<T> {
    /// eikon: `d_data = data`. The old data is dropped once the data is
    /// no longer borrowed.
    fn assign(&self, data: &T) {
        let old = std::mem::replace(&mut *self.d_data.borrow_mut(), data.clone());
        drop(old);
    }

    /// Set the data in the CDO. First call makeCurrent.
    pub fn set(&self, data: &T) {
        self.makeCurrent();
        self.assign(data);
    }

    /// Get the current data from the CDO. Read-only.
    pub fn get(&self) -> Ref<'_, T> {
        self.d_data.borrow()
    }
}

impl<T: Clone + Default + 'static> ContextObj for CDO_obj<T> {
    fn ContextObj_data(&self) -> &ContextObj_data {
        &self.base
    }

    /// Implementation of mandatory ContextObj method save: simply copies the
    /// current data to a copy using the copy constructor. Memory is
    /// allocated using the ContextMemoryManager.
    fn save(&self) {
        let data = self.d_data.borrow().clone();
        self.d_saved.borrow_mut().push(data);
    }

    /// Implementation of mandatory ContextObj method restore: simply copies
    /// the saved data back from the saved copy using operator= for T.
    ///
    /// eikon: the copy is moved back; cvc5 copies it and destroys it, which
    /// frees the same data at the same point.
    fn restore(&self) {
        let p = self
            .d_saved
            .borrow_mut()
            .pop()
            .expect("a CDO restored without a saved copy");
        let old = std::mem::replace(&mut *self.d_data.borrow_mut(), p);
        drop(old);
    }
}

impl<T: Clone + Default + 'static> Drop for CDO_obj<T> {
    /// Destructor - call destroy() method
    fn drop(&mut self) {
        self.destroy();
    }
}
