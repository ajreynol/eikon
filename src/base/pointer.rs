//! eikon only: following a pointer that does not own its object. Where a
//! cvc5 component keeps a raw pointer or a reference to an object that
//! another owns, eikon keeps a `Weak` (docs/porting.md, "Mutual
//! references"), and `get` follows it. Following one whose object is gone is
//! a bug, where cvc5 would read freed memory, and panics.

use std::rc::{Rc, Weak};

/// A pointer to an object that its holder does not own.
pub trait Pointer<T: ?Sized> {
    /// The object pointed to, which must still exist.
    fn get(&self) -> Rc<T>;
}

impl<T: ?Sized> Pointer<T> for Weak<T> {
    #[track_caller]
    fn get(&self) -> Rc<T> {
        self.upgrade()
            .expect("pointer to an object that no longer exists")
    }
}
