//! Port of src/context/default_clean_up.h.
//!
//! This is a default clean up function for CDList that does nothing.
//!
//! eikon: the role of a clean up function, the template argument `CleanUp`
//! of CDList and CDQueue, is the trait `CleanUp` (src/context/cdlist.rs).
//! `DefaultCleanUp<T>` is one struct for every `T`, which implements it for
//! each.

use crate::context::cdlist::CleanUp;

#[derive(Clone, Copy, Default)]
pub struct DefaultCleanUp;

impl<T> CleanUp<T> for DefaultCleanUp {
    fn call(&self, _elem: &mut T) {}
}
