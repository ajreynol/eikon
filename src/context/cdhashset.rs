//! Port of src/context/cdhashset.h, and of src/context/cdhashset_forward.h,
//! which declares CDHashSet with its default template argument.
//!
//! Context-dependent set class.
//!
//! eikon: CDHashSet derives from `CDInsertHashMap<V, bool>` (protected), and
//! holds it as `base`. The hash function `HashFcn` is the value's `Hash`, as
//! for CDHashMap. `begin()` lends the underlying hash map, whose keys are
//! the set's elements, and `key_begin()` the stack of elements, as `Ref`s,
//! to iterate on; `end()` and `key_end()` are not ported, and `find(v) !=
//! end()` is `contains(v)`. The operators `new` and `delete` and
//! `deleteSelf` are not ported, since Rust owns the set.

use std::cell::Ref;
use std::collections::VecDeque;
use std::hash::Hash;

use crate::context::cdinsert_hashmap::CDInsertHashMap;
use crate::context::context::Context;
use crate::util::hash::HashMap;

pub struct CDHashSet<V: Hash + Eq + Clone + 'static> {
    base: CDInsertHashMap<V, bool>,
}

impl<V: Hash + Eq + Clone + 'static> CDHashSet<V> {
    pub fn new(context: &Context) -> CDHashSet<V> {
        CDHashSet {
            base: CDInsertHashMap::new(context),
        }
    }

    pub fn size(&self) -> usize {
        self.base.size()
    }

    pub fn empty(&self) -> bool {
        self.base.empty()
    }

    pub fn insert(&self, v: &V) -> bool {
        self.base.insert_safe(v, &true)
    }

    pub fn contains(&self, v: &V) -> bool {
        self.base.contains(v)
    }

    pub fn begin(&self) -> Ref<'_, HashMap<V, bool>> {
        self.base.begin()
    }

    pub fn key_begin(&self) -> Ref<'_, VecDeque<V>> {
        self.base.key_begin()
    }
}
