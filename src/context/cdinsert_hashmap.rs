//! Port of src/context/cdinsert_hashmap.h, and of
//! src/context/cdinsert_hashmap_forward.h, which declares CDInsertHashMap
//! with its default template argument.
//!
//! Context-dependent insert only hashmap built using trail of edits
//!
//! Context-dependent hashmap that only allows for one insertion per element.
//! This can be viewed as a highly restricted version of CDHashMap.
//! It is significantly lighter in memory usage than CDHashMap.
//!
//! See also:
//!  CDTrailHashMap : A lightweight CD hash map with poor iteration
//!    characteristics and some quirks in usage.
//!  CDHashMap : A fully featured CD hash map. (The closest to <ext/hash_map>)
//!
//! Notes:
//! - To iterate efficiently over the elements use the key_iterators.
//! - operator[] is only supported as a const derefence (must succeed).
//! - insert(k) must always work.
//! - Use insert_safe if you want to check if the element has been inserted
//!   and only insert if it has not yet been.
//! - Does not accept TNodes as keys.
//!
//! eikon: `CDInsertHashMap<K, D>` is a handle that owns a
//! `CDInsertHashMap_obj<K, D>`, as a `CDO` does (src/context/cdo.rs). The
//! hash function `HashFcn` is the key's `Hash`, as for CDHashMap. `begin()`
//! lends the hash map and `key_begin()` the stack of keys, as `Ref`s, to
//! iterate on; `end()` and `key_end()` are not ported. `find` returns the
//! data, `None` for `end()`, and `operator[]` is the method `index`. Rust
//! cannot refuse TNode keys as cvc5's specialization does. Not ported:
//! `InsertHashMap::push_front` and `pop_front`, which nothing calls. An
//! entry of the hash map is destroyed data first, as cvc5's `std::pair` is,
//! and the hash map before the keys (docs/porting.md, "Order of
//! destruction").

use std::cell::{Cell, Ref, RefCell};
use std::collections::VecDeque;
use std::hash::Hash;
use std::ops::Deref;
use std::rc::Rc;

use crate::Assert;
use crate::context::context::{Context, ContextObj, ContextObj_data};
use crate::util::hash::HashMap;

pub struct InsertHashMap<K: Hash + Eq + Clone, D> {
    /// A list of the keys in the map maintained as a stack.
    d_keys: VecDeque<K>,

    /// The hash_map used for element lookup.
    d_hashMap: HashMap<K, D>,
}

impl<K: Hash + Eq + Clone, D> InsertHashMap<K, D> {
    fn new() -> InsertHashMap<K, D> {
        InsertHashMap {
            d_keys: VecDeque::new(),
            d_hashMap: HashMap::default(),
        }
    }

    /// Returns an iterator to the begining of the HashMap.
    /// Acts like a hash_map::const_iterator.
    pub fn begin(&self) -> &HashMap<K, D> {
        &self.d_hashMap
    }

    /// Returns an iterator to the Key k of the map.
    /// See hash_map::find()
    pub fn find(&self, k: &K) -> Option<&D> {
        self.d_hashMap.get(k)
    }

    /// Returns an iterator to the start of the set of keys.
    pub fn key_begin(&self) -> &VecDeque<K> {
        &self.d_keys
    }

    /// Returns true if the map is empty.
    pub fn empty(&self) -> bool {
        self.d_keys.is_empty()
    }

    /// Returns the number of elements in the map.
    pub fn size(&self) -> usize {
        self.d_keys.len()
    }

    /// Returns true if k is a mapped key.
    pub fn contains(&self, k: &K) -> bool {
        self.find(k).is_some()
    }

    /// `operator[]`. Returns a reference the data mapped by k.
    /// This must succeed.
    pub fn index(&self, k: &K) -> &D {
        let ci = self.find(k);
        Assert!(ci.is_some());
        ci.unwrap()
    }

    /// Inserts an element into the map, and pushes its key onto the
    /// back on the stack. The key inserted must be not be currently mapped.
    pub fn push_back(&mut self, k: &K, d: D) {
        Assert!(!self.contains(k));
        self.d_hashMap.insert(k.clone(), d);
        self.d_keys.push_back(k.clone());
    }

    /// Pops the key at the back of the stack off and removes its key from
    /// the map.
    pub fn pop_back(&mut self) {
        Assert!(!self.empty());
        let back = self.d_keys.back().unwrap();
        let (key, data) = self.d_hashMap.remove_entry(back).unwrap();
        // eikon: as cvc5's pair is destroyed
        drop(data);
        drop(key);

        self.d_keys.pop_back();
    }

    /// Pops the back of the stack until the size is below s.
    pub fn pop_to_size(&mut self, s: usize) {
        while self.size() > s {
            self.pop_back();
        }
    }
}

impl<K: Hash + Eq + Clone, D> Drop for InsertHashMap<K, D> {
    /// eikon: the hash map, each entry data first, and then the keys.
    fn drop(&mut self) {
        for (key, data) in std::mem::take(&mut self.d_hashMap) {
            drop(data);
            drop(key);
        }
    }
}

pub struct CDInsertHashMap<K: Hash + Eq + Clone + 'static, D: 'static> {
    d_obj: Rc<CDInsertHashMap_obj<K, D>>,
}

/// eikon: the object that a `CDInsertHashMap<K, D>` owns.
pub struct CDInsertHashMap_obj<K: Hash + Eq + Clone + 'static, D: 'static> {
    base: ContextObj_data,

    /// An InsertHashMap that backs all of the data.
    d_insertMap: RefCell<InsertHashMap<K, D>>,

    /// For restores, we need to keep track of the previous size.
    d_size: Cell<usize>,

    /// eikon: the d_size of the saved copies, the most recent last.
    d_saved: RefCell<Vec<usize>>,
}

impl<K: Hash + Eq + Clone + 'static, D: 'static> ContextObj for CDInsertHashMap_obj<K, D> {
    fn ContextObj_data(&self) -> &ContextObj_data {
        &self.base
    }

    /// Implementation of mandatory ContextObj method save: simply copies the
    /// current size information to a copy using the copy constructor (the
    /// pointer and the allocated size are *not* copied as they are not
    /// restored on a pop). The saved information is allocated using the
    /// ContextMemoryManager.
    fn save(&self) {
        self.d_saved.borrow_mut().push(self.d_size.get());
    }

    /// Implementation of mandatory ContextObj method restore: restore to the
    /// previous size taking into account the number of new pushFront calls.
    fn restore(&self) {
        let oldSize = self
            .d_saved
            .borrow_mut()
            .pop()
            .expect("a CDInsertHashMap restored without a saved copy");

        let restoreSize = oldSize;
        self.d_insertMap.borrow_mut().pop_to_size(restoreSize);
        self.d_size.set(restoreSize);
        Assert!(self.d_insertMap.borrow().size() == self.d_size.get());
    }
}

impl<K: Hash + Eq + Clone + 'static, D: 'static> CDInsertHashMap<K, D> {
    pub fn new(context: &Context) -> CDInsertHashMap<K, D> {
        let d_obj = Rc::new_cyclic(|this| CDInsertHashMap_obj {
            base: ContextObj_data::new(context, this.clone()),
            d_insertMap: RefCell::new(InsertHashMap::new()),
            d_size: Cell::new(0),
            d_saved: RefCell::new(Vec::new()),
        });
        Assert!(d_obj.d_insertMap.borrow().size() == d_obj.d_size.get());
        CDInsertHashMap { d_obj }
    }
}

impl<K: Hash + Eq + Clone + 'static, D: 'static> Deref for CDInsertHashMap<K, D> {
    type Target = CDInsertHashMap_obj<K, D>;

    fn deref(&self) -> &CDInsertHashMap_obj<K, D> {
        &self.d_obj
    }
}

impl<K: Hash + Eq + Clone + 'static, D: 'static> Drop for CDInsertHashMap_obj<K, D> {
    /// Destructor: delete the map
    fn drop(&mut self) {
        self.destroy();
    }
}

impl<K: Hash + Eq + Clone + 'static, D: 'static> CDInsertHashMap_obj<K, D> {
    /// Returns true if the map is empty in the current context.
    pub fn empty(&self) -> bool {
        self.d_size.get() == 0
    }

    /// Returns true the size of the map in the current context.
    pub fn size(&self) -> usize {
        self.d_size.get()
    }

    /// Inserts an element into the map.
    /// The key inserted must be not be currently mapped.
    /// This is implemented using d_insertMap.push_back().
    pub fn insert(&self, k: &K, d: &D)
    where
        D: Clone,
    {
        self.makeCurrent();
        self.d_size.set(self.d_size.get() + 1);
        self.d_insertMap.borrow_mut().push_back(k, d.clone());
        Assert!(self.d_insertMap.borrow().size() == self.d_size.get());
    }

    /// Checks if the key k is mapped already.
    /// If it is, this returns false.
    /// Otherwise it is inserted and this returns true.
    pub fn insert_safe(&self, k: &K, d: &D) -> bool
    where
        D: Clone,
    {
        if self.contains(k) {
            false
        } else {
            self.insert(k, d);
            true
        }
    }

    /// Returns true if k is a mapped key in the context.
    pub fn contains(&self, k: &K) -> bool {
        self.d_insertMap.borrow().contains(k)
    }

    /// `operator[]`. Returns a reference the data mapped by k. k must be in
    /// the map in this context.
    pub fn index(&self, k: &K) -> Ref<'_, D> {
        Ref::map(self.d_insertMap.borrow(), |m| m.index(k))
    }

    /// Returns a const_iterator to the value_type if k is a mapped key in
    /// the context.
    pub fn find(&self, k: &K) -> Option<Ref<'_, D>> {
        Ref::filter_map(self.d_insertMap.borrow(), |m| m.find(k)).ok()
    }

    /// Returns an iterator to the begining of the map. Acts like a
    /// hash_map::const_iterator.
    pub fn begin(&self) -> Ref<'_, HashMap<K, D>> {
        Ref::map(self.d_insertMap.borrow(), InsertHashMap::begin)
    }

    /// Returns an iterator to the start of the set of keys. Use this to
    /// efficiently iterate over the elements.
    pub fn key_begin(&self) -> Ref<'_, VecDeque<K>> {
        Ref::map(self.d_insertMap.borrow(), InsertHashMap::key_begin)
    }
}
