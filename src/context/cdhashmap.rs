//! Port of src/context/cdhashmap.h, and of src/context/cdhashmap_forward.h,
//! which declares CDHashMap with its default template argument.
//!
//! Context-dependent map class.
//!
//! Generic templated class for a map which must be saved and restored as
//! contexts are pushed and popped. Requires that operator= be defined for the
//! data class, and operator== for the key class. For key types that don't
//! have a std::hash<>, you should provide an explicit HashFcn.
//!
//! See also:
//!  CDInsertHashMap : An "insert-once" CD hash map.
//!  CDTrailHashMap : A lightweight CD hash map with poor iteration
//!    characteristics and some quirks in usage.
//!
//! eikon: `CDHashMap<K, D>` is a handle that owns a `CDHashMap_obj<K, D>`,
//! as a `CDO` does (src/context/cdo.rs). The hash function `HashFcn` is the
//! key's `Hash`, as for eikon's `HashMap` (src/util/hash.rs). The table owns
//! its elements, each a `CDOhash_map` in an `Rc`. The list of the elements
//! in order of insertion links them with `Weak`s, and an element keeps a
//! `Weak` to its map. An iterator yields the element (`Rc<CDOhash_map>`),
//! whose `getKey()` and `get()` are cvc5's `it->first` and `it->second`;
//! `find` returns the element, `None` for `end()`. `operator[]` is the
//! method `index`, which returns the element: `map[k] = d` is
//! `map.index(&k).set(&d)`. `getValue()` and `operator Data()` of an element
//! are not ported, and the comment below that describes cvc5's memory is
//! kept as cvc5 has it. An element that is destroyed destroys its data and
//! then its key, as cvc5's `std::pair` does (docs/porting.md, "Order of
//! destruction").
//!
//! Internal documentation:
//!
//! ```text
//! CDHashMap<> is something of a work in progress at present (26 May 2010),
//! due to some recent discoveries of problems with its internal state. Here
//! are some notes on the internal use of CDOhash_maps that may be useful in
//! figuring out this mess:
//!
//!     So you have a CDHashMap<>.
//!
//!     You insert some (key,value) pairs. Each allocates a CDOhash_map<>
//!     and goes on a doubly-linked list headed by map.d_first and threaded
//!     via CDOhash_map.{d_prev,d_next}. CDOhash_maps are constructed with a
//!     NULL d_map pointer, but then immediately call makeCurrent() and set
//!     the d_map pointer back to the map. At context level 0, this doesn't
//!     lead to anything special. In higher context levels, this stores away
//!     a CDOhash_map with a NULL map pointer at level 0, and a non-NULL map
//!     pointer in the current context level. (Remember that for later.)
//!
//!     When a key is associated to a new value in a CDHashMap, its
//!     associated CDOhash_map calls makeCurrent(), then sets the new value.
//!     The save object is also a CDOhash_map (allocated in context memory).
//!
//!     Now, CDOhash_maps disappear in a variety of ways.
//!
//!     First, you might pop beyond a "modification of the value" scope
//!     level, requiring a re-association of the key to an old value. This
//!     is easy. CDOhash_map::restore() does the work, and the context memory
//!     of the save object is reclaimed as usual.
//!
//!     Second, you might pop beyond a "insert the key" scope level,
//!     requiring that the key be completely removed from the map and its
//!     CDOhash_map object memory freed. Here, the CDOhash_map is restored to
//!     a "NULL-map" state (see above), signaling it to remove itself from
//!     the map completely and put itself on a "trash list" for its scope.
//!
//!     Third, you might delete the cdhashmap(calling
//!     CDHashMap::~CDHashMap()). This first calls destroy(), as per
//!     ContextObj contract, but cdhashmapdoesn't save/restore itself, so
//!     that does nothing at the CDHashMap-level. Then, for each element in
//!     the map, it marks it as being "part of a complete map destruction",
//!     which essentially short-circuits CDOhash_map::restore() (see
//!     CDOhash_map::restore()), then deallocates it.
//!
//!     Fourth, you might clear() the CDHashMap. This does exactly the same
//!     as CDHashMap::~CDHashMap(), except that it doesn't call destroy() on
//!     itself.
//!
//!     ContextObj::deleteSelf() calls the CDOhash_map destructor, then
//!     frees the memory associated to the CDOhash_map.
//!     CDOhash_map::~CDOhash_map() calls destroy(), which restores as much
//!     as possible.
//! ```

use std::cell::{Ref, RefCell};
use std::hash::Hash;
use std::ops::Deref;
use std::rc::{Rc, Weak};

use crate::context::context::{Context, ContextObj, ContextObj_data};
use crate::util::hash::HashMap;
use crate::{Assert, Unreachable};

/// Auxiliary class: almost the same as CDO (see cdo.h)
pub struct CDOhash_map<K, D>
where
    K: Hash + Eq + Clone + Default + 'static,
    D: Clone + Default + 'static,
{
    base: ContextObj_data,

    // The type of the <Key, Data> pair mapped by this class.
    //
    // Implementation:
    // The data and key visible to users of CDHashMap are only visible
    // through const references. Thus the type of dereferencing a
    // CDHashMap<Key, Data>::iterator.second is intended to always be a
    // `const Data&`. (Otherwise, to get a Data& safely, access operations
    // would need to makeCurrent() to get the Data&, which is an
    // unacceptable performance hit.) To allow for the desired updating in
    // other scenarios, we store a std::pair<const Key, const Data> and
    // break the const encapsulation when necessary.
    //
    // eikon: the key and the data, the data in a `RefCell`.
    d_key: K,
    d_data: RefCell<D>,

    /// eikon: null (`None`) until the constructor sets it.
    d_map: RefCell<Option<Weak<CDHashMap_obj<K, D>>>>,

    // Doubly-linked list for keeping track of elements in order of insertion
    //
    // eikon: `Weak::new()` is null.
    d_prev: RefCell<Weak<CDOhash_map<K, D>>>,
    d_next: RefCell<Weak<CDOhash_map<K, D>>>,

    /// eikon: the saved copies, the most recent last: whether their d_map
    /// was not null, and their data. They need no key, as cvc5's copy
    /// constructor says.
    d_saved: RefCell<Vec<(bool, D)>>,
}

impl<K, D> ContextObj for CDOhash_map<K, D>
where
    K: Hash + Eq + Clone + Default + 'static,
    D: Clone + Default + 'static,
{
    fn ContextObj_data(&self) -> &ContextObj_data {
        &self.base
    }

    fn save(&self) {
        // don't need to save the key---and if we do we can get refcounts for
        // Node keys messed up and leak memory
        let saved = (self.d_map.borrow().is_some(), self.d_data.borrow().clone());
        self.d_saved.borrow_mut().push(saved);
    }

    fn restore(&self) {
        let (p_map, p_data) = self
            .d_saved
            .borrow_mut()
            .pop()
            .expect("a CDOhash_map restored without a saved copy");
        let d_map = self.d_map.borrow().clone();
        let p_data = match d_map {
            None => Some(p_data),
            Some(d_map) => {
                let d_map = d_map.upgrade().expect("a CDOhash_map outlives its map");
                if !p_map {
                    // no longer in map (popped beyond first level in which
                    // it was)
                    Assert!(
                        d_map
                            .d_map
                            .borrow()
                            .get(&self.d_key)
                            .is_some_and(|e| std::ptr::eq(&**e, self))
                    );
                    let this = d_map.d_map.borrow_mut().remove(&self.d_key);
                    let d_prev = self.d_prev.borrow().clone();
                    let d_next = self.d_next.borrow().clone();
                    if std::ptr::eq(d_map.d_first.borrow().as_ptr(), self) {
                        if std::ptr::eq(d_next.as_ptr(), self) {
                            Assert!(std::ptr::eq(d_prev.as_ptr(), self));
                            *d_map.d_first.borrow_mut() = Weak::new();
                        } else {
                            *d_map.d_first.borrow_mut() = d_next.clone();
                        }
                    }
                    let next = d_next.upgrade().expect("an element's list is broken");
                    let prev = d_prev.upgrade().expect("an element's list is broken");
                    *next.d_prev.borrow_mut() = d_prev;
                    *prev.d_next.borrow_mut() = d_next;

                    // If we call deleteSelf() here, it re-enters restore().
                    // So, put it on a "trash heap" instead, for later
                    // deletion.
                    //
                    // FIXME multithreading
                    self.enqueueToGarbageCollect();
                    drop(this);
                    Some(p_data)
                } else {
                    // eikon: the copy's data is moved back; cvc5 copies it
                    // and destroys it below, which frees the same data at
                    // the same point.
                    let old = std::mem::replace(&mut *self.d_data.borrow_mut(), p_data);
                    drop(old);
                    None
                }
            }
        };
        // Explicitly call destructors for the key and the data as they will
        // not otherwise get called.
        drop(p_data);
    }
}

impl<K, D> CDOhash_map<K, D>
where
    K: Hash + Eq + Clone + Default + 'static,
    D: Clone + Default + 'static,
{
    /// `CDOhash_map(Context* context, CDHashMap* map, const Key& key, const
    /// Data& data)`
    fn new(
        context: &Context,
        map: &Rc<CDHashMap_obj<K, D>>,
        key: &K,
        data: &D,
    ) -> Rc<CDOhash_map<K, D>> {
        let this = Rc::new_cyclic(|this| CDOhash_map {
            base: ContextObj_data::new(context, this.clone()),
            d_key: key.clone(),
            d_data: RefCell::new(data.clone()),
            d_map: RefCell::new(None),
            d_prev: RefCell::new(Weak::new()),
            d_next: RefCell::new(Weak::new()),
            d_saved: RefCell::new(Vec::new()),
        });
        // Normal map insertion: first makeCurrent(), then set the data and
        // then, later, the map. Order is important; we can't initialize
        // d_map in the constructor init list above, because we want the
        // restore of d_map to NULL to signal us to remove the element from
        // the map.

        this.set(data);
        *this.d_map.borrow_mut() = Some(Rc::downgrade(map));

        let first = map.d_first.borrow().upgrade();
        match first {
            None => {
                *map.d_first.borrow_mut() = Rc::downgrade(&this);
                *this.d_next.borrow_mut() = Rc::downgrade(&this);
                *this.d_prev.borrow_mut() = Rc::downgrade(&this);
            }
            Some(first) => {
                let prev = first.d_prev.borrow().clone();
                *this.d_prev.borrow_mut() = prev.clone();
                *this.d_next.borrow_mut() = Rc::downgrade(&first);
                prev.upgrade()
                    .expect("an element's list is broken")
                    .d_next
                    .replace(Rc::downgrade(&this));
                *first.d_prev.borrow_mut() = Rc::downgrade(&this);
            }
        }
        this
    }

    pub fn set(&self, data: &D) {
        self.makeCurrent();
        let old = std::mem::replace(&mut *self.d_data.borrow_mut(), data.clone());
        drop(old);
    }

    pub fn getKey(&self) -> &K {
        &self.d_key
    }

    pub fn get(&self) -> Ref<'_, D> {
        self.d_data.borrow()
    }

    /// eikon: the next element in order of insertion, `None` after the last.
    pub fn next(&self) -> Option<Rc<CDOhash_map<K, D>>> {
        let d_map = self
            .d_map
            .borrow()
            .as_ref()
            .and_then(Weak::upgrade)
            .expect("an element outside its map");
        let d_next = self.d_next.borrow().clone();
        if Weak::ptr_eq(&d_next, &d_map.d_first.borrow()) {
            None
        } else {
            d_next.upgrade()
        }
    }
}

impl<K, D> Drop for CDOhash_map<K, D>
where
    K: Hash + Eq + Clone + Default + 'static,
    D: Clone + Default + 'static,
{
    fn drop(&mut self) {
        self.destroy();
        // eikon: then ~pair, which destroys the data and then the key.
        drop(std::mem::take(self.d_data.get_mut()));
        drop(std::mem::take(&mut self.d_key));
    }
}

/// Generic templated class for a map which must be saved and restored as
/// contexts are pushed and popped. Requires that operator= be defined for
/// the data class, and operator== for the key class.
pub struct CDHashMap<K, D>
where
    K: Hash + Eq + Clone + Default + 'static,
    D: Clone + Default + 'static,
{
    d_obj: Rc<CDHashMap_obj<K, D>>,
}

/// eikon: the object that a `CDHashMap<K, D>` owns.
pub struct CDHashMap_obj<K, D>
where
    K: Hash + Eq + Clone + Default + 'static,
    D: Clone + Default + 'static,
{
    base: ContextObj_data,

    d_map: RefCell<HashMap<K, Rc<CDOhash_map<K, D>>>>,

    /// eikon: `Weak::new()` is null.
    d_first: RefCell<Weak<CDOhash_map<K, D>>>,
    d_context: Rc<Context>,

    /// eikon: `this`, which the elements keep.
    d_this: Weak<CDHashMap_obj<K, D>>,
}

impl<K, D> ContextObj for CDHashMap_obj<K, D>
where
    K: Hash + Eq + Clone + Default + 'static,
    D: Clone + Default + 'static,
{
    fn ContextObj_data(&self) -> &ContextObj_data {
        &self.base
    }

    // Nothing to save; the elements take care of themselves
    fn save(&self) {
        Unreachable!();
    }

    // Similarly, nothing to restore
    fn restore(&self) {
        Unreachable!();
    }
}

impl<K, D> CDHashMap<K, D>
where
    K: Hash + Eq + Clone + Default + 'static,
    D: Clone + Default + 'static,
{
    pub fn new(context: &Context) -> CDHashMap<K, D> {
        CDHashMap {
            d_obj: Rc::new_cyclic(|this| CDHashMap_obj {
                base: ContextObj_data::new(context, this.clone()),
                d_map: RefCell::new(HashMap::default()),
                d_first: RefCell::new(Weak::new()),
                d_context: context.this(),
                d_this: this.clone(),
            }),
        }
    }
}

impl<K, D> Deref for CDHashMap<K, D>
where
    K: Hash + Eq + Clone + Default + 'static,
    D: Clone + Default + 'static,
{
    type Target = CDHashMap_obj<K, D>;

    fn deref(&self) -> &CDHashMap_obj<K, D> {
        &self.d_obj
    }
}

impl<K, D> Drop for CDHashMap_obj<K, D>
where
    K: Hash + Eq + Clone + Default + 'static,
    D: Clone + Default + 'static,
{
    fn drop(&mut self) {
        self.destroy();
        self.clear();
    }
}

impl<K, D> CDHashMap_obj<K, D>
where
    K: Hash + Eq + Clone + Default + 'static,
    D: Clone + Default + 'static,
{
    pub fn clear(&self) {
        // eikon: the elements in the order of the table, then the table's
        // keys, as `d_map.clear()` destroys them.
        let table = std::mem::take(&mut *self.d_map.borrow_mut());
        let mut keys = Vec::with_capacity(table.len());
        for (key, element) in table {
            // mark it as being a destruction (short-circuit restore())
            *element.d_map.borrow_mut() = None;
            // element->deleteSelf()
            drop(element);
            keys.push(key);
        }
        drop(keys);
        *self.d_first.borrow_mut() = Weak::new();
    }

    // The usual operators of map

    pub fn size(&self) -> usize {
        self.d_map.borrow().len()
    }

    pub fn empty(&self) -> bool {
        self.d_map.borrow().is_empty()
    }

    pub fn count(&self, k: &K) -> usize {
        usize::from(self.d_map.borrow().contains_key(k))
    }

    /// `operator[]`. If a key is not present, a new object is created and
    /// inserted
    pub fn index(&self, k: &K) -> Rc<CDOhash_map<K, D>> {
        let existing = self.d_map.borrow().get(k).cloned();
        match existing {
            Some(element) => element,
            None => {
                // create new object
                let element = CDOhash_map::new(&self.d_context, &self.this(), k, &D::default());
                self.d_map.borrow_mut().insert(k.clone(), element.clone());
                element
            }
        }
    }

    pub fn insert(&self, k: &K, d: &D) -> bool {
        let existing = self.d_map.borrow().get(k).cloned();
        match existing {
            None => {
                // create new object
                let element = CDOhash_map::new(&self.d_context, &self.this(), k, d);
                self.d_map.borrow_mut().insert(k.clone(), element);
                true
            }
            Some(element) => {
                element.set(d);
                false
            }
        }
    }

    // Note: no erase(), too much hassle to implement efficiently...

    pub fn begin(&self) -> iterator<K, D> {
        iterator {
            d_it: self.d_first.borrow().upgrade(),
        }
    }

    pub fn find(&self, k: &K) -> Option<Rc<CDOhash_map<K, D>>> {
        self.d_map.borrow().get(k).cloned()
    }

    /// eikon: `this`, counted.
    fn this(&self) -> Rc<CDHashMap_obj<K, D>> {
        self.d_this
            .upgrade()
            .expect("the CDHashMap is being destroyed")
    }
}

/// `CDHashMap<Key, Data>::iterator`: the elements in order of insertion.
/// `typedef iterator const_iterator`.
pub struct iterator<K, D>
where
    K: Hash + Eq + Clone + Default + 'static,
    D: Clone + Default + 'static,
{
    d_it: Option<Rc<CDOhash_map<K, D>>>,
}

impl<K, D> Iterator for iterator<K, D>
where
    K: Hash + Eq + Clone + Default + 'static,
    D: Clone + Default + 'static,
{
    type Item = Rc<CDOhash_map<K, D>>;

    fn next(&mut self) -> Option<Rc<CDOhash_map<K, D>>> {
        let d_it = self.d_it.take()?;
        self.d_it = d_it.next();
        Some(d_it)
    }
}

impl<K, D> IntoIterator for &CDHashMap<K, D>
where
    K: Hash + Eq + Clone + Default + 'static,
    D: Clone + Default + 'static,
{
    type Item = Rc<CDOhash_map<K, D>>;
    type IntoIter = iterator<K, D>;

    fn into_iter(self) -> iterator<K, D> {
        self.begin()
    }
}
