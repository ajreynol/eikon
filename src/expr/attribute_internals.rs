//! Port of src/expr/attribute_internals.h.
//!
//! Node attributes' internals: the tables that hold attribute values, and
//! the `Attribute` template, whose instances name attributes.
//!
//! Differences forced by Rust:
//! - The tables are keyed by the id of a NodeValue rather than its address;
//!   both are unique while the value lives, and the NodeManager deletes a
//!   value's attributes when it frees it. Their iterators and the hash
//!   functors `AttrHashFunction` and `AttrBoolHashFunction` are not ported:
//!   eikon only looks values up, sets, erases and clears them.
//! - cvc5 gives each instance of `Attribute<T, value_t>` its id during
//!   static initialization. Rust has no static initializers, so an
//!   attribute's id is given the first time it is asked for, from the same
//!   counters (`LastAttributeId`). The ids are only keys; which attribute
//!   gets which id has no effect.
//! - `typedef expr::Attribute<Tag, T> Name;` is `attribute!(pub Name =
//!   Attribute<Tag, T>);`, which also defines a constant `Name` so that
//!   `n.getAttribute(Name)` reads as cvc5's `n.getAttribute(Name())`. It
//!   gives the id to the tag (`AttrTag<T>`), not to the `Attribute`: Rust's
//!   orphan rule would keep crates other than eikon, such as its tests, from
//!   implementing a trait of eikon's for an `Attribute`, even of their own
//!   tag.
//! - The mapping of value types to tables (`KindValueToTableValueMapping`
//!   and `getTable` of attribute.h) is the trait `AttrValue`.

use std::marker::PhantomData;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::expr::attribute::AttributeManager;
use crate::expr::attribute_unique_id::AttrTableId;
use crate::util::hash::HashMap;

// ATTRIBUTE HASH TABLES =======================================================

/// Returns a 64 bit integer with a single `bit` set when `bit` < 64.
/// Avoids problems in (1 << x) when sizeof(x) <= sizeof(uint64_t).
#[inline]
pub fn GetBitSet(bit: u64) -> u64 {
    const kOne: u64 = 1;
    kOne << bit
}

/// An "AttrHash<V>"---the hash table underlying
/// attributes---is a mapping of pair<unique-attribute-id, Node>
/// to V using a two-level hash+flat_map that favors
/// locality.
pub struct AttrHash<V> {
    /// First level: the NodeValue (eikon: its id); second level: a flat map
    /// from attribute ids to values (`IdMap`), sorted by id.
    d_storage: HashMap<u64, IdMap<V>>,
}

/// Second level flat map uint64_t -> V
pub struct IdMap<V> {
    d_contents: Vec<(u64, V)>,
}

impl<V> IdMap<V> {
    fn find(&self, key: u64) -> Option<usize> {
        self.d_contents.binary_search_by(|a| a.0.cmp(&key)).ok()
    }

    /// The values, which the caller drops.
    pub fn into_values(self) -> impl Iterator<Item = V> {
        self.d_contents.into_iter().map(|p| p.1)
    }
}

impl<V> Default for AttrHash<V> {
    fn default() -> Self {
        AttrHash {
            d_storage: HashMap::default(),
        }
    }
}

impl<V> AttrHash<V> {
    /// `find(std::make_pair(id, nv))`.
    pub fn find(&self, k: (u64, u64)) -> Option<&V> {
        let l2 = self.d_storage.get(&k.1)?;
        l2.find(k.0).map(|i| &l2.d_contents[i].1)
    }

    /// `operator[](std::make_pair(id, nv)) = v`. It returns the value the
    /// pair had, which the caller drops after it no longer borrows the
    /// table.
    pub fn set(&mut self, k: (u64, u64), v: V) -> Option<V> {
        let l2 = self.d_storage.entry(k.1).or_insert_with(|| IdMap {
            d_contents: Vec::new(),
        });
        match l2.d_contents.binary_search_by(|a| a.0.cmp(&k.0)) {
            Ok(i) => Some(std::mem::replace(&mut l2.d_contents[i].1, v)),
            Err(i) => {
                l2.d_contents.insert(i, (k.0, v));
                None
            }
        }
    }

    /// Erases all of the attribute values of a NodeValue. It returns them,
    /// for the caller to drop.
    pub fn eraseBy(&mut self, nv: u64) -> Option<IdMap<V>> {
        self.d_storage.remove(&nv)
    }

    /// Erases the values of the attributes whose ids are in `ids`, which is
    /// sorted. It returns them, for the caller to drop.
    pub fn eraseIds(&mut self, ids: &[u64]) -> Vec<V> {
        let mut erased = Vec::new();
        for l2 in self.d_storage.values_mut() {
            let contents = std::mem::take(&mut l2.d_contents);
            for (id, v) in contents {
                if ids.binary_search(&id).is_ok() {
                    erased.push(v);
                } else {
                    l2.d_contents.push((id, v));
                }
            }
        }
        self.d_storage.retain(|_, l2| !l2.d_contents.is_empty());
        erased
    }

    /// Clears the table. It returns the old contents, for the caller to
    /// drop.
    pub fn clear(&mut self) -> AttrHash<V> {
        std::mem::take(self)
    }

    pub fn size(&self) -> usize {
        self.d_storage.values().map(|l2| l2.d_contents.len()).sum()
    }
}

/// In the bool AttrHash specialization, we just use one word per
/// NodeValue (eikon: per NodeValue id), and the bits of that word are the
/// values of the boolean attributes, by attribute id.
#[derive(Default)]
pub struct AttrHashBool {
    d_storage: HashMap<u64, u64>,
}

impl AttrHashBool {
    /// `find(std::make_pair(id, nv))`: the bit, if the NodeValue has a word.
    pub fn find(&self, k: (u64, u64)) -> Option<bool> {
        self.d_storage
            .get(&k.1)
            .map(|word| (word & GetBitSet(k.0)) != 0)
    }

    /// `operator[](std::make_pair(id, nv)) = b`.
    pub fn set(&mut self, k: (u64, u64), b: bool) {
        let word = self.d_storage.entry(k.1).or_insert(0);
        if b {
            *word |= GetBitSet(k.0);
        } else {
            *word &= !GetBitSet(k.0);
        }
    }

    pub fn erase(&mut self, nv: u64) {
        self.d_storage.remove(&nv);
    }

    pub fn clear(&mut self) {
        self.d_storage.clear();
    }

    pub fn empty(&self) -> bool {
        self.d_storage.is_empty()
    }

    pub fn size(&self) -> usize {
        self.d_storage.len()
    }
}

/// This is the last-attribute-assigner.  IDs are not globally
/// unique; rather, they are unique for each table_value_type.
///
/// eikon: one counter per table, which `AttrValue::lastAttributeId` gives.
pub struct LastAttributeId;

impl LastAttributeId {
    pub fn getNextId(id: &AtomicU64) -> u64 {
        id.fetch_add(1, Ordering::Relaxed)
    }

    pub fn getId(id: &AtomicU64) -> u64 {
        id.load(Ordering::Relaxed)
    }
}

/// eikon: what cvc5 asks of the value type of an attribute: its table
/// (`getTable<T>` and `KindValueToTableValueMapping<T>` in cvc5), whether it
/// has a default value (only `bool` does), and its id counter. The
/// AttributeManager implements it for the types it has tables for.
pub trait AttrValue: Clone + Default + 'static {
    /// `getTable<T>::id`
    const tableId: AttrTableId;
    /// `Attribute<T, value_t>::has_default_value`
    const has_default_value: bool = false;
    /// `LastAttributeId<table_value_type>`'s counter.
    fn lastAttributeId() -> &'static AtomicU64;
    /// `Attribute<T, value_t>::registerAttribute()`
    fn registerAttribute() -> u64 {
        LastAttributeId::getNextId(Self::lastAttributeId())
    }
    /// `getTable<T>::get(am).find(k)`, converted back to a value
    /// (`KindValueToTableValueMapping<T>::convertBack`).
    fn find(am: &AttributeManager, k: (u64, u64)) -> Option<Self>;
    /// `getTable<T>::get(am)[k] = convert(value)`.
    fn set(am: &AttributeManager, k: (u64, u64), value: Self);
}

// ATTRIBUTE DEFINITION ========================================================

/// An "attribute type" structure.
///
/// @param T the tag for the attribute kind.
///
/// @param value_t the underlying value_type for the attribute kind
pub struct Attribute<T, value_t>(PhantomData<(T, value_t)>);

impl<T, value_t> Attribute<T, value_t> {
    pub const fn new() -> Self {
        Attribute(PhantomData)
    }
}

impl<T, value_t> Clone for Attribute<T, value_t> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T, value_t> Copy for Attribute<T, value_t> {}

impl<T, value_t> Default for Attribute<T, value_t> {
    fn default() -> Self {
        Attribute(PhantomData)
    }
}

/// eikon: what an instance of `Attribute<T, value_t>` provides: its value
/// type and its id.
pub trait AttrKind: Copy {
    /// The value type for this attribute.
    type value_type: AttrValue;

    /// Get the unique ID associated to this attribute.
    fn getId() -> u64;
}

/// eikon: the id of `Attribute<T, value_t>`, which `attribute!` implements
/// for the tag `T`.
pub trait AttrTag<value_t> {
    /// `Attribute<T, value_t>::s_id`, given when first asked for.
    fn getId() -> u64;
}

impl<T: AttrTag<value_t>, value_t: AttrValue> AttrKind for Attribute<T, value_t> {
    type value_type = value_t;

    fn getId() -> u64 {
        T::getId()
    }
}

/// `typedef expr::Attribute<Tag, T> Name;`: `attribute!(pub Name =
/// Attribute<Tag, T>);` declares the type `Name`, a constant `Name` of it,
/// and its id, as `Tag`'s `AttrTag<T>`.
#[macro_export]
macro_rules! attribute {
    ($(#[$meta:meta])* $vis:vis $name:ident = Attribute<$tag:ty, $v:ty>) => {
        $(#[$meta])*
        $vis type $name = $crate::expr::attribute_internals::Attribute<$tag, $v>;
        #[allow(non_upper_case_globals, dead_code)]
        $vis const $name: $name = $crate::expr::attribute_internals::Attribute::new();
        impl $crate::expr::attribute_internals::AttrTag<$v> for $tag {
            fn getId() -> u64 {
                static s_id: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
                *s_id.get_or_init(
                    <$v as $crate::expr::attribute_internals::AttrValue>::registerAttribute,
                )
            }
        }
    };
}
