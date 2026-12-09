//! Port of src/util/dense_map.h.
//!
//! This is an abstraction of a Map from unsigned integers to elements
//! of type T.
//!
//! This is an abstraction of a Map from an unsigned integer to elements of
//! type T.
//! This class is designed to provide constant time insertion, deletion,
//! element_of, and fast iteration. This is done by storing backing vectors of
//! size greater than the maximum key.
//! This datastructure is appropriate for heavy use datastructures where the
//! Keys are a dense set of integers.
//!
//! T must support T(), and operator=().
//!
//! The derived utility classes DenseSet and DenseMultiset are also defined.
//!
//! eikon: `T()` and `operator=` are `Default` and `Clone`. `begin()` returns
//! an iterator over the keys, which is also their end, so `end()` is not
//! ported (docs/porting.md, "Conventions to confirm"); `operator[]` is `Index`
//! with a `Key`. The count of `DenseMultiset::add` wraps, as C++'s unsigned
//! arithmetic does. `clear()` drops the elements front to back, where libc++
//! destroys them back to front (docs/porting.md, "Order of destruction").

use std::ops;

use crate::Assert;
use crate::util::index::Index;

pub struct DenseMap<T> {
    // List of the keys in the dense map.
    d_list: KeyList,

    // Each Key in the set is mapped to its position in d_list.
    // Each Key not in the set is mapped to KEY_SENTINEL
    d_posVector: PositionMap,

    // d_image : Key |-> T
    d_image: Vec<T>,
}

pub type Key = Index;
pub type KeyList = Vec<Key>;
type Position = Index;
type PositionMap = Vec<Position>;

impl<T: Default + Clone> Default for DenseMap<T> {
    fn default() -> Self {
        DenseMap {
            d_list: KeyList::new(),
            d_posVector: PositionMap::new(),
            d_image: Vec::new(),
        }
    }
}

impl<T: Default + Clone> DenseMap<T> {
    const POSITION_SENTINEL: Position = Position::MAX;

    /** Returns the number of elements in the set. */
    pub fn size(&self) -> usize {
        self.d_list.len()
    }

    /** Returns true if the map is empty(). */
    pub fn empty(&self) -> bool {
        self.d_list.is_empty()
    }

    /// Similar to a std::vector::clear().
    ///
    /// Invalidates iterators.
    pub fn clear(&mut self) {
        self.d_list.clear();
        self.d_posVector.clear();
        self.d_image.clear();
        Assert!(self.empty());
    }

    /// Similar to a clear(), but the datastructures are not reset in size.
    /// Invalidates iterators.
    pub fn purge(&mut self) {
        while !self.empty() {
            self.pop_back();
        }
        Assert!(self.empty());
    }

    /** Returns true if k is a key of this datastructure. */
    pub fn isKey(&self, x: Key) -> bool {
        if x as usize >= self.allocated() {
            false
        } else {
            Assert!((x as usize) < self.allocated());
            self.d_posVector[x as usize] != Self::POSITION_SENTINEL
        }
    }

    /// Maps the key to value in the map.
    /// Invalidates iterators.
    pub fn set(&mut self, key: Key, value: &T) {
        if key as usize >= self.allocated() {
            self.increaseSize(key);
        }

        if !self.isKey(key) {
            self.d_posVector[key as usize] = self.size() as Position;
            self.d_list.push(key);
        }
        self.d_image[key as usize] = value.clone();
    }

    /** Returns a mutable reference to the element mapped by key. */
    pub fn get(&mut self, key: Key) -> &mut T {
        Assert!(self.isKey(key));
        &mut self.d_image[key as usize]
    }

    /** Returns an iterator over the keys of the map. */
    pub fn begin(&self) -> std::slice::Iter<'_, Key> {
        self.d_list.iter()
    }

    pub fn getKeys(&self) -> &KeyList {
        &self.d_list
    }

    /// Removes the mapping associated with key.
    /// This changes the order of the keys.
    ///
    /// Invalidates iterators.
    pub fn remove(&mut self, x: Key) {
        Assert!(self.isKey(x));
        self.swapToBack(x);
        Assert!(self.d_list.last() == Some(&x));
        self.pop_back();
    }

    /** Returns the key at the back of a non-empty list.*/
    pub fn back(&self) -> Key {
        *self.d_list.last().expect("back() of an empty DenseMap")
    }

    /** Removes the element associated with the last Key from the map. */
    pub fn pop_back(&mut self) {
        Assert!(!self.empty());
        let atBack = self.back();
        self.d_posVector[atBack as usize] = Self::POSITION_SENTINEL;
        self.d_image[atBack as usize] = T::default();
        self.d_list.pop();
    }

    /** Adds at least a constant fraction of the elements in the current map to
     * another map. */
    pub fn splitInto(&mut self, target: &mut DenseMap<T>) {
        let targetSize = (self.size() / 2) as u32;
        while self.size() > targetSize as usize {
            let key = self.back();
            target.set(key, &self[key]);
            self.pop_back();
        }
    }

    /** Adds the current target map to the current map.*/
    pub fn addAll(&mut self, target: &DenseMap<T>) {
        for &k in target.begin() {
            self.set(k, &target[k]);
        }
    }

    fn allocated(&self) -> usize {
        Assert!(self.d_posVector.len() == self.d_image.len());
        self.d_posVector.len()
    }

    fn increaseSize(&mut self, max: Key) {
        Assert!(max as usize >= self.allocated());
        self.d_posVector
            .resize(max as usize + 1, Self::POSITION_SENTINEL);
        self.d_image.resize_with(max as usize + 1, T::default);
    }

    /** Swaps a member x to the back of d_list. */
    fn swapToBack(&mut self, x: Key) {
        Assert!(self.isKey(x));

        let currentPos = self.d_posVector[x as usize];
        let atBack = self.back();

        self.d_list[currentPos as usize] = atBack;
        self.d_posVector[atBack as usize] = currentPos;

        let last = (self.size() - 1) as Position;

        self.d_list[last as usize] = x;
        self.d_posVector[x as usize] = last;
    }
} /* class DenseMap<T> */

/** Returns a const reference to the element mapped by key.*/
impl<T: Default + Clone> ops::Index<Key> for DenseMap<T> {
    type Output = T;
    fn index(&self, key: Key) -> &T {
        Assert!(self.isKey(key));
        &self.d_image[key as usize]
    }
}

/// This provides an abstraction for a set of unsigned integers with similar
/// capabilities as DenseMap. This is implemented as a light wrapper for
/// DenseMap<bool> with an interface designed for use as a set instead of a map.
#[derive(Default)]
pub struct DenseSet {
    d_map: DenseMap<bool>,
}

pub type Element = Key;

impl DenseSet {
    pub fn size(&self) -> usize {
        self.d_map.size()
    }
    pub fn empty(&self) -> bool {
        self.d_map.empty()
    }

    /** See DenseMap's documentation. */
    pub fn purge(&mut self) {
        self.d_map.purge();
    }
    pub fn clear(&mut self) {
        self.d_map.clear();
    }

    pub fn isMember(&self, x: Element) -> bool {
        self.d_map.isKey(x)
    }

    /// Adds an element that is not a member of the set to the set.
    pub fn add(&mut self, x: Element) {
        Assert!(!self.isMember(x));
        self.d_map.set(x, &true);
    }

    /** Adds an element to the set even if it is already an element of the set. */
    pub fn softAdd(&mut self, x: Element) {
        self.d_map.set(x, &true);
    }

    /** Removes an element from the set. */
    pub fn remove(&mut self, x: Element) {
        self.d_map.remove(x);
    }

    pub fn begin(&self) -> std::slice::Iter<'_, Key> {
        self.d_map.begin()
    }

    pub fn back(&self) -> Element {
        self.d_map.back()
    }
    pub fn pop_back(&mut self) {
        self.d_map.pop_back();
    }
} /* class DenseSet */

/// This provides an abstraction for a multiset of unsigned integers with similar
/// capabilities as DenseMap.
/// This is implemented as a light wrapper for DenseMap<bool> with an
/// interface designed for use as a set instead of a map.
#[derive(Default)]
pub struct DenseMultiset {
    d_map: DenseMap<CountType>,
}

pub type CountType = u32;

impl DenseMultiset {
    pub fn size(&self) -> usize {
        self.d_map.size()
    }
    pub fn empty(&self) -> bool {
        self.d_map.empty()
    }

    pub fn purge(&mut self) {
        self.d_map.purge();
    }
    pub fn clear(&mut self) {
        self.d_map.clear();
    }

    pub fn isMember(&self, x: Element) -> bool {
        self.d_map.isKey(x)
    }

    pub fn add(&mut self, x: Element, c: Option<CountType>) {
        let c = c.unwrap_or(1);
        Assert!(c > 0);
        if self.d_map.isKey(x) {
            let n = self.d_map.get(x).wrapping_add(c);
            self.d_map.set(x, &n);
        } else {
            self.d_map.set(x, &c);
        }
    }

    pub fn setCount(&mut self, x: Element, c: CountType) {
        self.d_map.set(x, &c);
    }

    pub fn removeAll(&mut self, x: Element) {
        self.d_map.remove(x)
    }

    pub fn removeOne(&mut self, x: Element) {
        let c = self.count(x);
        match c {
            0 => {}                           // do nothing
            1 => self.removeAll(x),           // remove
            _ => self.d_map.set(x, &(c - 1)), // decrease
        }
    }

    pub fn removeOneOfEverything(&mut self) {
        let keys: KeyList = self.d_map.begin().copied().collect();
        for &i in &keys {
            self.removeOne(i);
        }
    }

    pub fn count(&self, x: Element) -> CountType {
        if self.d_map.isKey(x) {
            self.d_map[x]
        } else {
            0
        }
    }

    pub fn begin(&self) -> std::slice::Iter<'_, Key> {
        self.d_map.begin()
    }

    pub fn back(&self) -> Element {
        self.d_map.back()
    }
    pub fn pop_back(&mut self) {
        self.d_map.pop_back();
    }
} /* class DenseMultiset */
