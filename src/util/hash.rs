//! Port of src/util/hash.h.

use std::hash::{BuildHasherDefault, Hasher};

/// eikon: the map eikon uses where cvc5 uses `std::unordered_map`: std's,
/// with `FxHasher`, which has no random seed, so that a run does not depend
/// on one. Its iteration order is not cvc5's (docs/porting.md, "Hash tables
/// iterate in their own order").
pub type HashMap<K, V> = std::collections::HashMap<K, V, BuildHasherDefault<FxHasher>>;

/// eikon: the set eikon uses where cvc5 uses `std::unordered_set`; see
/// `HashMap`.
pub type HashSet<K> = std::collections::HashSet<K, BuildHasherDefault<FxHasher>>;

/// eikon: the hasher of `HashMap` and `HashSet`: FxHash, the
/// rotate-xor-multiply hash of Firefox and rustc, as the `rustc-hash` crate
/// (version 1) computes it, written out here. Like cvc5's hash of a node, it
/// costs a multiplication for a node's id, where std's SipHash costs rounds
/// of mixing; it is not meant to resist chosen collisions, which a solver's
/// tables need not (docs/porting.md, "Hash tables iterate in their own
/// order").
#[derive(Clone, Copy, Default)]
pub struct FxHasher {
    hash: u64,
}

const FX_SEED: u64 = 0x51_7c_c1_b7_27_22_0a_95;

impl FxHasher {
    #[inline]
    fn add_to_hash(&mut self, i: u64) {
        self.hash = (self.hash.rotate_left(5) ^ i).wrapping_mul(FX_SEED);
    }
}

impl Hasher for FxHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let (words, rest) = bytes.as_chunks::<8>();
        for word in words {
            self.add_to_hash(u64::from_le_bytes(*word));
        }
        if !rest.is_empty() {
            let mut word = [0u8; 8];
            word[..rest.len()].copy_from_slice(rest);
            self.add_to_hash(u64::from_le_bytes(word));
        }
    }

    #[inline]
    fn write_u8(&mut self, i: u8) {
        self.add_to_hash(u64::from(i));
    }

    #[inline]
    fn write_u16(&mut self, i: u16) {
        self.add_to_hash(u64::from(i));
    }

    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.add_to_hash(u64::from(i));
    }

    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.add_to_hash(i);
    }

    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.add_to_hash(i as u64);
    }

    #[inline]
    fn finish(&self) -> u64 {
        self.hash
    }
}

pub mod fnv1a {
    pub const offsetBasis: u64 = 14695981039346656037;

    /// FNV-1a hash algorithm for 64-bit numbers.
    ///
    /// More details here: http://www.isthe.com/chongo/tech/comp/fnv/index.html
    pub fn fnv1a_64(v: u64, hash: Option<u64>) -> u64 {
        let mut hash = hash.unwrap_or(offsetBasis);
        hash ^= v;
        // Compute (hash * 1099511628211)
        hash.wrapping_add(hash << 1)
            .wrapping_add(hash << 4)
            .wrapping_add(hash << 5)
            .wrapping_add(hash << 7)
            .wrapping_add(hash << 8)
            .wrapping_add(hash << 40)
    }
}

/// `struct PairHashFunction<T, U, HashT, HashU>`, given the hashes of the two
/// components.
pub struct PairHashFunction;

impl PairHashFunction {
    pub fn hash(first: usize, second: usize) -> usize {
        let hash = fnv1a::fnv1a_64(first as u64, None);
        fnv1a::fnv1a_64(second as u64, Some(hash)) as usize
    }
}
