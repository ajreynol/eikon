//! Port of src/util/hash.h.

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
