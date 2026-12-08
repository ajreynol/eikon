//! Port of src/expr/kind_map.h.
//!
//! eikon: `std::bitset<LAST_KIND>` is an array of 64-bit words.

use crate::AssertArgument;
use crate::expr::kind::Kind;

/// The number of 64-bit words of the bitmap.
const NWORDS: usize = (Kind::LAST_KIND as usize).div_ceil(64);

/// A very simple bitmap for Kinds
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct KindMap {
    /// The bitmap
    d_bits: [u64; NWORDS],
}

impl KindMap {
    /// Set the bit for k
    pub fn set(&mut self, k: Kind) {
        let i = Self::fromKind(k);
        self.d_bits[i / 64] |= 1u64 << (i % 64);
    }

    /// Reset the bit for k
    pub fn reset(&mut self, k: Kind) {
        let i = Self::fromKind(k);
        self.d_bits[i / 64] &= !(1u64 << (i % 64));
    }

    /// Check whether the bit for k is set
    pub fn test(&self, k: Kind) -> bool {
        let i = Self::fromKind(k);
        (self.d_bits[i / 64] >> (i % 64)) & 1 != 0
    }

    /// Convert kind to std::size_t and check bounds
    fn fromKind(k: Kind) -> usize {
        AssertArgument!(k >= Kind::new(0) && k < Kind::LAST_KIND, k, "invalid kind");
        k as i32 as usize
    }
}

/// Check whether the bit for k is set
impl std::ops::Index<Kind> for KindMap {
    type Output = bool;

    fn index(&self, k: Kind) -> &bool {
        if self.test(k) { &true } else { &false }
    }
}
