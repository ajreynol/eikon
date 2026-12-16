//! Port of src/util/sampler.{h,cpp}.
//!
//! The Sampler class can be used to generate random values of different sorts
//! with biased and unbiased distributions.
//!
//! eikon: the static class is a unit struct with associated functions. Left
//! out, for what safe mode excludes: `pickFpUniform`, `pickFpBiased` and the
//! constant `probSpecial`, which make floating-point values (safe mode
//! disables the theory, and eikon has no floating-point values).

use crate::util::bitvector::BitVector;
use crate::util::random::Random;

pub struct Sampler;

impl Sampler {
    /// Generates a random, uniform bit-vector value.
    pub fn pickBvUniform(sz: u32) -> BitVector {
        let rnd = Random::getRandom();

        let mut ss = String::new();
        for _ in 0..sz {
            ss.push_str(if rnd.pickWithProb(0.5) { "1" } else { "0" });
        }

        BitVector::new_str(&ss, Some(2))
    }
}
