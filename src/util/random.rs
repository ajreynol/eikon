//! Port of src/util/random.{h,cpp}.
//!
//! A random number generator, based on the Mersenne-Twister engine.
//!
//! Not ported: the GMP random state (`d_gmp_randstate` and
//! `getGMPRandstate()`), which only `Integer::mkRandom` reads, for
//! `BitVector::mkRandom`, which only the floating-point unit tests call (the
//! CLN state is for builds without GMP); the overloads of `pick` without
//! bounds, which nothing in cvc5 calls; and `result_type`, which is `u64`.
//!
//! eikon: `getRandom()` returns the thread's generator as an `Rc`, where
//! cvc5 returns a reference to a `static thread_local` object, which Rust
//! cannot lend for longer than a closure. The generator's state is therefore
//! in a `Cell` and a `RefCell`, and its methods take `&self`; each borrows the
//! engine only while it draws, so code that holds the generator (`Random& rnd
//! = Random::getRandom();`) and calls code that draws from it works as in
//! cvc5. `operator()` is the method `call`. The integral and floating-point
//! overloads of `pick` are one generic `pick`, for the types of [`PickType`].
//! The engine, the distributions and `std::shuffle` (which cvc5 calls with
//! `Random::getRandom()`) are libc++'s, in [`crate::base::std_random`].

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use crate::Assert;
use crate::base::std_random::{
    IntType, UniformRandomBitGenerator, mt19937_64, uniform_int_distribution,
    uniform_real_distribution,
};

/// A type that `Random::pick` picks: an integral type
/// (`std::uniform_int_distribution`) or `double`
/// (`std::uniform_real_distribution`).
pub trait PickType: Copy + PartialOrd {
    /// A number between `from` and `to`, from `rng`.
    fn pick(rng: &mut mt19937_64, from: Self, to: Self) -> Self;
}

impl<T: IntType> PickType for T {
    fn pick(rng: &mut mt19937_64, from: T, to: T) -> T {
        let dist = uniform_int_distribution::new(from, to);
        dist.call(rng)
    }
}

impl PickType for f64 {
    fn pick(rng: &mut mt19937_64, from: f64, to: f64) -> f64 {
        let dist = uniform_real_distribution::new(from, to);
        dist.call(rng)
    }
}

thread_local! {
    /// `static thread_local Random s_current(0)` of `getRandom()`.
    static s_current: Rc<Random> = Rc::new(Random::new(0));
}

pub struct Random {
    /* The seed of the RNG. */
    d_seed: Cell<u64>,
    /** The underlying RNG Mersenne Twister engine. */
    d_rng: RefCell<mt19937_64>,
}

impl Random {
    /** Constructor. */
    pub fn new(seed: u64) -> Random {
        let r = Random {
            d_seed: Cell::new(0),
            d_rng: RefCell::new(mt19937_64::new(mt19937_64::default_seed)),
        };
        r.setSeed(seed);
        r
    }

    /** Get current RNG (singleton).  */
    pub fn getRandom() -> Rc<Random> {
        s_current.with(Rc::clone)
    }

    /** Get the minimum number that can be picked. */
    pub const fn min() -> u64 {
        mt19937_64::min()
    }

    /** Get the maximum number that can be picked. */
    pub const fn max() -> u64 {
        mt19937_64::max()
    }

    /** Set seed of Random.  */
    pub fn setSeed(&self, seed: u64) {
        self.d_seed.set(if seed == 0 { !seed } else { seed });
        self.d_rng.borrow_mut().seed(self.d_seed.get());
    }

    /** Operator overload to pick random uint64_t number. */
    pub fn call(&self) -> u64 {
        self.d_rng.borrow_mut().call()
    }

    /// Pick an integral number with type T between 'from' and 'to'
    /// (inclusive); pick a floating point number with type T between 'from'
    /// and 'to' ([from, to), upper bound exclusive).
    pub fn pick<T: PickType>(&self, from: T, to: T) -> T {
        Assert!(from <= to);
        T::pick(&mut self.d_rng.borrow_mut(), from, to)
    }

    /** Pick with given probability (yes / no). */
    pub fn pickWithProb(&self, probability: f64) -> bool {
        Assert!(probability <= 1.0);
        Assert!(probability >= 0.0);
        let p = (probability * 1000.0) as u64;
        let r = self.pick::<u64>(0, 999);
        r < p
    }
}

/// The generator that `std::shuffle(first, last, Random::getRandom())` is
/// given.
impl UniformRandomBitGenerator for &Random {
    fn call(&mut self) -> u64 {
        Random::call(self)
    }
}
