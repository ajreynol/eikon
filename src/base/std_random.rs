//! eikon only: the parts of the C++ standard library's `<random>` and its
//! `std::shuffle` (`<algorithm>`) that cvc5 uses, with the algorithms of
//! libc++, the library of the reference build (the Command Line Tools' LLVM
//! 21). Their names are the C++ names.
//!
//! The C++ standard fixes the numbers an engine returns (`std::mt19937_64`),
//! but not how a distribution or `std::shuffle` turns them into values, and
//! libstdc++ has algorithms of its own. cvc5's random choices for a given
//! seed are libc++'s in the reference build, so eikon's are libc++'s
//! (docs/porting.md, "Random choices are libc++'s").
//!
//! The distributions are written for the only generators cvc5 gives them,
//! `std::mt19937_64` and cvc5's `Random`, whose range is every `u64`; for
//! these libc++'s `__independent_bits_engine` keeps the low bits of one draw.
//!
//! libc++ is part of the LLVM Project, under the Apache License v2.0 with
//! LLVM Exceptions (licenses/apache-2.0-with-llvm-exceptions.txt); this file
//! follows its algorithms in Rust (licenses/THIRD-PARTY.md).

/// A uniform random bit generator whose `min()` is 0 and `max()` is
/// `u64::MAX`; `call` is its `operator()`.
pub trait UniformRandomBitGenerator {
    fn call(&mut self) -> u64;
}

impl<G: UniformRandomBitGenerator + ?Sized> UniformRandomBitGenerator for &mut G {
    fn call(&mut self) -> u64 {
        (**self).call()
    }
}

/// `std::mt19937_64`, the 64-bit Mersenne Twister.
#[derive(Clone)]
#[allow(non_camel_case_types)]
pub struct mt19937_64 {
    __x_: [u64; 312],
    __i_: usize,
}

impl mt19937_64 {
    const __n: usize = 312;
    const __m: usize = 156;
    const __r: u32 = 31;
    const __a: u64 = 0xb5026f5aa96619e9;
    const __u: u32 = 29;
    const __d: u64 = 0x5555555555555555;
    const __s: u32 = 17;
    const __b: u64 = 0x71d67fffeda60000;
    const __t: u32 = 37;
    const __c: u64 = 0xfff7eee000000000;
    const __l: u32 = 43;
    const __f: u64 = 6364136223846793005;
    pub const default_seed: u64 = 5489;

    pub fn new(__sd: u64) -> mt19937_64 {
        let mut e = mt19937_64 {
            __x_: [0; 312],
            __i_: 0,
        };
        e.seed(__sd);
        e
    }

    pub const fn min() -> u64 {
        0
    }
    pub const fn max() -> u64 {
        u64::MAX
    }

    pub fn seed(&mut self, __sd: u64) {
        self.__x_[0] = __sd;
        for __i in 1..Self::__n {
            let p = self.__x_[__i - 1];
            self.__x_[__i] = Self::__f
                .wrapping_mul(p ^ (p >> 62))
                .wrapping_add(__i as u64);
        }
        self.__i_ = 0;
    }
}

impl UniformRandomBitGenerator for mt19937_64 {
    fn call(&mut self) -> u64 {
        let __j = (self.__i_ + 1) % Self::__n;
        let __mask: u64 = (1 << Self::__r) - 1;
        let __yp = (self.__x_[self.__i_] & !__mask) | (self.__x_[__j] & __mask);
        let __k = (self.__i_ + Self::__m) % Self::__n;
        self.__x_[self.__i_] = self.__x_[__k] ^ (__yp >> 1) ^ (Self::__a.wrapping_mul(__yp & 1));
        let mut __z = self.__x_[self.__i_] ^ ((self.__x_[self.__i_] >> Self::__u) & Self::__d);
        self.__i_ = __j;
        __z ^= (__z << Self::__s) & Self::__b;
        __z ^= (__z << Self::__t) & Self::__c;
        __z ^ (__z >> Self::__l)
    }
}

/// An integer type of `std::uniform_int_distribution`, with the unsigned type
/// in which libc++ computes (`_UIntType`: `uint32_t` for types of 32 bits or
/// fewer, otherwise the type made unsigned).
pub trait IntType: Copy + PartialOrd {
    /// `numeric_limits<_UIntType>::digits`
    const DIGITS: u32;
    /// The value as a `_UIntType`, in a `u64`.
    fn to_uint(self) -> u64;
    /// The `_UIntType` value `u` as this type, as `static_cast` makes it.
    fn from_uint(u: u64) -> Self;
}

macro_rules! int_type {
    ($($t:ty => $u:ty),*) => {$(
        impl IntType for $t {
            const DIGITS: u32 = <$u>::BITS;
            fn to_uint(self) -> u64 {
                self as $u as u64
            }
            fn from_uint(u: u64) -> Self {
                u as $u as $t
            }
        }
    )*};
}

int_type!(i32 => u32, u32 => u32, i64 => u64, u64 => u64, isize => u64, usize => u64);

/// `numeric_limits<_UIntType>::max()` for a `_UIntType` of `digits` bits.
fn uint_max(digits: u32) -> u64 {
    u64::MAX >> (64 - digits)
}

/// `__independent_bits_engine<G, _UIntType>(g, w)()` for a generator whose
/// range is every `u64`: libc++'s `_Rp` is 0, so its `__eval(false_type)`
/// keeps the low `w` bits of one draw.
fn __independent_bits_engine<G: UniformRandomBitGenerator + ?Sized>(g: &mut G, w: u32) -> u64 {
    let __mask0 = if w > 0 { u64::MAX >> (64 - w) } else { 0 };
    g.call() & __mask0
}

/// `std::uniform_int_distribution<T>`
#[allow(non_camel_case_types)]
pub struct uniform_int_distribution<T: IntType> {
    __a_: T,
    __b_: T,
}

impl<T: IntType> uniform_int_distribution<T> {
    pub fn new(__a: T, __b: T) -> Self {
        uniform_int_distribution {
            __a_: __a,
            __b_: __b,
        }
    }

    pub fn a(&self) -> T {
        self.__a_
    }
    pub fn b(&self) -> T {
        self.__b_
    }

    /// `operator()(g)`
    pub fn call<G: UniformRandomBitGenerator + ?Sized>(&self, __g: &mut G) -> T {
        let __dt = T::DIGITS;
        let max = uint_max(__dt);
        let __rp = self
            .b()
            .to_uint()
            .wrapping_sub(self.a().to_uint())
            .wrapping_add(1)
            & max;
        if __rp == 1 {
            return self.a();
        }
        if __rp == 0 {
            return T::from_uint(__independent_bits_engine(__g, __dt) & max);
        }
        // `__countl_zero` of the `_UIntType`
        let mut __w = __dt - (__rp.leading_zeros() - (64 - __dt)) - 1;
        if (__rp & (max >> (__dt - __w))) != 0 {
            __w += 1;
        }
        loop {
            let __u = __independent_bits_engine(__g, __w) & max;
            if __u < __rp {
                return T::from_uint(__u.wrapping_add(self.a().to_uint()) & max);
            }
        }
    }
}

/// `std::generate_canonical<double, numeric_limits<double>::digits>(g)` for a
/// generator whose range is every `u64`: one draw (`__k` is 1), divided by
/// 2^64. The draw is rounded to a `double`, so a draw within 2^10 of 2^64
/// gives 1.0, as in libc++.
pub fn generate_canonical<G: UniformRandomBitGenerator + ?Sized>(__g: &mut G) -> f64 {
    // `_URNG::max() - _URNG::min()` is `u64::MAX`, and `_URNG::min()` is 0
    let __rp: f64 = u64::MAX as f64 + 1.0;
    let __base = __rp;
    let __sp = __g.call() as f64;
    __sp / __base
}

/// `std::uniform_real_distribution<double>`
#[allow(non_camel_case_types)]
pub struct uniform_real_distribution {
    __a_: f64,
    __b_: f64,
}

impl uniform_real_distribution {
    pub fn new(__a: f64, __b: f64) -> Self {
        uniform_real_distribution {
            __a_: __a,
            __b_: __b,
        }
    }

    pub fn a(&self) -> f64 {
        self.__a_
    }
    pub fn b(&self) -> f64 {
        self.__b_
    }

    /// `operator()(g)`
    ///
    /// The product and the sum are rounded each, as written. Where the bounds
    /// are not constants, clang may fuse them into one multiply-add (it does
    /// on arm64); cvc5's one call, `pick<double>(0.0, 1.0)` in
    /// `SygusUnif::constructBestConditional`, is compiled without one, and
    /// with these bounds both give the same.
    pub fn call<G: UniformRandomBitGenerator + ?Sized>(&self, __g: &mut G) -> f64 {
        (self.b() - self.a()) * generate_canonical(__g) + self.a()
    }
}

/// `std::shuffle(v.begin(), v.end(), g)`: `g` is a `&mut` engine, or the
/// `&Random` that cvc5 passes (`shuffle(&mut v, &*Random::getRandom())`).
pub fn shuffle<T, G: UniformRandomBitGenerator>(v: &mut [T], mut __g: G) {
    // the iterators are indices into `v`: `__first` and `__last`
    let mut __d = v.len() as isize;
    if __d > 1 {
        let mut __first = 0;
        let __last = v.len() - 1;
        __d -= 1;
        while __first < __last {
            let __i = uniform_int_distribution::<isize>::new(0, __d).call(&mut __g);
            if __i != 0 {
                v.swap(__first, __first + __i as usize);
            }
            __first += 1;
            __d -= 1;
        }
    }
}
