//! eikon: no counterpart in cvc5. The value that the C++ standard requires of
//! `std::mt19937_64` ([rand.predef]); compare-arith compares the rest with
//! libc++ through cvc5's `Random`.

use eikon::base::std_random::{UniformRandomBitGenerator, mt19937_64};

#[test]
fn mt19937_64_10000th() {
    // "Required behavior: The 10000th consecutive invocation of a
    // default-constructed object of type mt19937_64 produces the value
    // 9981545732273789042."
    let mut e = mt19937_64::new(mt19937_64::default_seed);
    for _ in 1..10000 {
        e.call();
    }
    assert_eq!(e.call(), 9981545732273789042);
}
