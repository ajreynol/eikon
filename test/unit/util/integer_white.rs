//! Port of test/unit/util/integer_white.cpp.

use eikon::Integer;

use crate::ASSERT_NO_THROW;

const s_large_val: &str = "4547897890548754897897897897890789078907890";

#[test]
fn hash() {
    let large = Integer::new_str(s_large_val, None);
    let zero = Integer::default();
    let fits_in_2_bytes = Integer::new(55890);
    let fits_in_16_bytes = Integer::new_str("7890D789D33234027890D789D3323402", Some(16));

    ASSERT_NO_THROW!(zero.hash());
    ASSERT_NO_THROW!(fits_in_2_bytes.hash());
    ASSERT_NO_THROW!(fits_in_16_bytes.hash());
    ASSERT_NO_THROW!(large.hash());
}

/// Make sure we can handle: http://www.ginac.de/CLN/cln_3.html#SEC15
#[test]
fn construction() {
    let i: i32 = (1 << 29) + 1;
    let u: u32 = (1 << 29) + 1;
    assert_eq!(Integer::new(i), Integer::new(i));
    assert_eq!(Integer::new(u), Integer::new(u));
}
