//! eikon only: the numeric conversions of the C++ standard library's
//! `<string>` that cvc5 uses (`std::stoll`, `std::stoull`,
//! `std::to_string`), with their C++ names. They compute what libc++ does:
//! `stoll` and `stoull` are `strtoll` and `strtoull` in base 10 in the "C"
//! locale, which throw `std::invalid_argument` when nothing is converted and
//! `std::out_of_range` when the value does not fit; `to_string` of a
//! `double` is `printf`'s `%f`, as the reference platform's glibc prints it
//! (`-nan` for a NaN whose sign bit is set, as `0.0 / 0.0` gives on x86-64,
//! and `nan` for another). `double_out` is `operator<<` for a `double`, from
//! `<ostream>`.

use crate::base::stdexcept::{invalid_argument, out_of_range};
use crate::throw;

/// What `strtoll` and `strtoull` read of `s` in base 10: leading white
/// space, a sign and at least one digit. Returns the index after the last
/// digit, whether the sign is `-`, and the digits; or `None` when nothing is
/// read.
fn strto_prefix(s: &str) -> Option<(usize, bool, &str)> {
    let b = s.as_bytes();
    let mut i = 0;
    // isspace() in the "C" locale
    while i < b.len() && matches!(b[i], b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r') {
        i += 1;
    }
    let mut negative = false;
    if i < b.len() && (b[i] == b'+' || b[i] == b'-') {
        negative = b[i] == b'-';
        i += 1;
    }
    let start = i;
    while i < b.len() && b[i].is_ascii_digit() {
        i += 1;
    }
    if i == start {
        return None;
    }
    Some((i, negative, &s[start..i]))
}

/// The value of decimal `digits`, or `None` if it exceeds `u64::MAX`.
fn magnitude(digits: &str) -> Option<u64> {
    digits.bytes().try_fold(0u64, |m, d| {
        m.checked_mul(10)?.checked_add(u64::from(d - b'0'))
    })
}

/// `long long std::stoll(const std::string& str, std::size_t* pos, 10)`
pub fn stoll(str: &str, pos: Option<&mut usize>) -> i64 {
    let Some((end, negative, digits)) = strto_prefix(str) else {
        throw!(invalid_argument::new("stoll: no conversion"));
    };
    let value = match magnitude(digits) {
        Some(m) if negative && m <= 1u64 << 63 => 0u64.wrapping_sub(m) as i64,
        Some(m) if !negative && m <= i64::MAX as u64 => m as i64,
        _ => throw!(out_of_range::new("stoll: out of range")),
    };
    if let Some(pos) = pos {
        *pos = end;
    }
    value
}

/// `unsigned long long std::stoull(const std::string& str, std::size_t* pos, 10)`:
/// as `strtoull`, a negative number is its magnitude negated modulo 2^64.
pub fn stoull(str: &str, pos: Option<&mut usize>) -> u64 {
    let Some((end, negative, digits)) = strto_prefix(str) else {
        throw!(invalid_argument::new("stoull: no conversion"));
    };
    let value = match magnitude(digits) {
        Some(m) if negative => m.wrapping_neg(),
        Some(m) => m,
        None => throw!(out_of_range::new("stoull: out of range")),
    };
    if let Some(pos) = pos {
        *pos = end;
    }
    value
}

/// The arguments of the overloads of `std::to_string`.
pub trait StdToString {
    fn std_to_string(self) -> String;
}

impl StdToString for i64 {
    /// `std::to_string(long long)`
    fn std_to_string(self) -> String {
        self.to_string()
    }
}

impl StdToString for u64 {
    /// `std::to_string(unsigned long long)`
    fn std_to_string(self) -> String {
        self.to_string()
    }
}

impl StdToString for f64 {
    /// `std::to_string(double)`: `%f`.
    fn std_to_string(self) -> String {
        if self.is_nan() {
            if self.is_sign_negative() {
                "-nan"
            } else {
                "nan"
            }
            .to_string()
        } else if self.is_infinite() {
            if self < 0.0 { "-inf" } else { "inf" }.to_string()
        } else {
            format!("{self:.6}")
        }
    }
}

/// `std::to_string(val)`
pub fn to_string<T: StdToString>(val: T) -> String {
    val.std_to_string()
}

/// `out << val` for a `double`, with the flags and the precision a stream
/// starts with: `printf`'s `%g`, which has six significant digits.
pub fn double_out(val: f64) -> String {
    const PRECISION: i32 = 6;
    if val.is_nan() || val.is_infinite() {
        return to_string(val);
    }
    // the exponent after rounding to that many digits
    let scientific = format!("{:.*e}", PRECISION as usize - 1, val);
    let (mantissa, exponent) = scientific.split_once('e').unwrap();
    let exponent: i32 = exponent.parse().unwrap();
    let stripped = |digits: &str| match digits.contains('.') {
        true => digits
            .trim_end_matches('0')
            .trim_end_matches('.')
            .to_string(),
        false => digits.to_string(),
    };
    if (-4..PRECISION).contains(&exponent) {
        return stripped(&format!("{val:.*}", (PRECISION - 1 - exponent) as usize));
    }
    let sign = if exponent < 0 { '-' } else { '+' };
    format!("{}e{sign}{:02}", stripped(mantissa), exponent.abs())
}
