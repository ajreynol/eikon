//! Port of src/util/integer_parse.{h,cpp}.

/// Determine whether c is a digit with a value below base.
fn isDigitInBase(c: u8, base: u32) -> bool {
    let value: u32 = if c.is_ascii_digit() {
        (c - b'0') as u32
    } else if c.is_ascii_lowercase() {
        (c - b'a') as u32 + 10
    } else if c.is_ascii_uppercase() {
        (c - b'A') as u32 + 10
    } else {
        return false;
    };
    value < base
}

/// Whether `s` is an integer literal in base `base` that both of cvc5's
/// Integer implementations read the same way: an optional '-', and digits of
/// the base; with base 0, the base is inferred from a prefix ("0x", "0b", "0")
/// as GMP does.
pub fn isValidIntegerLiteral(s: &str, base: u32) -> bool {
    let s = s.as_bytes();
    if base != 0 && !(2..=36).contains(&base) {
        // Not a base both libraries support. GMP reads up to base 62, where CLN
        // reports an error, so accepting those here would reintroduce exactly the
        // kind of difference this check exists to remove.
        return false;
    }
    let mut i = if !s.is_empty() && s[0] == b'-' { 1 } else { 0 };
    if i == s.len() {
        // no magnitude at all, i.e. "" or "-"
        return false;
    }
    let mut digitBase = base;
    // Whether the digit sequence may be empty, which is the case only for the
    // inferred octal base, where the leading '0' is itself the value.
    let mut allowEmpty = false;
    if base == 0 {
        if s[i] != b'0' {
            digitBase = 10;
        } else if i + 1 < s.len() && (s[i + 1] == b'x' || s[i + 1] == b'X') {
            digitBase = 16;
            i += 2;
        } else if i + 1 < s.len() && (s[i + 1] == b'b' || s[i + 1] == b'B') {
            digitBase = 2;
            i += 2;
        } else {
            digitBase = 8;
            i += 1;
            allowEmpty = true;
        }
    }
    if i == s.len() {
        return allowEmpty;
    }
    s[i..].iter().all(|&c| isDigitInBase(c, digitBase))
}
