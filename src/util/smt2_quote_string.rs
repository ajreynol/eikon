//! Port of src/util/smt2_quote_string.{h,cpp}.
//!
//! Quotes a string if necessary for smt2.
//!
//! eikon: the strings are searched byte by byte, as `std::string` is; every
//! byte searched for is ASCII, which no other character of UTF-8 contains.

/// SMT-LIB 2 quoting for symbols
pub fn quoteSymbol(s: &str) -> String {
    if s.is_empty() {
        return "||".to_string();
    }

    // this is the set of SMT-LIBv2 permitted characters in "simple" (non-quoted)
    // symbols
    const simple: &[u8] =
        b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789~!@$%^&*_-+=<>.?/";
    let b = s.as_bytes();
    if s.bytes().all(|c| simple.contains(&c))
        && !b[0].is_ascii_digit()
        && s != "!"
        && s != "par"
        // Proof readers also accept signed integer, rational and decimal
        // literals. Quote symbols starting with a minus followed by a digit
        // so that e.g. the variable |-1| is never read back as a number.
        && !(b.len() > 1 && b[0] == b'-' && b[1].is_ascii_digit())
    {
        return s.to_string();
    }
    let mut tmp = s;
    if s.starts_with('|') && s.ends_with('|') && s.len() > 1 {
        // if s is already surrounded with vertical bars, we need to check the
        // characters between them
        tmp = &s[1..s.len() - 1];
    }

    // must quote the symbol, but it cannot contain | or \, we turn those into _
    let tmp = tmp.replace(['\\', '|'], "_");
    format!("|{tmp}|")
}

/// SMT-LIB 2 quoting for strings
pub fn quoteString(s: &str) -> String {
    // escape all double-quotes
    let output = s.replace('"', "\"\"");
    format!("\"{output}\"")
}
