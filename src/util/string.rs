//! Port of src/util/string.{h,cpp}.
//!
//! The string data type, and its hash function in namespace
//! `cvc5::internal::strings` ([`strings`]).
//!
//! cvc5 takes `std::string`s; here they are `&str`, read byte by byte as cvc5
//! reads them. cvc5's `std::u32string` is a `Vec<u32>` (`&[u32]` when
//! borrowed), since a code point of a cvc5 string need not be a Unicode scalar
//! value: `\u{d800}` is one. `std::string::npos` is `usize::MAX`, which is
//! what it is in C++.
//!
//! The constructor from a `std::vector<unsigned>`, the representation, is
//! `String::new`, which takes the vector by value; the one from a
//! `std::string` or a `const char*` is `String::new_str`, as `Integer`'s is,
//! and the one from a `std::u32string` is `String::new_u32string`.
//!
//! The one difference: the message of the exception that rejects a byte
//! outside 32 to 127 holds that byte in cvc5, and a Rust string cannot hold a
//! byte above 127 on its own, so the message holds the character whose code
//! is that byte instead. The lexer of cvc5's parser rejects such bytes before
//! a String is built from them, so only the API reaches this.

use std::cmp::Ordering;
use std::fmt;

use crate::base::exception::Exception;
use crate::util::rational::Rational;
use crate::{Assert, throw};

/// The cvc5 string class
///
/// This data structure is the domain of values for the string type. It can
/// also be used as a generic utility for representing strings.
#[derive(Clone, Default)]
pub struct String {
    d_str: Vec<u32>,
}

impl String {
    /// This is the cardinality of the alphabet that is representable by this
    /// class. Notice that this must be greater than or equal to the cardinality
    /// of the alphabet that the string theory reasons about.
    ///
    /// This must be strictly less than std::numeric_limits<unsigned>::max().
    ///
    /// We support the full range of Unicode code points, where 1114112 =
    /// 0x10FFFF+1. Note that the SMT-LIB standard for strings considers only the
    /// first 3 planes of Unicode characters, see smtlibNumCodes(). The latter is
    /// the default cardinality of the alphabet the string theory reasons about,
    /// which can be changed via the option --strings-alpha-card.
    pub fn num_codes() -> u32 {
        0x110000
    }

    /// The cardinality of the alphabet of strings in the SMT-LIB standard, which
    /// is the first 3 planes of Unicode characters, where 196608 = 3*16^4.
    pub const fn smtlibNumCodes() -> u32 {
        196608
    }

    /// constructors for String
    ///
    /// Internally, a cvc5::internal::String is represented by a vector of
    /// unsigned integers (d_str) representing the code points of the
    /// characters.
    ///
    /// To build a string from a C++ string, we may process escape sequences
    /// according to the SMT-LIB standard. In particular, if useEscSequences is
    /// true, we convert unicode escape sequences:
    ///  \u d_3 d_2 d_1 d_0
    ///  \u{d_0}
    ///  \u{d_1 d_0}
    ///  \u{d_2 d_1 d_0}
    ///  \u{d_3 d_2 d_1 d_0}
    ///  \u{d_4 d_3 d_2 d_1 d_0}
    /// where d_0 ... d_4 are hexadecimal digits, to the appropriate character.
    /// As specified by SMT-LIB, an escape sequence is only valid if it denotes
    /// a code point less than smtlibNumCodes(); otherwise its characters are
    /// taken verbatim. See decodeEscapes for a variant of this that permits
    /// larger code points.
    ///
    /// If useEscSequences is false, then the characters of the constructed
    /// cvc5::internal::String correspond one-to-one with the input string.
    ///
    /// `String(const std::string& s, bool useEscSequences = false)` and
    /// `String(const char* s, bool useEscSequences = false)`.
    pub fn new_str(s: &str, useEscSequences: Option<bool>) -> Self {
        String {
            d_str: Self::toInternal(s, useEscSequences.unwrap_or(false), None),
        }
    }

    /// `String(const std::u32string& s)`
    pub fn new_u32string(s: &[u32]) -> Self {
        String { d_str: s.to_vec() }
    }

    /// `String(const std::vector<unsigned>& s)`
    pub fn new(s: Vec<u32>) -> Self {
        if cfg!(feature = "assertions") {
            for &u in &s {
                Assert!(u < Self::num_codes());
            }
        }
        String { d_str: s }
    }

    pub fn concat(&self, other: &String) -> String {
        let mut ret_vec = self.d_str.clone();
        ret_vec.extend_from_slice(&other.d_str);
        String::new(ret_vec)
    }

    /// Returns true if this string is equal to y for their first n characters.
    /// If n is larger than the length of this string or y, this method returns
    /// true if and only if this string is equal to y.
    pub fn strncmp(&self, y: &String, n: usize) -> bool {
        let mut n = n;
        let b = if self.size() >= y.size() {
            self.size()
        } else {
            y.size()
        };
        let s = if self.size() <= y.size() {
            self.size()
        } else {
            y.size()
        };
        if n > s {
            if b == s {
                n = s;
            } else {
                return false;
            }
        }
        for i in 0..n {
            if self.d_str[i] != y.d_str[i] {
                return false;
            }
        }
        true
    }

    /// Returns true if this string is equal to y for their last n characters.
    /// Similar to strncmp, if n is larger than the length of this string or y,
    /// this method returns true if and only if this string is equal to y.
    pub fn rstrncmp(&self, y: &String, n: usize) -> bool {
        let mut n = n;
        let b = if self.size() >= y.size() {
            self.size()
        } else {
            y.size()
        };
        let s = if self.size() <= y.size() {
            self.size()
        } else {
            y.size()
        };
        if n > s {
            if b == s {
                n = s;
            } else {
                return false;
            }
        }
        for i in 0..n {
            if self.d_str[self.size() - i - 1] != y.d_str[y.size() - i - 1] {
                return false;
            }
        }
        true
    }

    /// Converts this string to a std::string.
    ///
    /// The unprintable characters are converted to unicode escape sequences as
    /// described above.
    ///
    /// If useEscSequences is false, the string's printable characters are
    /// printed as characters. Notice that for all std::string s having only
    /// printable characters, we have that
    ///    cvc5::internal::String( s ).toString() = s.
    pub fn toString(&self, useEscSequences: Option<bool>) -> std::string::String {
        let useEscSequences = useEscSequences.unwrap_or(false);
        let mut str = std::string::String::new();
        for &c in &self.d_str {
            // we always print backslash as a code point so that it cannot be
            // interpreted as specifying part of a code point, e.g. the string '\' +
            // 'u' + '0' of length three.
            if Self::isPrintable(c) && c != u32::from(b'\\') && !useEscSequences {
                str.push(char::from(c as u8));
            } else {
                str.push_str(&format!("\\u{{{c:x}}}"));
            }
        }
        str
    }

    /// Converts this string to a std::u32string.
    ///
    /// Unlike toString(), this method uses no escape sequences as both this
    /// class and std::u32string use 32bit characters.
    pub fn toU32String(&self) -> Vec<u32> {
        self.d_str.clone()
    }

    /// is this the empty string?
    pub fn empty(&self) -> bool {
        self.d_str.is_empty()
    }

    /// is less than or equal to string y
    pub fn isLeq(&self, y: &String) -> bool {
        for i in 0..self.size() {
            if i >= y.size() {
                return false;
            }
            let ci = self.d_str[i];
            let cyi = y.d_str[i];
            if ci > cyi {
                return false;
            }
            if ci < cyi {
                return true;
            }
        }
        true
    }

    /// Return the length of the string
    pub fn size(&self) -> usize {
        self.d_str.len()
    }

    pub fn isRepeated(&self) -> bool {
        if self.size() > 1 {
            let f = self.d_str[0];
            for &c in &self.d_str[1..] {
                if f != c {
                    return false;
                }
            }
        }
        true
    }

    pub fn tailcmp(&self, y: &String, c: &mut i32) -> bool {
        // As C++'s conversion of size() - 1 to int.
        let mut id_x = self.size().wrapping_sub(1) as i32;
        let mut id_y = y.size().wrapping_sub(1) as i32;
        while id_x >= 0 && id_y >= 0 {
            if self.d_str[id_x as usize] != y.d_str[id_y as usize] {
                *c = id_x;
                return false;
            }
            id_x -= 1;
            id_y -= 1;
        }
        *c = if id_x == -1 { -(id_y + 1) } else { id_x + 1 };
        true
    }

    /// Return the first position y occurs in this string, or std::string::npos
    /// otherwise.
    pub fn find(&self, y: &String, start: Option<usize>) -> usize {
        let start = start.unwrap_or(0);
        if self.size() < y.size().wrapping_add(start) {
            return usize::MAX;
        }
        if y.empty() {
            return start;
        }
        if self.empty() {
            return usize::MAX;
        }

        // The search runs on d_str.begin() + start to d_str.end().
        let hay = &self.d_str[start..];
        let itr = searchLinear(hay.len(), |i| hay[i], y.size(), |i| y.d_str[i]);
        if itr != hay.len() {
            return start + itr;
        }
        usize::MAX
    }

    /// Return the first position y occurs in this string searching from the
    /// end, or std::string::npos otherwise.
    pub fn rfind(&self, y: &String, start: Option<usize>) -> usize {
        let start = start.unwrap_or(0);
        if self.size() < y.size().wrapping_add(start) {
            return usize::MAX;
        }
        if y.empty() {
            return start;
        }
        if self.empty() {
            return usize::MAX;
        }

        // The search runs on d_str.rbegin() + start to d_str.rend(), and
        // looks for y.d_str.rbegin() to y.d_str.rend(): position i of a
        // reversed sequence is position len - 1 - i of the sequence.
        let n = self.size();
        let m = y.size();
        let len = n - start;
        let itr = searchLinear(
            len,
            |i| self.d_str[n - 1 - start - i],
            m,
            |i| y.d_str[m - 1 - i],
        );
        if itr != len {
            return start + itr;
        }
        usize::MAX
    }

    /// Returns true if y is a prefix of this
    pub fn hasPrefix(&self, y: &String) -> bool {
        let s = self.size();
        let ys = y.size();
        if ys > s {
            return false;
        }
        for i in 0..ys {
            if self.d_str[i] != y.d_str[i] {
                return false;
            }
        }
        true
    }

    /// Returns true if y is a suffix of this
    pub fn hasSuffix(&self, y: &String) -> bool {
        let s = self.size();
        let ys = y.size();
        if ys > s {
            return false;
        }
        let idiff = s - ys;
        for i in 0..ys {
            if self.d_str[i + idiff] != y.d_str[i] {
                return false;
            }
        }
        true
    }

    /// Replace the character at index i in this string with t
    pub fn update(&self, i: usize, t: &String) -> String {
        if i < self.size() {
            let mut vec: Vec<u32> = self.d_str[..i].to_vec();
            let remNum = self.size() - i;
            let tnum = t.d_str.len();
            if tnum >= remNum {
                vec.extend_from_slice(&t.d_str[..remNum]);
            } else {
                vec.extend_from_slice(&t.d_str);
                vec.extend_from_slice(&self.d_str[i + tnum..]);
            }
            return String::new(vec);
        }
        self.clone()
    }

    /// Replace the first occurrence of s in this string with t
    pub fn replace(&self, s: &String, t: &String) -> String {
        let ret = self.find(s, None);
        if ret != usize::MAX {
            let mut vec: Vec<u32> = Vec::new();
            vec.extend_from_slice(&self.d_str[..ret]);
            vec.extend_from_slice(&t.d_str);
            vec.extend_from_slice(&self.d_str[ret + s.size()..]);
            String::new(vec)
        } else {
            self.clone()
        }
    }

    /// Return the substring of this string starting at index i, and with `j`,
    /// the one with size at most j: `substr(std::size_t i)` and
    /// `substr(std::size_t i, std::size_t j)`.
    pub fn substr(&self, i: usize, j: Option<usize>) -> String {
        match j {
            None => {
                Assert!(i <= self.size());
                String::new(self.d_str[i..].to_vec())
            }
            Some(j) => {
                Assert!(i + j <= self.size());
                String::new(self.d_str[i..i + j].to_vec())
            }
        }
    }

    /// Return the prefix of this string of size at most i
    pub fn prefix(&self, i: usize) -> String {
        self.substr(0, Some(i))
    }

    /// Return the suffix of this string of size at most i
    pub fn suffix(&self, i: usize) -> String {
        self.substr(self.size() - i, Some(i))
    }

    /// string overlap
    ///
    /// if overlap returns m>0,
    /// then the maximal suffix of this string that is a prefix of y is of
    /// length m.
    ///
    /// For example, if x is "abcdef", then:
    /// x.overlap("defg") = 3
    /// x.overlap("ab") = 0
    /// x.overlap("d") = 0
    /// x.overlap("bcdefdef") = 5
    pub fn overlap(&self, y: &String) -> usize {
        let mut i = if self.size() < y.size() {
            self.size()
        } else {
            y.size()
        };
        while i > 0 {
            let s = self.suffix(i);
            let p = y.prefix(i);
            if s == p {
                return i;
            }
            i -= 1;
        }
        i
    }

    /// string reverse overlap
    ///
    /// if roverlap returns m>0,
    /// then the maximal prefix of this string that is a suffix of y is of
    /// length m.
    ///
    /// For example, if x is "abcdef", then:
    /// x.roverlap("aaabc") = 3
    /// x.roverlap("def") = 0
    /// x.roverlap("d") = 0
    /// x.roverlap("defabcde") = 5
    ///
    /// Notice that x.overlap(y) = y.roverlap(x)
    pub fn roverlap(&self, y: &String) -> usize {
        let mut i = if self.size() < y.size() {
            self.size()
        } else {
            y.size()
        };
        while i > 0 {
            let s = self.prefix(i);
            let p = y.suffix(i);
            if s == p {
                return i;
            }
            i -= 1;
        }
        i
    }

    /// Returns true if this string corresponds in text to a number, for example
    /// this returns true for strings "7", "12", "004", "0" and false for strings
    /// "abc", "4a", "-4", "".
    pub fn isNumber(&self) -> bool {
        if self.d_str.is_empty() {
            return false;
        }
        for &character in &self.d_str {
            if !Self::isDigit(character) {
                return false;
            }
        }
        true
    }

    /// Returns the corresponding rational for the text of this string.
    pub fn toNumber(&self) -> Rational {
        // when smt2 standard for strings is set, this may change, based on the
        // semantics of str.from.int for leading zeros
        Rational::new_str(&self.toString(None), None)
    }

    /// Get the unsigned representation (code points) of this string
    pub fn getVec(&self) -> &Vec<u32> {
        &self.d_str
    }

    /// Get the unsigned (code point) value of the first character in this
    /// string
    pub fn front(&self) -> u32 {
        Assert!(!self.d_str.is_empty());
        self.d_str[0]
    }

    /// Get the unsigned (code point) value of the last character in this
    /// string
    pub fn back(&self) -> u32 {
        Assert!(!self.d_str.is_empty());
        self.d_str[self.d_str.len() - 1]
    }

    /// is the unsigned a digit?
    ///
    /// This is true for code points between 48 ('0') and 57 ('9').
    pub fn isDigit(character: u32) -> bool {
        // '0' to '9'
        (48..=57).contains(&character)
    }

    /// is the unsigned a hexadecimal digit?
    ///
    /// This is true for code points between 48 ('0') and 57 ('9'), code points
    /// between 65 ('A') and 70 ('F) and code points between 97 ('a') and 102
    /// ('f).
    pub fn isHexDigit(character: u32) -> bool {
        // '0' to '9' or 'A' to 'F' or 'a' to 'f'
        Self::isDigit(character)
            || (65..=70).contains(&character)
            || (97..=102).contains(&character)
    }

    /// is the unsigned a printable code point?
    ///
    /// This is true for Unicode 32 (' ') to 126 ('~').
    pub fn isPrintable(character: u32) -> bool {
        // Unicode 0x00020 (' ') to 0x0007E ('~')
        (32..=126).contains(&character)
    }

    /// Returns the maximum length of string representable by this class.
    /// Corresponds to the maximum size of d_str.
    pub fn maxSize() -> usize {
        u32::MAX as usize
    }

    /// Convert the string s to a vector of code points, processing unicode
    /// escape sequences as in the constructor String(s, true), but where an
    /// escape sequence is valid if it denotes a code point at most
    /// maxCodePoint. If maxCodePoint has 6 hexadecimal digits, then escape
    /// sequences of the form \u{d_5 d_4 d_3 d_2 d_1 d_0} are additionally
    /// permitted.
    ///
    /// This is used by the parser for the option --strings-alpha-card, which
    /// may specify an alphabet larger than the one of SMT-LIB.
    ///
    /// @param s The string to convert.
    /// @param maxCodePoint The maximum code point, which must be at least
    /// smtlibNumCodes()-1 and less than num_codes().
    /// @return The vector of code points.
    pub fn decodeEscapes(s: &str, maxCodePoint: u32) -> Vec<u32> {
        Assert!(maxCodePoint >= Self::smtlibNumCodes() - 1 && maxCodePoint < Self::num_codes());
        Self::toInternal(s, true, Some(maxCodePoint))
    }

    /// Helper for toInternal: add character ch to vector vec, storing a string
    /// in internal format. This throws an error if ch is not a printable
    /// character, since non-printable characters must be escaped in SMT-LIB.
    fn addCharToInternal(ch: u8, str: &mut Vec<u32>) {
        // if not a printable character
        if !(32..=127).contains(&ch) {
            throw!(Exception::new(format!(
                "Illegal string character: \"{}\", must use escape sequence",
                char::from(ch)
            )));
        } else {
            str.push(u32::from(ch));
        }
    }

    /// Convert the string s to the internal format (vector of code points).
    /// The argument useEscSequences is whether to process unicode escape
    /// sequences, where escape sequences denoting code points larger than
    /// maxCodePoint (by default smtlibNumCodes() - 1) are taken verbatim.
    fn toInternal(s: &str, useEscSequences: bool, maxCodePoint: Option<u32>) -> Vec<u32> {
        let maxCodePoint = maxCodePoint.unwrap_or(Self::smtlibNumCodes() - 1);
        let s = s.as_bytes();
        // the maximum number of digits of an escape sequence enclosed in braces,
        // which is 5 as specified by SMT-LIB, or 6 if the maximum code point
        // requires it.
        let maxDigits: usize = if maxCodePoint > 0xFFFFF { 6 } else { 5 };
        let mut str: Vec<u32> = Vec::new();
        let mut i: usize = 0;
        while i < s.len() {
            // get the current character
            let mut si = s[i];
            if si != b'\\' || !useEscSequences {
                Self::addCharToInternal(si, &mut str);
                i += 1;
                continue;
            }
            // the vector of characters, in case we fail to read an escape sequence
            let mut nonEscCache: Vec<u32> = Vec::new();
            // process the '\'
            Self::addCharToInternal(si, &mut nonEscCache);
            i += 1;
            // are we an escape sequence?
            let mut isEscapeSequence = true;
            // the string corresponding to the hexadecimal code point
            let mut hexString = std::string::String::new();
            // is the slash followed by a 'u'? Could be last character.
            if i >= s.len() || s[i] != b'u' {
                isEscapeSequence = false;
            } else {
                // process the 'u'
                Self::addCharToInternal(s[i], &mut nonEscCache);
                i += 1;
                let mut isStart = true;
                let mut isEnd = false;
                let mut hasBrace = false;
                while i < s.len() {
                    // add the next character
                    si = s[i];
                    if isStart {
                        isStart = false;
                        // possibly read '{'
                        if si == b'{' {
                            hasBrace = true;
                            Self::addCharToInternal(si, &mut nonEscCache);
                            i += 1;
                            continue;
                        }
                    } else if si == b'}' {
                        // can only end if we had an open brace and read at least one digit
                        isEscapeSequence = hasBrace && !hexString.is_empty();
                        isEnd = true;
                        Self::addCharToInternal(si, &mut nonEscCache);
                        i += 1;
                        break;
                    }
                    // must be a hex digit at this point
                    if !Self::isHexDigit(u32::from(si)) {
                        isEscapeSequence = false;
                        break;
                    }
                    hexString.push(char::from(si));
                    Self::addCharToInternal(si, &mut nonEscCache);
                    i += 1;
                    if !hasBrace && hexString.len() == 4 {
                        // will be finished reading \ u d_3 d_2 d_1 d_0 with no parens
                        isEnd = true;
                        break;
                    } else if hasBrace && hexString.len() > maxDigits {
                        // too many digits enclosed in brace, not an escape sequence
                        isEscapeSequence = false;
                        break;
                    }
                }
                if !isEnd {
                    // if we were interrupted before ending, then this is not a valid
                    // escape sequence
                    isEscapeSequence = false;
                }
            }
            if isEscapeSequence {
                Assert!(!hexString.is_empty() && hexString.len() <= maxDigits);
                // Otherwise, we add the escaped character.
                // This is guaranteed not to overflow due to the length of hstr.
                let val = match u32::from_str_radix(&hexString, 16) {
                    Ok(val) => val,
                    Err(_) => unreachable!("at most 6 hexadecimal digits"),
                };
                if val > maxCodePoint {
                    // Failed due to being out of range. For the default maximum code
                    // point, this can happen for strings of the form
                    // \ u { d_4 d_3 d_2 d_1 d_0 } where d_4 is a hexadecimal not in the
                    // range [0-2].
                    isEscapeSequence = false;
                } else {
                    str.push(val);
                }
            }
            // if we did not successfully parse an escape sequence, we add back all
            // characters that we cached
            if !isEscapeSequence {
                str.extend_from_slice(&nonEscCache);
            }
        }
        if cfg!(feature = "assertions") {
            for &u in &str {
                Assert!(u < Self::num_codes());
            }
        }
        str
    }

    /// Returns a negative number if *this < y, 0 if *this and y are equal and a
    /// positive number if *this > y.
    fn cmp(&self, y: &String) -> i32 {
        if self.size() != y.size() {
            return if self.size() < y.size() { -1 } else { 1 };
        }
        for i in 0..self.size() {
            if self.d_str[i] != y.d_str[i] {
                let cp = self.d_str[i];
                let cpy = y.d_str[i];
                return if cp < cpy { -1 } else { 1 };
            }
        }
        0
    }
}

/// `bool operator==(const String& y) const` and `operator!=`
impl PartialEq for String {
    fn eq(&self, y: &String) -> bool {
        String::cmp(self, y) == 0
    }
}

impl Eq for String {}

/// `bool operator<(const String& y) const` and the other comparisons
impl PartialOrd for String {
    fn partial_cmp(&self, y: &String) -> Option<Ordering> {
        Some(Ord::cmp(self, y))
    }
}

impl Ord for String {
    fn cmp(&self, y: &String) -> Ordering {
        String::cmp(self, y).cmp(&0)
    }
}

/// Returns the first position in [first, last) where [pfirst, plast) occurs,
/// or last if there is none. Unlike std::search, which takes quadratic time in
/// the worst case (e.g. when looking for a^m b in a^n), this takes linear time
/// for long patterns, using the Knuth-Morris-Pratt algorithm.
///
/// The sequence [first, last) is given by its length and its elements, as is
/// the pattern, so that `rfind` can search reversed sequences as cvc5 does
/// with reverse iterators; positions are counted from `first`.
fn searchLinear(
    len: usize,
    first: impl Fn(usize) -> u32,
    m: usize,
    pfirst: impl Fn(usize) -> u32,
) -> usize {
    if m <= 16 {
        // std::search(first, last, pfirst, plast)
        if m > len {
            return len;
        }
        for start in 0..=len - m {
            if (0..m).all(|j| first(start + j) == pfirst(j)) {
                return start;
            }
        }
        return len;
    }
    // border[i] is the length of the longest proper border of pattern[0..i]
    let mut border: Vec<usize> = vec![0; m];
    let mut k = 0;
    for i in 1..m {
        while k > 0 && pfirst(i) != pfirst(k) {
            k = border[k - 1];
        }
        if pfirst(i) == pfirst(k) {
            k += 1;
        }
        border[i] = k;
    }
    let mut k = 0;
    for f in 0..len {
        while k > 0 && first(f) != pfirst(k) {
            k = border[k - 1];
        }
        if first(f) == pfirst(k) {
            k += 1;
            if k == m {
                return f - (m - 1);
            }
        }
    }
    len
}

/// `namespace cvc5::internal::strings`, as far as this file defines it.
pub mod strings {
    use super::String;
    use crate::util::hash::fnv1a;

    /// `struct StringHashFunction`
    pub struct StringHashFunction;

    impl StringHashFunction {
        pub fn hash(s: &String) -> usize {
            let mut ret: u64 = fnv1a::offsetBasis;
            for &c in &s.d_str {
                ret = fnv1a::fnv1a_64(u64::from(c), Some(ret));
            }
            ret as usize
        }
    }
}

impl fmt::Display for String {
    /// `std::ostream& operator<<(std::ostream& os, const String& s)`
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "\"{}\"", self.toString(None))
    }
}

impl fmt::Debug for String {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}
