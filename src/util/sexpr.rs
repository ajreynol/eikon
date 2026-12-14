//! Port of src/util/sexpr.{h,cpp}.
//!
//! Simple stateless conversion to s-expressions.
//!
//! This file contains a collection of conversion routines from various data
//! to s-expressions as strings. The actual conversion is provided by methods
//! of the following form, where T is some type:
//!
//!   toSExpr(std::ostream& out, const T& t)
//!
//! A fallback is provided where T is a template type that forwards to the
//! generic streaming operator `operator<<()` for T.
//! To make usage easier, `std::string toSExpr(const T&)` is provided as well.
//! For containers, an overload that accepts two iterators is available.
//!
//! eikon: cvc5's overloads on the type `T` are the trait `ToSExpr`,
//! implemented for the types cvc5 renders: strings, Booleans, integral
//! numbers, pairs, vectors and statistic values. The fallback that quotes
//! what `operator<<` prints is not used by cvc5 on any other type, so it is
//! left out. A Boolean is `true` or `false`, where cvc5 also prints the
//! number after it (docs/cvc5-changes.md, "`toSExpr` prints a Boolean
//! twice"); no caller in cvc5 renders one. The overloads are told apart by
//! suffixes: `toSExpr_out` writes to a stream, `toSExpr` returns a string,
//! and `_range` takes an iterator for cvc5's two iterators.

use crate::base::exception::catch;
use crate::base::ostream::{ostream, stringstream};
use crate::stream;
use crate::util::integer::Integer;
use crate::util::rational::Rational;
use crate::util::statistics_value::StatisticBaseValue;

/// What can be rendered as an s-expression.
pub trait ToSExpr {
    /// `void toSExpr(std::ostream& out, const T& t)`
    fn toSExpr_out(&self, out: &mut dyn ostream);
}

impl ToSExpr for str {
    /// `void toSExpr(std::ostream& out, const std::string& s)`
    fn toSExpr_out(&self, out: &mut dyn ostream) {
        let s = self;
        if s == "true" || s == "false" {
            stream!(out, s);
            return;
        }
        if catch(|| Integer::new_str(s, None)).is_ok() {
            stream!(out, s);
            return;
        }
        if catch(|| Rational::new_str(s, None)).is_ok() {
            stream!(out, s);
            return;
        }
        stream!(out, "\"", s, "\"");
    }
}

impl ToSExpr for String {
    fn toSExpr_out(&self, out: &mut dyn ostream) {
        self.as_str().toSExpr_out(out);
    }
}

impl ToSExpr for bool {
    /// eikon: `true` or `false`, where cvc5 also prints `1` or `0`
    /// (docs/cvc5-changes.md, "`toSExpr` prints a Boolean twice").
    fn toSExpr_out(&self, out: &mut dyn ostream) {
        stream!(out, if *self { "true" } else { "false" });
    }
}

/// Integral numbers print as numbers.
macro_rules! integral_sexpr {
    ($($t:ty),*) => {
        $(impl ToSExpr for $t {
            fn toSExpr_out(&self, out: &mut dyn ostream) {
                stream!(out, self);
            }
        })*
    };
}
integral_sexpr!(i32, i64, u32, u64, usize);

impl ToSExpr for dyn StatisticBaseValue {
    /// `void toSExpr(std::ostream& out, const
    /// std::unique_ptr<StatisticBaseValue>& sbv)`
    fn toSExpr_out(&self, out: &mut dyn ostream) {
        stream!(out, self);
    }
}

impl<T1: ToSExpr + ?Sized, T2: ToSExpr + ?Sized> ToSExpr for (&T1, &T2) {
    /// Render an `std::pair` to an s-expression string.
    fn toSExpr_out(&self, out: &mut dyn ostream) {
        stream!(out, "(");
        self.0.toSExpr_out(out);
        stream!(out, " ");
        self.1.toSExpr_out(out);
        stream!(out, ")");
    }
}

impl<T: ToSExpr> ToSExpr for [T] {
    /// Render a vector to an s-expression string.
    /// Convenience wrapper for `std::vector` around the overload using
    /// iterators.
    fn toSExpr_out(&self, out: &mut dyn ostream) {
        toSExpr_range_out(out, self.iter());
    }
}

impl<T: ToSExpr> ToSExpr for Vec<T> {
    fn toSExpr_out(&self, out: &mut dyn ostream) {
        self.as_slice().toSExpr_out(out);
    }
}

/// Render an arbitrary iterator range to an s-expression string.
pub fn toSExpr_range_out<'a, T: ToSExpr + ?Sized + 'a>(
    out: &mut dyn ostream,
    it: impl Iterator<Item = &'a T>,
) {
    stream!(out, "(");
    for (i, t) in it.enumerate() {
        if i > 0 {
            stream!(out, " ");
        }
        t.toSExpr_out(out);
    }
    stream!(out, ")");
}

/// Convert arbitrary data to an s-expression string.
pub fn toSExpr<T: ToSExpr + ?Sized>(t: &T) -> String {
    let mut ss = stringstream::new();
    t.toSExpr_out(&mut ss);
    ss.str()
}

/// Convert an arbitrary iterator range to an s-expression string.
pub fn toSExpr_range<'a, T: ToSExpr + ?Sized + 'a>(it: impl Iterator<Item = &'a T>) -> String {
    let mut ss = stringstream::new();
    toSExpr_range_out(&mut ss, it);
    ss.str()
}
