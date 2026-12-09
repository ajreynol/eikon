// Port of src/options/io_utils_template.{h,cpp}: the template that
// mkoptions.py fills to make io_utils.rs. It is not compiled as it stands;
// build.rs writes the filled template to $OUT_DIR/src/options/io_utils.rs,
// which src/options/mod.rs includes.
//
// A collection of utilities to apply options that change how we print objects
// (mostly nodes) to streams. The core idea is to attach the options to every
// stream via `std::ios_base::iword()`, allowing both persistent options that
// are associated to a stream (and thus in place even when the code using it has
// no access to options) and options that are different for different output
// streams.
//
// The options should call the appropriate `setDefault*` when an option is set,
// which changes the default for streams that have no values set yet.
// For any object derived from `std::ios_base` (this includes all standard
// streams), `apply*()` will set the given values on the given object while
// `get*()` retrieves the specified option.
//
// eikon: the header and the source are one file, and Rust declares nothing
// apart from its definition, so the declarations (`iodecls`) have no
// counterpart.
// `std::ios_base&` is `&mut dyn ostream` (src/base/ostream.rs).
// `static_cast<long>` and its inverse are the trait `IosData`, which
// mkoptions.py implements for the printer's modes. An index of
// `std::ios_base::xalloc()`, which C++ takes before `main`, is taken on first
// use. A `Scope` holds the stream whose options it restores and lends it:
// what is written within the scope is written to `&mut *scope`.

use std::cell::Cell;
use std::ops::{Deref, DerefMut};
use std::sync::LazyLock;

use crate::base::ostream::{ostream, xalloc};
use crate::options::language::Language;
#[allow(unused_imports)]
use crate::options::printer_options::*;

// There is no good way to figure out whether the value behind iword() was
// explicitly set. The default value is zero; we shift by some random constant
// such that zero is never a valid value, and we can still use both negative
// and positive values.
const value_offset: i64 = 1024;

/// eikon: `static_cast<long>(value)` and `static_cast<T>(l)` for the types
/// of the printer's options.
pub trait IosData: Copy {
    fn to_long(self) -> i64;
    fn from_long(l: i64) -> Self;
}

impl IosData for bool {
    fn to_long(self) -> i64 {
        self as i64
    }
    fn from_long(l: i64) -> Self {
        l != 0
    }
}

impl IosData for i64 {
    fn to_long(self) -> i64 {
        self
    }
    fn from_long(l: i64) -> Self {
        l
    }
}

impl IosData for Language {
    fn to_long(self) -> i64 {
        self as i32 as i64
    }
    fn from_long(l: i64) -> Self {
        match l {
            -1 => Language::LANG_AUTO,
            0 => Language::LANG_SMTLIB_V2_6,
            1 => Language::LANG_SYGUS_V2,
            2 => Language::LANG_AST,
            _ => Language::LANG_MAX,
        }
    }
}

${io_data_impls}$

fn setData<T: IosData>(ios: &mut dyn ostream, iosIndex: i32, value: T) {
    *ios.iword(iosIndex) = value.to_long() + value_offset;
}

fn getData<T: IosData>(ios: &mut dyn ostream, iosIndex: i32, defaultValue: T) -> T {
    let l = *ios.iword(iosIndex);
    if l == 0 {
        return defaultValue;
    }
    T::from_long(l - value_offset)
}

${ioimpls}$

/// A scope to copy and restore the options on an `std::ios_base` object in
/// an RAII-style fashion. The options are read from the ios object on
/// construction and restored on destruction of the scope.
pub struct Scope<'a> {
    /** The ios object */
    d_ios: &'a mut dyn ostream,

    ${ioscope_members}$
}

impl<'a> Scope<'a> {
    /** Copy the options from the ios object */
    pub fn new(ios: &'a mut dyn ostream) -> Scope<'a> {
        ${ioscope_memberinit}$
        Scope {
            d_ios: ios,
            ${ioscope_fields}$
        }
    }
}

impl Drop for Scope<'_> {
    /** Copy the options from the ios object */
    fn drop(&mut self) {
        ${ioscope_restore}$
    }
}

impl<'a> Deref for Scope<'a> {
    type Target = dyn ostream + 'a;
    fn deref(&self) -> &Self::Target {
        &*self.d_ios
    }
}

impl<'a> DerefMut for Scope<'a> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut *self.d_ios
    }
}
