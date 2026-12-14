//! Port of src/options/managed_streams.{h,cpp}.
//!
//! Wrappers to handle memory management of streams.
//!
//! This file contains wrappers to handle special cases of managing memory
//! related to streams stored in options.
//!
//! eikon: safe mode opens no stream. The options whose values are managed
//! streams (`err`, `in`, `out` and `write-partitions-to`) are expert, which
//! safe mode refuses to set (`--out=stderr` and `(set-option
//! :regular-output-channel "stderr")` are errors on the reference binary),
//! and nothing in the library sets them otherwise. So each keeps the stream
//! its constructor gives it, and what only opening one reaches is left out:
//! `ManagedStream::open`, `specialCases`, `d_owned`, `detail::openOStream`,
//! `detail::openIStream` and `cvc5_errno_failreason`. `d_nonowned` is the
//! stream's description, which names the standard stream it is.
//! `operator*`, `operator->`, `getPtr()` and the conversions to the stream
//! are `star()`, which returns the standard stream (src/base/ostream.rs,
//! src/base/istream.rs).

use std::cell::RefCell;
use std::fmt;
use std::rc::Rc;

use crate::base::istream::{cin, stdinstream};
use crate::base::ostream::{cerr, cout, stdstream};

/// Implements memory management for streams, both input and output. It is
/// intended to be subclassed, where a subclass can provide a default value and
/// special cases. Usually, users should use one of these subclasses.
/// The template argument type should be either std::istream or std::ostream,
/// indicating whether the type wraps an input or output stream.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ManagedStream {
    d_description: String,
}

impl ManagedStream {
    /// `ManagedStream(Stream* nonowned, std::string description)`
    fn new(description: &str) -> Self {
        ManagedStream {
            d_description: description.to_string(),
        }
    }

    pub fn description(&self) -> &str {
        &self.d_description
    }
}

impl fmt::Display for ManagedStream {
    /// `std::ostream& operator<<(std::ostream& os, const ManagedStream<Stream>& ms)`
    fn fmt(&self, os: &mut fmt::Formatter<'_>) -> fmt::Result {
        os.write_str(self.description())
    }
}

/// Managed error output. It recognizes "stderr" and "--" as special valued for
/// std::cerr.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ManagedErr {
    pub(crate) base: ManagedStream,
}

impl Default for ManagedErr {
    /// `ManagedErr()`
    fn default() -> Self {
        ManagedErr {
            base: ManagedStream::new("stderr"),
        }
    }
}

/// Managed standard input. It recognizes "stdin" and "--" as special valued for
/// std::cin.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ManagedIn {
    pub(crate) base: ManagedStream,
}

impl Default for ManagedIn {
    /// `ManagedIn()`
    fn default() -> Self {
        ManagedIn {
            base: ManagedStream::new("stdin"),
        }
    }
}

/// Managed standard output. It recognizes "stdout" and "--" as special valued
/// for std::cout.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ManagedOut {
    pub(crate) base: ManagedStream,
}

impl Default for ManagedOut {
    /// `ManagedOut()`
    fn default() -> Self {
        ManagedOut {
            base: ManagedStream::new("stdout"),
        }
    }
}

impl ManagedErr {
    /// `operator*()`: `std::cerr`, the only stream it has in safe mode.
    pub fn star(&self) -> Rc<RefCell<stdstream>> {
        cerr()
    }
}

impl ManagedIn {
    /// `operator*()`: `std::cin`, the only stream it has in safe mode.
    pub fn star(&self) -> Rc<RefCell<stdinstream>> {
        cin()
    }
}

impl ManagedOut {
    /// `operator*()`: `std::cout`, the only stream it has in safe mode.
    pub fn star(&self) -> Rc<RefCell<stdstream>> {
        cout()
    }
}

impl fmt::Display for ManagedErr {
    fn fmt(&self, os: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.base.fmt(os)
    }
}

impl fmt::Display for ManagedIn {
    fn fmt(&self, os: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.base.fmt(os)
    }
}

impl fmt::Display for ManagedOut {
    fn fmt(&self, os: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.base.fmt(os)
    }
}
