//! Port of src/base/output.{h,cpp}.
//!
//! Output utility classes and functions.
//!
//! eikon: `Warning() << a << b` is `Warning!(a, b)`, and `WarningOnce() << a`
//! is `WarningOnce!(a)`; as in cvc5, what they print is not evaluated when
//! the channel is off. The channel's stream is shared, as a pointer to a
//! stream is in cvc5: `Rc<RefCell<dyn ostream>>`, the form of `cout()` and
//! `cerr()` (docs/porting.md, "Streams"). Not ported: `TraceC`,
//! `TraceChannel` and the `Trace` macros, as a safe build is not a tracing
//! one (docs/porting.md, "Safe mode decides the scope"); `Cvc5ostream`,
//! `push`, `pop`, `NullC` and `nullStream`, which only the tracing macros
//! need once `Warning!` writes to the channel's stream (the indentation of a
//! `Cvc5ostream` is set only by `push`, and nothing pushes on a warning);
//! the `operator<<` of `std::pair`, which nothing prints yet; and the muzzled
//! variants of the macros, as a safe build is not muzzled.

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::fmt;
use std::rc::Rc;

use crate::base::ostream::{cerr, ios_words, ostream};

/// `class null_streambuf` and `std::ostream null_os(&null_sb)`: a stream
/// that discards what is written to it, and looks like it is functioning,
/// in a non-error state.
#[derive(Default)]
pub struct null_ostream {
    d_words: ios_words,
}

impl fmt::Write for null_ostream {
    /// `int overflow(int c) override { return c; }`
    fn write_str(&mut self, _s: &str) -> fmt::Result {
        Ok(())
    }
}

impl ostream for null_ostream {
    fn iword(&mut self, index: i32) -> &mut i64 {
        self.d_words.iword(index)
    }
}

thread_local! {
    static s_null_os: Rc<RefCell<null_ostream>> = Rc::new(RefCell::new(null_ostream::default()));
    static s_WarningChannel: Rc<RefCell<WarningC>> = Rc::new(RefCell::new(WarningC::new(cerr())));
}

/// `extern std::ostream null_os`
pub fn null_os() -> Rc<RefCell<null_ostream>> {
    s_null_os.with(Rc::clone)
}

/// Whether `a` and `b` are the same stream (`&a == &b` in cvc5).
fn same_stream(a: &Rc<RefCell<dyn ostream>>, b: &Rc<RefCell<dyn ostream>>) -> bool {
    std::ptr::addr_eq(Rc::as_ptr(a), Rc::as_ptr(b))
}

/// The warning output class
pub struct WarningC {
    d_alreadyWarned: BTreeSet<(String, usize)>,
    d_os: Rc<RefCell<dyn ostream>>,
}

impl WarningC {
    /// `explicit WarningC(std::ostream* os)`
    pub fn new(os: Rc<RefCell<dyn ostream>>) -> WarningC {
        WarningC {
            d_alreadyWarned: BTreeSet::new(),
            d_os: os,
        }
    }

    /// `std::ostream& setStream(std::ostream* os)`
    pub fn setStream(&mut self, os: Rc<RefCell<dyn ostream>>) -> Rc<RefCell<dyn ostream>> {
        self.d_os = os;
        Rc::clone(&self.d_os)
    }

    /// `std::ostream& getStream() const`
    pub fn getStream(&self) -> Rc<RefCell<dyn ostream>> {
        Rc::clone(&self.d_os)
    }

    /// `bool isOn() const`: whether the stream is not `null_os`.
    pub fn isOn(&self) -> bool {
        let null: Rc<RefCell<dyn ostream>> = null_os();
        !same_stream(&self.d_os, &null)
    }

    /// This function supports the WarningOnce() macro, which allows you
    /// to easily indicate that a warning should be emitted, but only
    /// once for a given run of cvc5.
    pub fn warnOnce(&mut self, file: &str, line: usize) -> bool {
        let pr = (file.to_string(), line);
        if self.d_alreadyWarned.contains(&pr) {
            // signal caller not to warn again
            return false;
        }
        // okay warn this time, but don't do it again
        self.d_alreadyWarned.insert(pr);
        true
    }
}

/// `extern WarningC WarningChannel`, which writes to `std::cerr` until a
/// stream is set.
pub fn WarningChannel() -> Rc<RefCell<WarningC>> {
    s_WarningChannel.with(Rc::clone)
}

/// `Warning() << a << b << ...`: writes `a`, `b`, ... to the warning
/// channel's stream if the channel is on, and evaluates none of them if it
/// is not.
#[macro_export]
macro_rules! Warning {
    ($($e:expr),* $(,)?) => {{
        let channel = $crate::base::output::WarningChannel();
        let on = channel.borrow().isOn();
        if on {
            let os = channel.borrow().getStream();
            $crate::stream!(&mut *os.borrow_mut() $(, $e)*);
        }
    }};
}

/// `WarningOnce() << a << ...`: as [`Warning!`], but only the first time
/// that this place in the source is reached with the channel on.
#[macro_export]
macro_rules! WarningOnce {
    ($($e:expr),* $(,)?) => {{
        let channel = $crate::base::output::WarningChannel();
        let on = channel.borrow().isOn()
            && channel.borrow_mut().warnOnce(file!(), line!() as usize);
        if on {
            let os = channel.borrow().getStream();
            $crate::stream!(&mut *os.borrow_mut() $(, $e)*);
        }
    }};
}
