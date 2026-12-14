//! eikon only: the C++ standard library's output streams as cvc5 uses them
//! (`<ios>`, `<ostream>`, `<sstream>`, `<iostream>`). Their names are the
//! C++ names.
//!
//! A stream carries words (`std::ios_base::iword`), which cvc5 uses to keep
//! the printer's settings in each stream (options/io_utils): `out << n`
//! prints `n` with `out`'s settings, and a fresh stream has none, so it
//! prints with the defaults. `std::ostream&` is `&mut dyn ostream`, and
//! `out << a << b` is `stream!(out, a, b)`: what `Display` writes is written
//! with it, and a node or a type, whose printing reads the stream's words,
//! writes itself through [`StreamOut`]. A `fmt::Formatter` is a fresh stream
//! ([`formatter_stream`]). (docs/porting.md, "Streams".)

use std::cell::RefCell;
use std::fmt;
use std::io::Write;
use std::rc::Rc;
use std::sync::atomic::{AtomicI32, Ordering};

/// `std::ostream`: a stream that text is written to, with its words.
#[allow(non_camel_case_types)]
pub trait ostream: fmt::Write {
    /// `ios_base::iword(index)`: the stream's word `index`, 0 until it is set.
    fn iword(&mut self, index: i32) -> &mut i64;

    /// `flush()`; nothing for a stream that keeps what it is given.
    fn flush(&mut self) {}
}

static s_xalloc: AtomicI32 = AtomicI32::new(0);

/// `std::ios_base::xalloc()`: an index for `iword` that no other call
/// returns.
pub fn xalloc() -> i32 {
    s_xalloc.fetch_add(1, Ordering::Relaxed)
}

/// The words of a stream, all 0 until set.
#[allow(non_camel_case_types)]
#[derive(Clone, Debug, Default)]
pub struct ios_words {
    d_words: Vec<i64>,
}

impl ios_words {
    pub fn iword(&mut self, index: i32) -> &mut i64 {
        let i = index as usize;
        if i >= self.d_words.len() {
            self.d_words.resize(i + 1, 0);
        }
        &mut self.d_words[i]
    }
}

/// `std::stringstream`, written to and then read with `str()`, or read as
/// an input stream (src/base/istream.rs).
#[allow(non_camel_case_types)]
#[derive(Clone, Debug, Default)]
pub struct stringstream {
    d_str: String,
    d_words: ios_words,
    /// Where the next read starts.
    pub(crate) d_gpos: usize,
    /// Whether a read reached the end (`eofbit` and `failbit`).
    pub(crate) d_fail: bool,
}

impl stringstream {
    pub fn new() -> stringstream {
        stringstream::default()
    }

    /// `str()`
    pub fn str(&self) -> String {
        self.d_str.clone()
    }

    /// `str()`, lent.
    pub fn as_str(&self) -> &str {
        &self.d_str
    }

    /// `str(s)`: replaces what was written with `s`, and keeps the stream's
    /// settings (its iwords), as C++'s does. Reading starts again at the
    /// beginning.
    pub fn str_string(&mut self, s: &str) {
        self.d_str = s.to_string();
        self.d_gpos = 0;
    }

    /// `clear()`: reads no longer fail because one reached the end.
    pub fn clear(&mut self) {
        self.d_fail = false;
    }
}

impl fmt::Write for stringstream {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.d_str.push_str(s);
        Ok(())
    }
}

impl ostream for stringstream {
    fn iword(&mut self, index: i32) -> &mut i64 {
        self.d_words.iword(index)
    }
}

/// `std::cout` or `std::cerr`.
#[allow(non_camel_case_types)]
pub struct stdstream {
    d_err: bool,
    d_words: ios_words,
}

impl fmt::Write for stdstream {
    /// A write that fails is not reported, as a C++ stream only sets its
    /// `failbit`.
    fn write_str(&mut self, s: &str) -> fmt::Result {
        let _ = if self.d_err {
            std::io::stderr().write_all(s.as_bytes())
        } else {
            std::io::stdout().write_all(s.as_bytes())
        };
        Ok(())
    }
}

impl ostream for stdstream {
    fn iword(&mut self, index: i32) -> &mut i64 {
        self.d_words.iword(index)
    }
    fn flush(&mut self) {
        let _ = if self.d_err {
            std::io::stderr().flush()
        } else {
            std::io::stdout().flush()
        };
    }
}

thread_local! {
    static s_cout: Rc<RefCell<stdstream>> = Rc::new(RefCell::new(stdstream {
        d_err: false,
        d_words: ios_words::default(),
    }));
    static s_cerr: Rc<RefCell<stdstream>> = Rc::new(RefCell::new(stdstream {
        d_err: true,
        d_words: ios_words::default(),
    }));
}

/// `std::cout`, borrowed while it is written to:
/// `stream!(&mut *cout().borrow_mut(), ...)`.
pub fn cout() -> Rc<RefCell<stdstream>> {
    s_cout.with(Rc::clone)
}

/// `std::cerr`, as [`cout`].
pub fn cerr() -> Rc<RefCell<stdstream>> {
    s_cerr.with(Rc::clone)
}

/// A `fmt::Formatter` as a stream: a fresh stream, whose words are all 0, as
/// a `std::stringstream` that `toString()` makes. `Display` of what reads
/// the stream's words writes to one.
#[allow(non_camel_case_types)]
pub struct formatter_stream<'a, 'b> {
    d_f: &'a mut fmt::Formatter<'b>,
    d_words: ios_words,
}

impl<'a, 'b> formatter_stream<'a, 'b> {
    pub fn new(f: &'a mut fmt::Formatter<'b>) -> Self {
        formatter_stream {
            d_f: f,
            d_words: ios_words::default(),
        }
    }
}

impl fmt::Write for formatter_stream<'_, '_> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.d_f.write_str(s)
    }
}

impl ostream for formatter_stream<'_, '_> {
    fn iword(&mut self, index: i32) -> &mut i64 {
        self.d_words.iword(index)
    }
}

/// What `operator<<` writes to a stream. Everything that `Display` writes
/// writes itself with it; a type whose printing reads the stream's words
/// (a node, a type) has no `Display` and implements this instead.
pub trait StreamOut {
    fn stream_out(&self, out: &mut dyn ostream);
}

impl<T: fmt::Display + ?Sized> StreamOut for T {
    fn stream_out(&self, out: &mut dyn ostream) {
        let _ = write!(out, "{self}");
    }
}

/// `std::endl`: writes a newline and flushes the stream
/// (`stream!(out, "success", endl)`).
#[allow(non_camel_case_types)]
pub struct endl;

impl StreamOut for endl {
    fn stream_out(&self, out: &mut dyn ostream) {
        let _ = out.write_str("\n");
        out.flush();
    }
}

/// `out << a << b << ...`: `stream!(out, a, b, ...)`, where `out` is a
/// `&mut` stream. A C++ stream's failure is not checked, and neither is
/// this one's.
#[macro_export]
macro_rules! stream {
    ($out:expr $(, $e:expr)* $(,)?) => {{
        #[allow(unused_imports)]
        use $crate::base::ostream::StreamOut as _;
        #[allow(unused_variables)]
        let out: &mut dyn $crate::base::ostream::ostream = $out;
        $( ($e).stream_out(&mut *out); )*
    }};
}
