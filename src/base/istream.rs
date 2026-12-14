//! eikon only: the C++ standard library's input streams as cvc5's parser
//! uses them (`<istream>`, `<fstream>`, `<sstream>`, `std::cin`). Their
//! names are the C++ names; [the output streams](super::ostream) are beside
//! them, and `std::stringstream`, which is both, is defined there.
//!
//! A stream remembers that a read reached its end (`eofbit` and
//! `failbit`): every later read fails, as in C++, until `clear()`.

use std::cell::RefCell;
use std::fs::File;
use std::io::Read;
use std::rc::Rc;

use crate::base::ostream::stringstream;

/// `EOF`, what `get()` returns at the end of the input.
pub const EOF: i32 = -1;

/// `std::istream`: a stream that bytes are read from.
#[allow(non_camel_case_types)]
pub trait istream {
    /// `read(s, n)` and then `gcount()`: reads up to `s.len()` bytes into
    /// `s`, and returns how many it read. Fewer than asked means the end of
    /// the input was reached.
    fn read(&mut self, s: &mut [u8]) -> usize;

    /// `get()`: the next byte, or [`EOF`].
    fn get(&mut self) -> i32;
}

/// Reads up to `s.len()` bytes from `r`, as `std::istream::read` does: until
/// `s` is full or the input ends. An error ends the input.
fn read_full(r: &mut dyn Read, s: &mut [u8]) -> usize {
    let mut n = 0;
    while n < s.len() {
        match r.read(&mut s[n..]) {
            Ok(0) => break,
            Ok(k) => n += k,
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
            Err(_) => break,
        }
    }
    n
}

/// `std::ifstream`, opened for reading.
#[allow(non_camel_case_types)]
pub struct ifstream {
    d_file: Option<std::io::BufReader<File>>,
    d_fail: bool,
}

impl ifstream {
    /// `std::ifstream fs; fs.open(filename, std::fstream::in)`.
    pub fn open(filename: &str) -> ifstream {
        ifstream {
            d_file: File::open(filename).ok().map(std::io::BufReader::new),
            d_fail: false,
        }
    }

    /// `is_open()`
    pub fn is_open(&self) -> bool {
        self.d_file.is_some()
    }
}

impl istream for ifstream {
    fn read(&mut self, s: &mut [u8]) -> usize {
        let Some(f) = self.d_file.as_mut().filter(|_| !self.d_fail) else {
            return 0;
        };
        let n = read_full(f, s);
        if n < s.len() {
            self.d_fail = true;
        }
        n
    }

    fn get(&mut self) -> i32 {
        let mut c = [0u8; 1];
        if self.read(&mut c) == 1 {
            c[0] as i32
        } else {
            EOF
        }
    }
}

/// `std::cin`.
#[allow(non_camel_case_types)]
pub struct stdinstream {
    d_fail: bool,
}

impl istream for stdinstream {
    fn read(&mut self, s: &mut [u8]) -> usize {
        if self.d_fail {
            return 0;
        }
        let n = read_full(&mut std::io::stdin().lock(), s);
        if n < s.len() {
            self.d_fail = true;
        }
        n
    }

    fn get(&mut self) -> i32 {
        let mut c = [0u8; 1];
        if self.read(&mut c) == 1 {
            c[0] as i32
        } else {
            EOF
        }
    }
}

thread_local! {
    static s_cin: Rc<RefCell<stdinstream>> =
        Rc::new(RefCell::new(stdinstream { d_fail: false }));
}

/// `std::cin`, borrowed while it is read from.
pub fn cin() -> Rc<RefCell<stdinstream>> {
    s_cin.with(Rc::clone)
}

impl istream for stringstream {
    /// Reads from what was written, where the last read stopped.
    fn read(&mut self, s: &mut [u8]) -> usize {
        if self.d_fail {
            return 0;
        }
        let bytes = &self.as_str().as_bytes()[self.d_gpos..];
        let n = bytes.len().min(s.len());
        s[..n].copy_from_slice(&bytes[..n]);
        self.d_gpos += n;
        if n < s.len() {
            self.d_fail = true;
        }
        n
    }

    fn get(&mut self) -> i32 {
        let mut c = [0u8; 1];
        if self.read(&mut c) == 1 {
            c[0] as i32
        } else {
            EOF
        }
    }
}
