//! Port of src/parser/input.{h,cpp}.
//!
//! input class.
//!
//! eikon: `getStream()` returns the stream shared, as the lexer keeps it
//! (`std::istream* d_istream`); a stream the caller lends
//! (`mkStreamInput`) is one the caller shares (src/base/istream.rs).

use std::cell::RefCell;
use std::rc::Rc;

use eikon::base::istream::{ifstream, istream};
use eikon::base::ostream::stringstream;
use eikon::throw;

use crate::include::cvc5::cvc5_parser::ParserException;

/// Wrapper to setup the necessary information for constructing a flex Lexer.
///
/// Currently this is std::istream& obtainable via getStream.
pub trait Input {
    /// Get the stream to pass to the flex lexer.
    fn getStream(&self) -> Rc<RefCell<dyn istream>>;

    /// Is the stream of this input an interactive input? If so, we will read
    /// it character-by-character.
    fn isInteractive(&self) -> bool {
        false
    }
}

impl dyn Input {
    /// Set the input for the given file.
    ///
    /// @param filename the input filename
    pub fn mkFileInput(filename: &str) -> Box<dyn Input> {
        Box::new(FileInput::new(filename))
    }

    /// Set the input for the given stream.
    ///
    /// @param input the input stream
    /// @param name the name of the stream, for use in error messages
    pub fn mkStreamInput(input: Rc<RefCell<dyn istream>>) -> Box<dyn Input> {
        Box::new(StreamInput::new(input))
    }

    /// Set the input for the given string
    ///
    /// @param input the input string
    /// @param name the name of the stream, for use in error messages
    pub fn mkStringInput(input: &str) -> Box<dyn Input> {
        Box::new(StringInput::new(input))
    }
}

/// File input class
struct FileInput {
    /// File stream
    d_fs: Rc<RefCell<ifstream>>,
}

impl FileInput {
    fn new(filename: &str) -> FileInput {
        let d_fs = ifstream::open(filename);
        if !d_fs.is_open() {
            let ss = format!("Couldn't open file: {filename}");
            throw!(ParserException::new(ss));
        }
        FileInput {
            d_fs: Rc::new(RefCell::new(d_fs)),
        }
    }
}

impl Input for FileInput {
    fn getStream(&self) -> Rc<RefCell<dyn istream>> {
        self.d_fs.clone()
    }
}

/// Stream reference input class
struct StreamInput {
    /// Reference to stream
    d_input: Rc<RefCell<dyn istream>>,
}

impl StreamInput {
    fn new(input: Rc<RefCell<dyn istream>>) -> StreamInput {
        StreamInput { d_input: input }
    }
}

impl Input for StreamInput {
    fn getStream(&self) -> Rc<RefCell<dyn istream>> {
        self.d_input.clone()
    }
    fn isInteractive(&self) -> bool {
        true
    }
}

/// String input class, which buffers to a std::stringstream
struct StringInput {
    /// Reference to stream
    d_input: Rc<RefCell<stringstream>>,
}

impl StringInput {
    fn new(input: &str) -> StringInput {
        let mut d_input = stringstream::new();
        d_input.str_string(input);
        StringInput {
            d_input: Rc::new(RefCell::new(d_input)),
        }
    }
}

impl Input for StringInput {
    fn getStream(&self) -> Rc<RefCell<dyn istream>> {
        self.d_input.clone()
    }
}
