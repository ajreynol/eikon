//! Port of src/parser/lexer.{h,cpp}.
//!
//! Base class lexer
//!
//! eikon: `Lexer` is a trait with its data in [`Lexer_data`]
//! (docs/porting.md, "Inheritance and virtual methods"); its methods take
//! `&self`, and its data is in cells. `tokenStr()` returns the string,
//! which cvc5 lends as a `const char*`.

use std::cell::{Cell, RefCell};
use std::fmt;
use std::rc::Rc;

use eikon::base::istream::{EOF, istream};
use eikon::base::ostream::endl;
use eikon::{Assert, Warning, throw};

use crate::include::cvc5::cvc5_parser::{ParserEndOfFileException, ParserException};
use crate::input::Input;
use crate::tokens::Token;

/// A location for tracking parse errors
#[derive(Clone, Copy, Debug)]
pub struct Location {
    pub d_line: u32,
    pub d_column: u32,
}

impl Default for Location {
    fn default() -> Self {
        Location {
            d_line: 1,
            d_column: 1,
        }
    }
}

impl fmt::Display for Location {
    fn fmt(&self, o: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(o, "{}:{}", self.d_line, self.d_column)
    }
}

/// A span for tracking parse errors
#[derive(Clone, Copy, Debug, Default)]
pub struct Span {
    pub d_start: Location,
    pub d_end: Location,
}

impl fmt::Display for Span {
    fn fmt(&self, o: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(o, "{}-{}", self.d_start, self.d_end)
    }
}

pub const INPUT_BUFFER_SIZE: usize = 32768;

/// The base lexer class. The main methods to override are initialize and
/// nextTokenInternal.
pub trait Lexer {
    /// The data members of the base class.
    fn Lexer_data(&self) -> &Lexer_data;

    /// Initialize the lexer to generate tokens from stream input.
    /// @param input The input stream
    /// @param inputName The name for debugging
    fn initialize(&self, input: &dyn Input, inputName: &str) {
        let d = self.Lexer_data();
        *d.d_istream.borrow_mut() = Some(input.getStream());
        d.d_isInteractive.set(input.isInteractive());
        *d.d_inputName.borrow_mut() = inputName.to_string();
        self.initSpan();
        d.d_peeked.borrow_mut().clear();
        d.d_bufferPos.set(0);
        d.d_bufferEnd.set(0);
        d.d_peekedChar.set(false);
        d.d_chPeeked.set(0);
    }

    /// String corresponding to the last token (old top of stack). This is only
    /// valid if no tokens are currently peeked.
    fn tokenStr(&self) -> String;

    /// Advance to the next token (pop from stack)
    fn nextToken(&self) -> Token {
        let t = self.Lexer_data().d_peeked.borrow_mut().pop();
        match t {
            // Call the derived yylex() and convert it to a token
            None => self.nextTokenInternal(),
            Some(t) => t,
        }
    }

    /// Add a token back into the stream (push to stack)
    fn peekToken(&self) -> Token {
        // since d_peeked is first in, last out, we should not peek more than once
        // or the order is swapped.
        Assert!(self.Lexer_data().d_peeked.borrow().is_empty());
        // parse next token
        let t = self.nextTokenInternal();
        // reinsert it immediately
        self.reinsertToken(t);
        // return it
        t
    }

    /// Expect a token `t` as the next one. Error o.w.
    fn eatToken(&self, t: Token) {
        let tt = self.nextToken();
        if t != tt {
            let o = format!("Expected a {t}");
            self.unexpectedTokenError(tt, &o);
        }
    }

    /// Expect a token `t` or `f` as the next one, or throw a parse error
    /// otherwise. Return true if `t`.
    fn eatTokenChoice(&self, t: Token, f: Token) -> bool {
        let tt = self.nextToken();
        if tt == t {
            return true;
        } else if tt != f {
            let o = format!("Expected {t} or {f}");
            self.unexpectedTokenError(tt, &o);
        }
        false
    }

    /// reinsert token, read back first in, last out
    fn reinsertToken(&self, t: Token) {
        self.Lexer_data().d_peeked.borrow_mut().push(t);
    }

    /// Used to report warnings, with the current source location attached.
    fn warning(&self, msg: &str) {
        let d = self.Lexer_data();
        let span = d.d_span.get();
        Warning!(
            d.d_inputName.borrow(),
            ':',
            span.d_start.d_line,
            '.',
            span.d_start.d_column,
            ": ",
            msg,
            endl
        );
    }

    /// Used to report errors, with the current source location attached.
    fn parseError(&self, msg: &str, eofException: Option<bool>) -> ! {
        let d = self.Lexer_data();
        let span = d.d_span.get();
        let inputName = d.d_inputName.borrow().clone();
        if eofException.unwrap_or(false) {
            throw!(ParserEndOfFileException::new_location(
                msg,
                &inputName,
                span.d_start.d_line as u64,
                span.d_start.d_column as u64
            ));
        } else {
            throw!(ParserException::new_location(
                msg,
                &inputName,
                span.d_start.d_line as u64,
                span.d_start.d_column as u64
            ));
        }
    }

    /// Error. Got `t`, expected `info`.
    fn unexpectedTokenError(&self, t: Token, info: &str) -> ! {
        Assert!(self.Lexer_data().d_peeked.borrow().is_empty());
        let o = format!("{info}, got `{}` ({t}).", self.tokenStr());
        // Note that we treat this as an EOF exception if the token is EOF_TOK.
        // This is important for exception handling in interactive mode.
        self.parseError(&o, Some(t == Token::EOF_TOK));
    }

    // -----------------
    /// Compute the next token by reading from the stream
    fn nextTokenInternal(&self) -> Token;

    /// Get the next character
    fn readNextChar(&self) -> i32 {
        let d = self.Lexer_data();
        if d.d_bufferPos.get() < d.d_bufferEnd.get() {
            d.d_ch.set(d.d_buffer.borrow()[d.d_bufferPos.get()] as i32);
            d.d_bufferPos.set(d.d_bufferPos.get() + 1);
        } else {
            let is = d.d_istream.borrow().clone();
            let is = is.expect("the lexer has no input");
            if d.d_isInteractive.get() {
                d.d_ch.set(is.borrow_mut().get());
            } else {
                let mut buffer = d.d_buffer.borrow_mut();
                let n = is.borrow_mut().read(&mut buffer[..]);
                d.d_bufferEnd.set(n);
                if n == 0 {
                    d.d_ch.set(EOF);
                    d.d_bufferPos.set(0);
                } else {
                    d.d_ch.set(buffer[0] as i32);
                    d.d_bufferPos.set(1);
                }
            }
        }
        d.d_ch.get()
    }

    /// Get the next character
    fn nextChar(&self) -> i32 {
        let d = self.Lexer_data();
        let res;
        if d.d_peekedChar.get() {
            res = d.d_chPeeked.get();
            d.d_peekedChar.set(false);
        } else {
            res = self.readNextChar();
            let mut span = d.d_span.get();
            if res == '\n' as i32 {
                span.d_end.d_line += 1;
                span.d_end.d_column = 0;
            } else {
                span.d_end.d_column += 1;
            }
            d.d_span.set(span);
        }
        res
    }

    /// Save character
    fn saveChar(&self, ch: i32) {
        let d = self.Lexer_data();
        Assert!(!d.d_peekedChar.get());
        d.d_peekedChar.set(true);
        d.d_chPeeked.set(ch);
    }

    // -----------------
    /// Used to initialize d_span.
    fn initSpan(&self) {
        let mut span = Span::default();
        span.d_start.d_line = 1;
        span.d_start.d_column = 0;
        span.d_end.d_line = 1;
        span.d_end.d_column = 0;
        self.Lexer_data().d_span.set(span);
    }

    /// Sets the spans start to its current end.
    fn bumpSpan(&self) {
        let d = self.Lexer_data();
        let mut span = d.d_span.get();
        span.d_start.d_line = span.d_end.d_line;
        span.d_start.d_column = span.d_end.d_column;
        d.d_span.set(span);
    }

    /// Add columns or lines to the end location of the span.
    fn addColumns(&self, columns: u32) {
        let d = self.Lexer_data();
        let mut span = d.d_span.get();
        span.d_end.d_column += columns;
        d.d_span.set(span);
    }

    fn addLines(&self, lines: u32) {
        let d = self.Lexer_data();
        let mut span = d.d_span.get();
        span.d_end.d_line += lines;
        span.d_end.d_column = 0;
        d.d_span.set(span);
    }
}

/// The data members of [`Lexer`].
pub struct Lexer_data {
    /// Span of last token pulled from underlying lexer (old top of stack)
    pub d_span: Cell<Span>,
    /// Name of current input, for debugging
    pub d_inputName: RefCell<String>,
    /// The peeked stack. When we peek at the next token, it is added to this
    /// vector. When we read a token, if this vector is non-empty, we return the
    /// back of it and pop.
    pub d_peeked: RefCell<Vec<Token>>,
    /// The input
    d_istream: RefCell<Option<Rc<RefCell<dyn istream>>>>,
    /// True if the input stream is interactive
    d_isInteractive: Cell<bool>,
    /// The current buffer
    d_buffer: RefCell<Box<[u8]>>,
    /// The position in the current buffer we are reading from
    d_bufferPos: Cell<usize>,
    /// The size of characters in the current buffer
    d_bufferEnd: Cell<usize>,
    /// The current character we read.
    d_ch: Cell<i32>,
    /// True if we have a saved character that has not been consumed yet.
    d_peekedChar: Cell<bool>,
    /// The saved character.
    d_chPeeked: Cell<i32>,
}

impl Lexer_data {
    pub fn new() -> Lexer_data {
        Lexer_data {
            d_span: Cell::new(Span::default()),
            d_inputName: RefCell::new(String::new()),
            d_peeked: RefCell::new(Vec::new()),
            d_istream: RefCell::new(None),
            d_isInteractive: Cell::new(false),
            d_buffer: RefCell::new(vec![0u8; INPUT_BUFFER_SIZE].into_boxed_slice()),
            d_bufferPos: Cell::new(0),
            d_bufferEnd: Cell::new(0),
            d_ch: Cell::new(0),
            d_peekedChar: Cell::new(false),
            d_chPeeked: Cell::new(0),
        }
    }
}

impl Default for Lexer_data {
    fn default() -> Self {
        Self::new()
    }
}
