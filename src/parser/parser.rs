//! Port of src/parser/parser.{h,cpp}.
//!
//! Base class for  parsing.
//!
//! eikon: `Parser` is a trait with its data in [`Parser_data`]
//! (docs/porting.md, "Inheritance and virtual methods"). The parser points
//! to its lexer, a member of the derived parser that the derived parser
//! holds in an `Rc`, with a `Weak` it sets after construction; the parser
//! state, another such member, points back to the parser, so a parser is
//! made in an `Rc` and `mkParser` returns it shared (docs/porting.md,
//! "Mutual references"). The `Trace` statements are not ported
//! (docs/porting.md, "Not built").

use std::cell::{Cell, RefCell};
use std::rc::{Rc, Weak};

use eikon::Unhandled;
use eikon::base::exception::{catch, rethrow};
use eikon::base::istream::istream;
use eikon::base::pointer::Pointer;
use eikon::include::cvc5::cvc5::{Solver, Term};
use eikon::include::cvc5::cvc5_types::modes;

use crate::commands::Cmd;
use crate::include::cvc5::cvc5_parser::ParserException;
use crate::input::Input;
use crate::lexer::Lexer;
use crate::parser_state::{ParserStateCallback, ParsingMode};
use crate::smt2::smt2_parser::Smt2Parser;
use crate::sym_manager::SymManager;

/// The data members of [`Parser`].
pub struct Parser_data<'a> {
    /// Solver
    pub d_solver: &'a Solver,
    /// Symbol manager
    pub d_sm: Weak<SymManager>,
    /// The lexer we are using
    pub d_lex: RefCell<Option<Weak<dyn Lexer>>>,
    /// The flex input
    pub d_flexInput: RefCell<Option<Box<dyn Input>>>,
    /// Are we done
    pub d_done: Cell<bool>,
}

impl<'a> Parser_data<'a> {
    pub fn new(solver: &'a Solver, sm: &Rc<SymManager>) -> Parser_data<'a> {
        Parser_data {
            d_solver: solver,
            d_sm: Rc::downgrade(sm),
            d_lex: RefCell::new(None),
            d_flexInput: RefCell::new(None),
            d_done: Cell::new(true),
        }
    }

    /// `d_lex`, which must be set.
    fn lex(&self) -> Rc<dyn Lexer> {
        self.d_lex
            .borrow()
            .as_ref()
            .expect("the parser has no lexer")
            .get()
    }
}

/// A parser that uses the Lexer for lexing. It is used as a callback
/// for error reporting. Its main methods are those that set up the input,
/// nextCommand for parsing commands and nextExpression for parsing terms.
pub trait Parser<'a>: ParserStateCallback {
    /// The data members of the base class.
    fn Parser_data(&self) -> &Parser_data<'a>;

    /// Set the logic
    ///
    /// @param name The name of the logic.
    fn setLogic(&self, _name: &str) {}

    /// Set the input for the given file.
    ///
    /// @param filename the input filename
    fn setFileInput(&self, filename: &str) {
        *self.Parser_data().d_flexInput.borrow_mut() = Some(<dyn Input>::mkFileInput(filename));
        self.initializeInput(filename);
    }

    /// Set the input for the given stream.
    ///
    /// @param input the input stream
    /// @param name the name of the stream, for use in error messages
    fn setStreamInput(&self, input: Rc<RefCell<dyn istream>>, name: &str) {
        *self.Parser_data().d_flexInput.borrow_mut() = Some(<dyn Input>::mkStreamInput(input));
        self.initializeInput(name);
    }

    /// Set the input for the given string
    ///
    /// @param input the input string
    /// @param name the name of the stream, for use in error messages
    fn setStringInput(&self, input: &str, name: &str) {
        *self.Parser_data().d_flexInput.borrow_mut() = Some(<dyn Input>::mkStringInput(input));
        self.initializeInput(name);
    }

    /// Parse and return the next command.
    fn nextCommand(&self) -> Option<Box<dyn Cmd>> {
        let r = catch(|| {
            let cmd = self.parseNextCommand();
            self.setDone(Some(cmd.is_none()));
            cmd
        });
        match r {
            Ok(cmd) => cmd,
            Err(e) => {
                self.setDone(None);
                if e.is::<ParserException>() {
                    rethrow(e);
                }
                // `catch (std::exception& e)`: every exception cvc5 throws
                self.parseError(e.what())
            }
        }
    }

    /// Parse and return the next expression.
    fn nextTerm(&self) -> Term {
        let mut result = Term::default();
        if !self.Parser_data().d_done.get() {
            let r = catch(|| {
                let result = self.parseNextTerm();
                self.setDone(Some(result.isNull()));
                result
            });
            match r {
                Ok(t) => result = t,
                Err(e) => {
                    self.setDone(None);
                    if e.is::<ParserException>() {
                        rethrow(e);
                    }
                    // `catch (std::exception& e)`: every exception cvc5 throws
                    self.parseError(e.what())
                }
            }
        }
        result
    }

    /// Is this parser done reading input?
    fn done(&self) -> bool {
        self.Parser_data().d_done.get()
    }

    /// Initialize input
    fn initializeInput(&self, name: &str) {
        let d = self.Parser_data();
        d.d_done.set(false);
        let lex = d.lex();
        let input = d.d_flexInput.borrow();
        lex.initialize(input.as_deref().expect("the parser has no input"), name);
    }

    /// Sets the done flag
    fn setDone(&self, done: Option<bool>) {
        self.Parser_data().d_done.set(done.unwrap_or(true));
    }

    /// Parse and return the next command.
    /// NOTE: currently memory management of commands is handled internally.
    fn parseNextCommand(&self) -> Option<Box<dyn Cmd>>;

    /// Parse and return the next expression.
    fn parseNextTerm(&self) -> Term;
}

/// `Parser::warning`, `Parser::parseError` and `Parser::unexpectedEOF`, the
/// overrides of [`ParserStateCallback`]'s methods, which a parser's
/// implementation of that trait calls.
pub fn Parser_warning<'a, P: Parser<'a> + ?Sized>(this: &P, msg: &str) {
    this.Parser_data().lex().warning(msg);
}

/// See [`Parser_warning`].
pub fn Parser_parseError<'a, P: Parser<'a> + ?Sized>(this: &P, msg: &str) -> ! {
    this.Parser_data().lex().parseError(msg, None)
}

/// See [`Parser_warning`].
pub fn Parser_unexpectedEOF<'a, P: Parser<'a> + ?Sized>(this: &P, msg: &str) -> ! {
    this.Parser_data().lex().parseError(msg, Some(true))
}

impl<'a> dyn Parser<'a> + 'a {
    /// make flex parser from language string
    pub fn mkParser(
        lang: modes::InputLanguage,
        solver: &'a Solver,
        sm: &Rc<SymManager>,
    ) -> Rc<dyn Parser<'a> + 'a> {
        let parser: Rc<dyn Parser<'a> + 'a> = if lang == modes::InputLanguage::SMT_LIB_2_6
            || lang == modes::InputLanguage::SYGUS_2_1
        {
            let isSygus = lang == modes::InputLanguage::SYGUS_2_1;
            let mut parsingMode = ParsingMode::DEFAULT;
            // eikon: cvc5 reads parsing-mode, which is expert; only
            // strict-parsing sets it, to strict.
            if solver.getOption("strict-parsing") == "true" {
                parsingMode = ParsingMode::STRICT;
            }
            Smt2Parser::new(solver, sm, Some(parsingMode), Some(isSygus))
        } else {
            Unhandled!("unable to detect input file format, try --lang");
        };
        parser
    }
}
