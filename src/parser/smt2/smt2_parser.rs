//! Port of src/parser/smt2/smt2_parser.{h,cpp}.
//!
//! The smt2 parser.
//!
//! eikon: the lexer, the state and the term parser, which other members
//! point to, are held in `Rc`s; the state points back to the parser, so a
//! parser is made with `Rc::new_cyclic` (docs/porting.md, "Mutual
//! references").

use std::rc::{Rc, Weak};

use eikon::include::cvc5::cvc5::{Solver, Term};

use crate::commands::Cmd;
use crate::lexer::Lexer;
use crate::parser::{Parser, Parser_data, Parser_parseError, Parser_unexpectedEOF, Parser_warning};
use crate::parser_state::{ParserStateCallback, ParsingMode};
use crate::smt2::smt2_cmd_parser::Smt2CmdParser;
use crate::smt2::smt2_lexer::Smt2Lexer;
use crate::smt2::smt2_state::Smt2State;
use crate::smt2::smt2_term_parser::Smt2TermParser;
use crate::sym_manager::SymManager;
use crate::tokens::Token;

/// smt2 parser. It maintains a lexer, a state, a term parser and a
/// command parser. The latter two are used for parsing terms and commands. The
/// command parser depends on the term parser.
pub struct Smt2Parser<'a> {
    base: Parser_data<'a>,
    /// The lexer
    d_slex: Rc<Smt2Lexer>,
    /// The state
    d_state: Rc<Smt2State<'a>>,
    /// Term parser
    d_termParser: Rc<Smt2TermParser<'a>>,
    /// Command parser
    d_cmdParser: Smt2CmdParser<'a>,
}

impl<'a> Smt2Parser<'a> {
    pub fn new(
        solver: &'a Solver,
        sm: &Rc<SymManager>,
        parsingMode: Option<ParsingMode>,
        isSygus: Option<bool>,
    ) -> Rc<Smt2Parser<'a>> {
        let parsingMode = parsingMode.unwrap_or(ParsingMode::DEFAULT);
        let isSygus = isSygus.unwrap_or(false);
        let this = Rc::new_cyclic(|this: &Weak<Smt2Parser<'a>>| {
            let psc: Weak<dyn ParserStateCallback + 'a> = this.clone();
            let d_slex = Rc::new(Smt2Lexer::new(parsingMode == ParsingMode::STRICT, isSygus));
            let d_state = Rc::new(Smt2State::new(
                psc,
                solver,
                sm,
                Some(parsingMode),
                Some(isSygus),
            ));
            let d_termParser = Rc::new(Smt2TermParser::new(&d_slex, &d_state));
            let d_cmdParser = Smt2CmdParser::new(&d_slex, &d_state, &d_termParser);
            Smt2Parser {
                base: Parser_data::new(solver, sm),
                d_slex,
                d_state,
                d_termParser,
                d_cmdParser,
            }
        });
        let lex: Rc<dyn Lexer> = this.d_slex.clone();
        *this.base.d_lex.borrow_mut() = Some(Rc::downgrade(&lex));
        this
    }
}

impl<'a> ParserStateCallback for Smt2Parser<'a> {
    fn warning(&self, msg: &str) {
        Parser_warning(self, msg)
    }
    fn parseError(&self, msg: &str) -> ! {
        Parser_parseError(self, msg)
    }
    fn unexpectedEOF(&self, msg: &str) -> ! {
        Parser_unexpectedEOF(self, msg)
    }
}

impl<'a> Parser<'a> for Smt2Parser<'a> {
    fn Parser_data(&self) -> &Parser_data<'a> {
        &self.base
    }

    /// Set the logic
    fn setLogic(&self, logic: &str) {
        self.d_state.setLogic(logic);
    }

    /// Parse and return the next command. Will initialize the logic to "ALL"
    /// or the forced logic if no logic is set prior to this point and a command
    /// is read that requires initializing the logic.
    fn parseNextCommand(&self) -> Option<Box<dyn Cmd>> {
        self.d_cmdParser.parseNextCommand()
    }

    /// Parse and return the next term. Requires setting the logic
    /// beforehand.
    fn parseNextTerm(&self) -> Term {
        // check for EOF here and return null if so
        let tok = self.d_slex.peekToken();
        if tok == Token::EOF_TOK {
            return Term::default();
        }
        // check that the logic has been set
        self.d_state.checkThatLogicIsSet();
        // Parse the term.
        self.d_termParser.parseTerm()
    }
}
