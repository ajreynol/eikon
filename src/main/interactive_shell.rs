//! Port of src/main/interactive_shell.{h,cpp}.
//!
//! Interactive shell for cvc5.
//!
//! This file is the implementation for the cvc5 interactive shell.
//! The shell supports the editline library.
//!
//! eikon: the safe build has no editline (`USE_EDITLINE` is off), so what
//! only editline reaches is left out: `d_usingEditline`, which is always
//! false, the history (`d_historyFilename`, `s_historyLimit` and the
//! destructor, which writes it), the command completion
//! (`commandCompletion`, `commandGenerator`, `smt2_commands` and
//! `s_declarations`) and the branches that read a line with `readline`.
//! `getParser`, which nothing calls, and the branch for an interrupted
//! command, which no command is (docs/cvc5-changes.md, "Code that nothing
//! reaches"), are left out too. The shell reads `std::cin`, the only input
//! stream that safe mode gives the driver (src/options/managed_streams.rs).
//! cvc5 declares the class in `cvc5::internal`; here it is in the
//! executable's crate with the rest of src/main. The `Trace("interactive")`
//! statements are not ported (eikon is not a tracing build).

use std::cell::RefCell;
use std::rc::Rc;

use eikon::base::exception::{Exception, catch, rethrow};
use eikon::base::istream::{istream, stdinstream};
use eikon::base::ostream::{endl, ostream, stdstream};
use eikon::include::cvc5::cvc5::Solver;
use eikon::include::cvc5::cvc5_types::modes;
use eikon::{Assert, stream, throw};
use eikon_parser::commands::QuitCommand;
use eikon_parser::sym_manager::SymManager;
use eikon_parser::{Command, InputParser, ParserEndOfFileException, ParserException};

use crate::command_executor::CommandExecutor;

pub struct InteractiveShell<'e, 'a> {
    d_cexec: &'e CommandExecutor<'a>,
    d_solver: &'a Solver,
    d_symman: Rc<SymManager>,
    d_in: Rc<RefCell<stdinstream>>,
    d_out: Rc<RefCell<stdstream>>,
    d_parser: InputParser<'a>,
    /// Only true if we are actually asking the user for input
    d_isInteractive: bool,
    d_quit: bool,
}

impl<'e, 'a> InteractiveShell<'e, 'a> {
    const INPUT_FILENAME: &'static str = "<shell>";

    pub fn new(
        cexec: &'e CommandExecutor<'a>,
        r#in: Rc<RefCell<stdinstream>>,
        out: Rc<RefCell<stdstream>>,
        isInteractive: Option<bool>,
    ) -> InteractiveShell<'e, 'a> {
        let d_solver = cexec.getSolver();
        // Create parser with bogus input.
        let d_parser = InputParser::new(d_solver, Some(cexec.getSymbolManager()));
        let langs = d_solver.getOption("input-language");
        // eikon: `d_lang` is read only here, so it is a local.
        let d_lang = if langs == "LANG_SMTLIB_V2_6" {
            modes::InputLanguage::SMT_LIB_2_6
        } else if langs == "LANG_SYGUS_V2" {
            modes::InputLanguage::SYGUS_2_1
        } else {
            throw!(Exception::new(format!(
                "internal error: unhandled language {langs}"
            )))
        };
        // initialize for incremental string input
        d_parser.setStringInput(d_lang, "", Self::INPUT_FILENAME);
        InteractiveShell {
            d_cexec: cexec,
            d_solver,
            d_symman: cexec.getSymbolManager().toSymManager().clone(),
            d_in: r#in,
            d_out: out,
            d_parser,
            d_isInteractive: isInteractive.unwrap_or(true),
            d_quit: false,
        }
    }

    /// Read a list of commands from the interactive shell. This will read as
    /// many lines as necessary to parse at least one well-formed command,
    /// and execute them.
    pub fn readAndExecCommands(&mut self) -> bool {
        let mut line = String::new();
        // restart:
        'restart: loop {
            /* Don't do anything if the input is closed or if we've seen a
             * QuitCommand. */
            if self.d_in.borrow().eof() || self.d_quit {
                if self.d_isInteractive {
                    stream!(&mut *self.d_out.borrow_mut(), endl);
                }
                return false;
            }

            /* If something's wrong with the input, there's nothing we can do. */
            if !self.d_in.borrow().good() {
                throw!(ParserException::new("Interactive input broken."));
            }

            /* Prompt the user for input. */
            if self.d_isInteractive {
                let mut out = self.d_out.borrow_mut();
                if line.is_empty() {
                    stream!(&mut *out, "cvc5> ");
                } else {
                    stream!(&mut *out, "... > ");
                }
                out.flush();
            }

            /* Read a line */
            line += &self.d_in.borrow_mut().get_streambuf();

            let mut input = String::new();
            loop {
                Assert!(
                    !(self.d_in.borrow().fail() && !self.d_in.borrow().eof())
                        || line.is_empty()
                        || !self.d_isInteractive
                );

                /* Check for failure. */
                if self.d_in.borrow().fail() && !self.d_in.borrow().eof() {
                    /* This should only happen if the input line was empty. */
                    Assert!(line.is_empty() || !self.d_isInteractive);
                    self.d_in.borrow_mut().clear();
                }

                /* Strip trailing whitespace. */
                while line.ends_with([' ', '\t', '\n', '\x0B', '\x0C', '\r']) {
                    line.pop();
                }

                /* If we hit EOF, we're done. */
                if self.d_in.borrow().eof() {
                    input += &line;

                    if input.is_empty() {
                        /* Nothing left to parse. */
                        if self.d_isInteractive {
                            stream!(&mut *self.d_out.borrow_mut(), endl);
                        }
                        return false;
                    }

                    // eikon: cvc5 drops what is left here, which loses the
                    // last line of an input that does not end with a line
                    // break when the shell reads a file or a pipe; eikon
                    // parses it (docs/cvc5-changes.md, "The interactive shell
                    // drops a last line without a line break").
                    if !self.d_isInteractive {
                        break;
                    }

                    /* Some input left to parse, but nothing left to read.
                    Jump out of input loop. */
                    stream!(&mut *self.d_out.borrow_mut(), endl);
                    input.clear();
                    line.clear();
                    self.d_in.borrow_mut().clear();
                    continue 'restart;
                }

                /* Extract the newline delimiter from the stream too */
                let c = self.d_in.borrow_mut().get();
                Assert!(c == '\n' as i32);

                input += &line;

                /* If the last char was a backslash, continue on the next line. */
                if !line.is_empty() && input.ends_with('\\') {
                    input.pop();
                    input.push('\n');
                    if self.d_isInteractive {
                        let mut out = self.d_out.borrow_mut();
                        stream!(&mut *out, "... > ");
                        out.flush();
                    }

                    /* Read a line */
                    line = self.d_in.borrow_mut().get_streambuf();
                } else {
                    /* No continuation, we're done. */
                    break;
                }
            }

            // set new string input, without a new parser
            self.d_parser
                .setStringInputInternal(&input, Self::INPUT_FILENAME);

            /* There may be more than one command in the input. Build up a
            sequence. */
            let mut cmdSeq: Vec<Command> = Vec::new();
            // remember the scope level of the symbol manager, in case we hit an end of
            // line (when catching ParserEndOfFileException).
            let mut lastScopeLevel = self.d_symman.scopeLevel();

            let r = catch(|| {
                loop {
                    let cmdp = self.d_parser.nextCommand();
                    if cmdp.isNull() {
                        break;
                    }
                    let cmd = cmdp.d_cmd.clone().unwrap();
                    // execute the command immediately
                    self.d_cexec.doCommand(&cmdp);
                    cmdSeq.push(cmdp);
                    if cmd.dynamic_cast::<QuitCommand>().is_some() {
                        self.d_quit = true;
                        break;
                    }
                    lastScopeLevel = self.d_symman.scopeLevel();
                }
            });
            match r {
                Ok(()) => {}
                Err(e) if e.is::<ParserEndOfFileException>() => {
                    // pop back to the scope we were at prior to reading the last command
                    while self.d_symman.scopeLevel() > lastScopeLevel {
                        self.d_symman.popScope();
                    }
                    line += "\n";
                    continue 'restart;
                }
                Err(pe) if pe.is::<ParserException>() => {
                    let mut out = self.d_out.borrow_mut();
                    if self.d_solver.getOption("output-language") == "LANG_SMTLIB_V2_6" {
                        stream!(&mut *out, "(error \"", pe.toString(), "\")", endl);
                    } else {
                        stream!(&mut *out, pe.toString(), endl);
                    }
                    // if not interactive, we quit when we encounter a parse error
                    if !self.d_isInteractive {
                        self.d_quit = true;
                        return false;
                    }
                    // We can't really clear out the sequence and abort the current line,
                    // because the parse error might be for the second command on the
                    // line.  The first ones haven't yet been executed by the SolverEngine,
                    // but the parser state has already made the variables and the mappings
                    // in the symbol table.  So unfortunately, either we exit cvc5 entirely,
                    // or we commit to the current line up to the command with the parse
                    // error.
                    //
                    // FIXME: does that mean e.g. that a pushed LET scope might not yet have
                    // been popped?!
                    //
                    // delete cmd_seq;
                    // cmd_seq = new CommandSequence();
                }
                Err(e) => rethrow(e),
            }

            return true;
        }
    }
}
