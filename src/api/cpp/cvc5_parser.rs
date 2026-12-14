//! Port of src/api/cpp/cvc5_parser.cpp.
//!
//! The parser API.
//!
//! eikon: this file is part of the parser's package (src/parser/), which
//! mounts it as `eikon_parser::api::cpp::cvc5_parser`, as cvc5 builds it
//! into the parser's library. It defines what include/cvc5/cvc5_parser.rs
//! declares. The `Trace` statements are not ported (docs/porting.md, "Not
//! built").

use std::any::{Any, TypeId};
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::fmt;
use std::rc::Rc;

use eikon::base::exception::ExceptionClass;
use eikon::base::istream::istream;
use eikon::base::ostream::{ostream, stringstream};
use eikon::include::cvc5::cvc5::{CVC5ApiException, Solver, Sort, Term, TermManager};
use eikon::include::cvc5::cvc5_types::modes;
use eikon::theory::logic_info::LogicInfo;
use eikon::{CVC5_API_TRY_CATCH, throw};

use crate::commands::Cmd;
use crate::include::cvc5::cvc5_parser::{
    Command, InputParser, ParserEndOfFileException, ParserException, SymbolManager,
};
use crate::parser::Parser;
use crate::sym_manager::SymManager;

/// The base check macro.
/// Throws a CVC5ApiException if 'cond' is false.
///
/// eikon: the message's items are arguments (docs/porting.md, "The API's
/// objects").
macro_rules! CVC5_PARSER_API_CHECK {
    ($cond:expr, $($msg:expr),+ $(,)?) => {
        if !($cond) {
            let mut s = CVC5ParserApiExceptionStream::new();
            eikon::stream!(s.ostream() $(, $msg)+);
            s.throw();
        }
    };
}

#[derive(Default)]
struct CVC5ParserApiExceptionStream {
    d_stream: stringstream,
}

impl CVC5ParserApiExceptionStream {
    fn new() -> Self {
        Self::default()
    }

    fn ostream(&mut self) -> &mut dyn ostream {
        &mut self.d_stream
    }

    /// The destructor, which throws what was written (when no exception is
    /// on its way already, which in eikon is always the case where it is
    /// called).
    fn throw(self) -> ! {
        throw!(CVC5ApiException::new(self.d_stream.str()))
    }
}

/* -------------------------------------------------------------------------- */
/* SymbolManager                                                              */
/* -------------------------------------------------------------------------- */

impl SymbolManager {
    /// Constructor.
    /// @param tm The associated term manager instance.
    pub fn new(tm: &TermManager) -> SymbolManager {
        SymbolManager {
            d_sm: Rc::new(SymManager::new(tm)),
        }
    }

    /// Determine if the logic of this symbol manager has been set.
    /// @return True if the logic has been set.
    pub fn isLogicSet(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            //////// all checks before this line
            self.d_sm.isLogicSet()
        })
    }

    /// Get the logic configured for this symbol manager.
    /// @note Asserts isLogicSet().
    /// @return The configured logic.
    pub fn getLogic(&self) -> String {
        CVC5_API_TRY_CATCH!({
            CVC5_PARSER_API_CHECK!(
                self.d_sm.isLogicSet(),
                "invalid call to 'getLogic', logic has not yet been set"
            );
            //////// all checks before this line
            self.d_sm.getLogic()
        })
    }

    /// Get the list of sorts that have been declared via `declare-sort` commands.
    /// These are the sorts that are printed as part of a response to a
    /// `get-model` command.
    ///
    /// @return The declared sorts.
    pub fn getDeclaredSorts(&self) -> Vec<Sort> {
        CVC5_API_TRY_CATCH!({
            //////// all checks before this line
            self.d_sm.getDeclaredSorts()
        })
    }

    /// Get the list of terms that have been declared via `declare-fun` and
    /// `declare-const`. These are the terms that are printed in response to a
    /// `get-model` command.
    ///
    /// @return The declared terms.
    pub fn getDeclaredTerms(&self) -> Vec<Term> {
        CVC5_API_TRY_CATCH!({
            //////// all checks before this line
            self.d_sm.getDeclaredTerms()
        })
    }

    /// Get a mapping from terms to names that have been given to them via the
    /// :named attribute.
    ///
    /// @return A map of the named terms to their names.
    pub fn getNamedTerms(&self) -> BTreeMap<Term, String> {
        CVC5_API_TRY_CATCH!({
            //////// all checks before this line
            self.d_sm.getExpressionNames_map(None)
        })
    }

    /// Get the underlying implementation
    /// eikon: `pub` for its friends `main::CommandExecutor`,
    /// `InteractiveShell` and `main::ExecutionContext`, in another package.
    #[doc(hidden)]
    pub fn toSymManager(&self) -> &Rc<SymManager> {
        &self.d_sm
    }
}

/* -------------------------------------------------------------------------- */
/* Command                                                                    */
/* -------------------------------------------------------------------------- */

impl Command {
    pub fn new() -> Command {
        Command { d_cmd: None }
    }

    /// Constructor.
    /// @param cmd The internal command that is to be wrapped by this command.
    /// @return The Command.
    pub(crate) fn new_cmd(cmd: Option<Rc<dyn Cmd>>) -> Command {
        Command { d_cmd: cmd }
    }

    /// Determine if this command is null.
    /// @return True if this command is null.
    pub fn isNull(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            //////// all checks before this line
            self.d_cmd.is_none()
        })
    }

    /// Invoke the command on the solver and symbol manager sm, prints the result
    /// to output stream out.
    ///
    /// @param solver The solver to invoke the command on.
    /// @param sm The symbol manager to invoke the command on.
    /// @param out The output stream to write the result of the command on.
    pub fn invoke(&self, solver: &Solver, sm: &SymbolManager, out: &mut dyn ostream) {
        CVC5_API_TRY_CATCH!({
            CVC5_PARSER_API_CHECK!(self.d_cmd.is_some(), "Invoking a null command");
            //////// all checks before this line
            self.d_cmd
                .as_ref()
                .unwrap()
                .invoke_out(solver, sm.toSymManager(), out);
        })
    }

    /// Get a string representation of this command.
    /// @return The string representation.
    pub fn toString(&self) -> String {
        CVC5_API_TRY_CATCH!({
            //////// all checks before this line
            match &self.d_cmd {
                None => "null".to_string(),
                Some(cmd) => cmd.toString(),
            }
        })
    }

    /// Get the name for this command, e.g., "assert".
    /// @return The name of this command.
    pub fn getCommandName(&self) -> String {
        CVC5_API_TRY_CATCH!({
            CVC5_PARSER_API_CHECK!(
                self.d_cmd.is_some(),
                "getCommandName called on a null command"
            );
            //////// all checks before this line
            self.d_cmd.as_ref().unwrap().getCommandName()
        })
    }
}

impl fmt::Display for Command {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(&self.toString())
    }
}

/* -------------------------------------------------------------------------- */
/* InputParser                                                                */
/* -------------------------------------------------------------------------- */

impl<'a> InputParser<'a> {
    /// Construct an input parser
    ///
    /// @param solver The solver (e.g. for constructing terms and sorts)
    /// @param sm The symbol manager, which contains a symbol table that maps
    ///           symbols to terms and sorts. Must have a logic that is compatible
    ///           with the solver.
    ///
    /// eikon: with `sm` `None`, the constructor that makes an initially empty
    /// symbol manager.
    pub fn new(solver: &'a Solver, sm: Option<&SymbolManager>) -> InputParser<'a> {
        let d_sm = match sm {
            Some(sm) => sm.clone(),
            None => SymbolManager::new(solver.getTermManager()),
        };
        let this = InputParser {
            d_solver: solver,
            d_sm,
            d_istringStream: Rc::new(RefCell::new(stringstream::new())),
            d_usingIStringStream: Cell::new(false),
            d_istringLang: Cell::new(modes::InputLanguage::SMT_LIB_2_6),
            d_istringName: RefCell::new(String::new()),
            d_parser: RefCell::new(None),
        };
        this.initialize();
        this
    }

    /// Initialize this input parser, called during construction
    fn initialize(&self) {
        let sm = self.d_sm.toSymManager();
        // process the forced logic
        let mut info = self.d_solver.getOptionInfo("force-logic");
        if info.setByUser {
            let tmp = LogicInfo::fromLogicString(&info.stringValue());
            let logic = tmp.getLogicString();
            // set the logic in the solver if not done so already
            if !self.d_solver.isLogicSet() {
                self.d_solver.setLogic(&logic);
            }
            // set the logic in the symbol manager, marking as forced
            sm.setLogic(&logic, Some(true));
        }
        info = self.d_solver.getOptionInfo("global-declarations");
        if info.setByUser {
            sm.setGlobalDeclarations(info.boolValue());
        }
        info = self.d_solver.getOptionInfo("fresh-declarations");
        if info.setByUser {
            sm.setFreshDeclarations(info.boolValue());
        }
        info = self.d_solver.getOptionInfo("term-sort-overload");
        if info.setByUser {
            sm.setTermSortOverload(info.boolValue());
        }
        // notice that we don't create the parser object until the input is set.
    }

    /// Initialize the internal parser, called immediately after d_parser
    /// is constructed.
    fn initializeInternal(&self) {
        // reset to false
        self.d_usingIStringStream.set(false);
        let sm = self.d_sm.toSymManager();
        let slvLogicSet = self.d_solver.isLogicSet();
        let smLogicSet = sm.isLogicSet();
        let mut initParserLogic = false;
        let mut initLogic = String::new();
        if slvLogicSet {
            initParserLogic = true;
            initLogic = self.d_solver.getLogic();
            if smLogicSet {
                // both set, ensure they are the same
                let smLogic = sm.getLogic();
                if initLogic != smLogic {
                    let ss = format!(
                        "Logic mismatch when initializing InputParser.\nThe solver's logic: {initLogic}\nThe symbol manager's logic: {smLogic}\n"
                    );
                    throw!(CVC5ApiException::new(ss));
                }
            } else {
                // ensure the symbol manager's logic is set
                sm.setLogic(&initLogic, None);
            }
        } else if smLogicSet {
            // solver logic not set, symbol manager set
            initParserLogic = true;
            initLogic = sm.getLogic();
            // ensure the solver's logic is set
            self.d_solver.setLogic(&initLogic);
        }
        // If we have already set the logic in the symbol manager or the solver, set
        // it in the parser, which impacts which symbols are created.
        if initParserLogic {
            self.parser().setLogic(&initLogic);
        }
    }

    /// Get the associated solver instance of this input parser.
    /// @return The solver instance.
    pub fn getSolver(&self) -> &'a Solver {
        self.d_solver
    }

    /// Get the associated symbol manager of this input parser.
    /// @return The associated symbol manager.
    pub fn getSymbolManager(&self) -> &SymbolManager {
        &self.d_sm
    }

    /// Parse and return the next command. Will initialize the logic to "ALL"
    /// or the forced logic if no logic is set prior to this point and a command
    /// is read that requires initializing the logic.
    ///
    /// @return The parsed command. This is the null command if no command was
    ///         read.
    pub fn nextCommand(&self) -> Command {
        CVC5_PARSER_API_CHECK!(
            self.d_parser.borrow().is_some(),
            "Input to parser not initialized"
        );
        //////// all checks before this line
        let cmd = self.parser().nextCommand();
        Command::new_cmd(cmd.map(Rc::from))
    }

    /// Parse and return the next term. Requires setting the logic prior
    /// to this point.
    /// @return The parsed term.
    pub fn nextTerm(&self) -> Term {
        CVC5_PARSER_API_CHECK!(
            self.d_parser.borrow().is_some(),
            "Input to parser not initialized"
        );
        //////// all checks before this line
        self.parser().nextTerm()
    }

    /// Configure given file as input.
    /// @param lang     The input language (e.g.,
    ///                 `modes::InputLanguage::SMT_LIB_2_6`).
    /// @param filename The name of the file to configure.
    pub fn setFileInput(&self, lang: modes::InputLanguage, filename: &str) {
        CVC5_API_TRY_CATCH!({
            //////// all checks before this line
            *self.d_parser.borrow_mut() = Some(<dyn Parser<'a>>::mkParser(
                lang,
                self.d_solver,
                self.d_sm.toSymManager(),
            ));
            self.initializeInternal();
            self.parser().setFileInput(filename);
        })
    }

    /// Configure given stream as input.
    /// @param lang  The input language.
    /// @param input The input stream.
    /// @param name  The name of the stream, for use in error messages.
    pub fn setStreamInput(
        &self,
        lang: modes::InputLanguage,
        input: Rc<RefCell<dyn istream>>,
        name: &str,
    ) {
        CVC5_API_TRY_CATCH!({
            //////// all checks before this line
            *self.d_parser.borrow_mut() = Some(<dyn Parser<'a>>::mkParser(
                lang,
                self.d_solver,
                self.d_sm.toSymManager(),
            ));
            self.initializeInternal();
            self.parser().setStreamInput(input, name);
        })
    }

    /// Configure a given concrete input string as the input to this parser.
    /// @param lang  The input language of the input string.
    /// @param input The input string.
    /// @param name  The name to use as input stream name for error messages.
    pub fn setStringInput(&self, lang: modes::InputLanguage, input: &str, name: &str) {
        CVC5_API_TRY_CATCH!({
            //////// all checks before this line
            // initialize the parser
            *self.d_parser.borrow_mut() = Some(<dyn Parser<'a>>::mkParser(
                lang,
                self.d_solver,
                self.d_sm.toSymManager(),
            ));
            self.initializeInternal();
            self.setStringInputInternal(input, name);
        })
    }

    /// Set the input to the given concrete input string, without allocating a new
    /// parser.
    /// eikon: `pub` for its friend `InteractiveShell`, in another package.
    #[doc(hidden)]
    pub fn setStringInputInternal(&self, input: &str, name: &str) {
        self.parser().setStringInput(input, name);
    }

    /// Set the input to incremental string input.
    /// @param lang The input language.
    /// @param name The name of the stream, for use in error messages.
    fn setIncrementalStringInputInternal(&self, lang: modes::InputLanguage, name: &str) {
        // initialize the parser
        *self.d_parser.borrow_mut() = Some(<dyn Parser<'a>>::mkParser(
            lang,
            self.d_solver,
            self.d_sm.toSymManager(),
        ));
        self.initializeInternal();
        {
            let mut ss = self.d_istringStream.borrow_mut();
            ss.str_string("");
            ss.clear();
        }
        self.parser()
            .setStreamInput(self.d_istringStream.clone(), name);
    }

    /// Configure that we will be feeding strings to this parser via
    /// `appendIncrementalStringInput()` below.
    ///
    /// @param lang the input language
    /// @param name the name of the stream, for use in error messages
    pub fn setIncrementalStringInput(&self, lang: modes::InputLanguage, name: &str) {
        CVC5_API_TRY_CATCH!({
            //////// all checks before this line
            self.setIncrementalStringInputInternal(lang, name);
            // remember that we are using d_istringStream
            self.d_usingIStringStream.set(true);
            self.d_istringLang.set(lang);
            *self.d_istringName.borrow_mut() = name.to_string();
        })
    }

    /// Append string to the input being parsed by this parser. Should be
    /// called after calling `setIncrementalStringInput()`.
    /// @param input The input string
    pub fn appendIncrementalStringInput(&self, input: &str) {
        CVC5_API_TRY_CATCH!({
            CVC5_PARSER_API_CHECK!(
                self.d_parser.borrow().is_some(),
                "Input to parser not initialized"
            );
            CVC5_PARSER_API_CHECK!(
                self.d_usingIStringStream.get(),
                "Must call setIncrementalStringInput prior to using ",
                "appendIncrementalStringInput"
            );
            //////// all checks before this line
            // If the parser was done, we have to reinitialize it. See issue #11069.
            if self.parser().done() {
                let name = self.d_istringName.borrow().clone();
                self.setIncrementalStringInputInternal(self.d_istringLang.get(), &name);
            }
            // append it to the input
            use std::fmt::Write;
            let _ = self.d_istringStream.borrow_mut().write_str(input);
        })
    }

    /// Is this parser done reading input?
    /// @return True if parser is done reading input.
    pub fn done(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            //////// all checks before this line
            match self.d_parser.borrow().as_ref() {
                None => true,
                Some(p) => p.done(),
            }
        })
    }

    /// eikon: `d_parser`, shared, so that no borrow is held across a call into
    /// it.
    fn parser(&self) -> Rc<dyn Parser<'a> + 'a> {
        self.d_parser
            .borrow()
            .clone()
            .expect("the input parser has no input")
    }
}

/* -------------------------------------------------------------------------- */
/* ParserException                                                            */
/* -------------------------------------------------------------------------- */

impl Default for ParserException {
    /// Default constructor
    fn default() -> Self {
        ParserException::new("")
    }
}

impl ParserException {
    /// Construct with message from a string.
    /// @param msg The error message.
    pub fn new(msg: impl Into<String>) -> ParserException {
        ParserException {
            base: CVC5ApiException::new(msg),
            d_filename: String::new(),
            d_line: 0,
            d_column: 0,
        }
    }

    /// Construct with message from a string.
    /// @param msg The error message.
    /// @param filename name of the file.
    /// @param line The error line number.
    /// @param column The error column number.
    pub fn new_location(msg: &str, filename: &str, line: u64, column: u64) -> ParserException {
        ParserException {
            base: CVC5ApiException::new(msg),
            d_filename: filename.to_string(),
            d_line: line,
            d_column: column,
        }
    }

    /// @return The file name.
    pub fn getFilename(&self) -> String {
        self.d_filename.clone()
    }

    /// @return The line number of the parsing error.
    pub fn getLine(&self) -> u64 {
        self.d_line
    }

    /// @return The column number of the parsing error.
    pub fn getColumn(&self) -> u64 {
        self.d_column
    }

    pub fn getMessage(&self) -> &String {
        self.base.getMessage()
    }
}

impl ExceptionClass for ParserException {
    fn what(&self) -> &str {
        self.base.what()
    }
    fn upcast(&self, t: TypeId) -> Option<&dyn Any> {
        if t == TypeId::of::<ParserException>() {
            Some(self)
        } else {
            self.base.upcast(t)
        }
    }
    /// Print error to output stream.
    /// @param os The output stream to write the error on.
    fn toStream(&self, os: &mut dyn ostream) -> fmt::Result {
        if self.d_line > 0 {
            write!(
                os,
                "Parse Error: {}:{}.{}: {}",
                self.d_filename,
                self.d_line,
                self.d_column,
                self.getMessage()
            )
        } else {
            write!(os, "Parse Error: {}", self.getMessage())
        }
    }
}

impl Default for ParserEndOfFileException {
    /// default constructor
    fn default() -> Self {
        ParserEndOfFileException {
            base: ParserException::default(),
        }
    }
}

impl ParserEndOfFileException {
    /// Construct with message from a string.
    /// @param msg The error message.
    pub fn new(msg: impl Into<String>) -> ParserEndOfFileException {
        ParserEndOfFileException {
            base: ParserException::new(msg),
        }
    }

    /// Construct with message from a string.
    /// @param msg The error message.
    /// @param filename The name of the file.
    /// @param line The error line number.
    /// @param column The error column number.
    pub fn new_location(
        msg: &str,
        filename: &str,
        line: u64,
        column: u64,
    ) -> ParserEndOfFileException {
        ParserEndOfFileException {
            base: ParserException::new_location(msg, filename, line, column),
        }
    }

    pub fn getMessage(&self) -> &String {
        self.base.getMessage()
    }
}

eikon::exception_class!(ParserEndOfFileException: ParserException, base);
