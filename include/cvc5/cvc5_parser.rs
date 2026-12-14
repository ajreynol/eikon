//! Port of include/cvc5/cvc5_parser.h.
//!
//! The interface for parsing an input with a parser.
//!
//! eikon: this header is part of the parser's package (src/parser/), which
//! mounts it as `eikon_parser::include::cvc5::cvc5_parser`; what it
//! declares is defined in src/api/cpp/cvc5_parser.rs. The members that the
//! classes' friends read are `pub(crate)`; the friends in the driver
//! (`main::CommandExecutor`, `main::ExecutionContext`,
//! `internal::InteractiveShell`) are in another package, which waits for
//! the driver's port. The input parser borrows its solver (`'a`) and shares
//! its symbol manager, which a `SymbolManager` holds in an `Rc` as cvc5
//! holds it in a `std::shared_ptr`: cvc5's `d_allocSm` and `d_sm` are one
//! member, a copy of the given symbol manager or a new one. A stream input
//! is shared with the caller (src/base/istream.rs).

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use eikon::base::ostream::stringstream;
use eikon::include::cvc5::cvc5::{CVC5ApiException, Solver};
use eikon::include::cvc5::cvc5_types::modes;

use crate::commands::Cmd;
use crate::parser::Parser;
use crate::sym_manager::SymManager;

/// Symbol manager. Internally, this class manages a symbol table and other
/// meta-information pertaining to SMT2 file inputs (e.g. named assertions,
/// declared functions, etc.).
///
/// A symbol manager can be modified by invoking commands, see Command::invoke.
///
/// A symbol manager can be provided when constructing an InputParser, in which
/// case that InputParser has symbols of this symbol manager preloaded.
///
/// The symbol manager's interface is otherwise not publicly available.
///
/// eikon: a copy shares the implementation, as a copy of cvc5's
/// `std::shared_ptr` does.
#[derive(Clone)]
pub struct SymbolManager {
    /// The implementation of the symbol manager
    pub(crate) d_sm: Rc<SymManager>,
}

/// Encapsulation of a command.
///
/// Commands are constructed by the input parser and can be invoked on
/// the solver and symbol manager.
#[derive(Clone, Default)]
pub struct Command {
    /// The implementation of the symbol manager
    /// eikon: `pub` for its friends `main::CommandExecutor` and
    /// `InteractiveShell`, in another package.
    #[doc(hidden)]
    pub d_cmd: Option<Rc<dyn Cmd>>,
}

/// This class is the main interface for retrieving commands and expressions
/// from an input using a parser.
///
/// After construction, it is expected that an input is first configured via,
/// e.g., `InputParser::setFileInput()`, `InputParser::setStreamInput()`,
/// `InputParser::setStringInput()` or
/// `InputParser::setIncrementalStringInput()` and
/// `InputParser::appendIncrementalStringInput()`.
/// Then, functions `InputParser::nextCommand()` and
/// `InputParser::nextExpression()` can be invoked to parse the input.
///
/// The input parser interacts with a symbol manager, which determines which
/// symbols are defined in the current context, based on the background logic
/// and user-defined symbols. If no symbol manager is provided, then the
/// input parser will construct (an initially empty) one.
///
/// If provided, the symbol manager must have a logic that is compatible
/// with the provided solver. That is, if both the solver and symbol
/// manager have their logics set (`SymbolManager::isLogicSet()` and
/// `Solver::isLogicSet()`), then their logics must be the same.
///
/// Upon setting an input source, if either the solver (resp. symbol manager)
/// has its logic set, then the symbol manager (resp. solver) is set to use that
/// logic, if its logic is not already set.
pub struct InputParser<'a> {
    /// Solver
    pub(crate) d_solver: &'a Solver,
    /// Symbol manager
    pub(crate) d_sm: SymbolManager,
    /// A stringstream, for incremental string inputs
    pub(crate) d_istringStream: Rc<RefCell<stringstream>>,
    /// Are we initialized to use the above string stream?
    pub(crate) d_usingIStringStream: Cell<bool>,
    /// The last language argument passed to setIncrementalStringInput().
    pub(crate) d_istringLang: Cell<modes::InputLanguage>,
    /// The last name argument passed to setIncrementalStringInput().
    pub(crate) d_istringName: RefCell<String>,
    /// The parser
    pub(crate) d_parser: RefCell<Option<Rc<dyn Parser<'a> + 'a>>>,
}

/// Base class for all Parser exceptions.
/// If thrown, API objects can still be used
#[derive(Clone, Debug)]
pub struct ParserException {
    pub(crate) base: CVC5ApiException,
    /// The file name of the parsing error.
    pub(crate) d_filename: String,
    /// The line number of the parsing error.
    pub(crate) d_line: u64,
    /// The column number of the parsing error.
    pub(crate) d_column: u64,
}

/// An end of file exception.
/// If thrown, API objects can still be used
#[derive(Clone, Debug)]
pub struct ParserEndOfFileException {
    pub(crate) base: ParserException,
}
