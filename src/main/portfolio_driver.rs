//! Port of src/main/portfolio_driver.{h,cpp}.
//!
//! The driver for the portfolio mode, which runs several configurations of
//! the solver in parallel processes.
//!
//! eikon: the portfolio runs only with the expert option `use-portfolio`,
//! which safe mode refuses, so `PortfolioDriver::solve` always runs the
//! commands one after the other, `ctx.solveContinuous(d_parser, false)`
//! (docs/porting.md, "Safe mode decides the scope"). What only the
//! portfolio reaches is left out: `PortfolioConfig`, `PortfolioStrategy`,
//! the process pool, the strategies (`getStrategy` and the rest), and of
//! `ExecutionContext` the arguments `stopAtSetLogic` and `stopAtCheckSat`,
//! the members they set (`d_hasReadCheckSat`, `d_logic`) and the members and
//! methods that run solved commands again (`d_sorts`, `d_terms`,
//! `d_named_terms`, `continueAfterSolving`, `storeDeclarationsAndNamedTerms`,
//! `runCheckSatCommand`, `runResetCommand`, `parseCommands`,
//! `solveCommands`), and `solver()`, which only they and that branch read.
//! The branch for an interrupted command is left out too:
//! no command is ever interrupted (docs/cvc5-changes.md, "Code that nothing
//! reaches").

use eikon_parser::InputParser;
use eikon_parser::commands::QuitCommand;

use crate::command_executor::CommandExecutor;

/// Holds the command executor and provides a few convenience methods for parsing
/// and executing commands with the executor.
pub struct ExecutionContext<'e, 'a> {
    /// The command executor used for solving
    pub d_executor: &'e CommandExecutor<'a>,
}

impl<'e, 'a> ExecutionContext<'e, 'a> {
    pub fn new(executor: &'e CommandExecutor<'a>) -> ExecutionContext<'e, 'a> {
        ExecutionContext {
            d_executor: executor,
        }
    }

    /// Read commands from the parser and continuously execute them. All
    /// commands are executed until a quit command is found or the whole
    /// input has been parsed.
    /// Returns true if the commands have been executed without being interrupted.
    pub fn solveContinuous(&self, parser: &InputParser<'_>) -> bool {
        let mut status = true;
        while status {
            let cmd = parser.nextCommand();
            if cmd.isNull() {
                break;
            }
            let cc = cmd.d_cmd.as_ref().unwrap();
            status = self.d_executor.doCommand(&cmd);
            if cc.dynamic_cast::<QuitCommand>().is_some() {
                break;
            }
        }
        status
    }
}

pub struct PortfolioDriver<'p, 'a> {
    /// The parser we use to get the commands
    d_parser: &'p InputParser<'a>,
}

impl<'p, 'a> PortfolioDriver<'p, 'a> {
    pub fn new(parser: &'p InputParser<'a>) -> PortfolioDriver<'p, 'a> {
        PortfolioDriver { d_parser: parser }
    }

    /// Solve the input obtained from the parser using the given executor.
    /// Returns true if the input was executed without being interrupted.
    pub fn solve(&self, executor: &CommandExecutor<'_>) -> bool {
        let ctx = ExecutionContext::new(executor);
        ctx.solveContinuous(self.d_parser)
    }
}
