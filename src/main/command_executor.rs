//! Port of src/main/command_executor.{h,cpp}.
//!
//! An additional layer between commands and invoking them.
//!
//! eikon: `CommandExecutor` borrows the solver that `main` owns, where cvc5
//! holds a reference to `main`'s `std::unique_ptr`, and owns its symbol
//! manager. Its methods take `&self`, as the interactive shell and the
//! driver hold it while it runs commands, so the result and the cached
//! option are in cells. Its virtual methods are plain methods, as nothing
//! derives from it. Left out: `getResult` and the member `d_result` it
//! reads, which nothing calls, and `reset`, which only the portfolio and
//! the branches for an interrupted command call (portfolio_driver.rs;
//! docs/cvc5-changes.md, "Code that nothing reaches"); `setNoLimitCPU`, which only the expert option
//! `force-no-limit-cpu-while-dump` reaches, and the expert option
//! `dump-instantiations-debug`, which safe mode refuses;
//! `printStatisticsSafe`, which only the signal handlers call
//! (signal_handlers.rs); and the `Trace("cmd-exec")` statement (eikon is
//! not a tracing build).

use std::cell::Cell;

use eikon::base::ostream::{endl, ostream};
use eikon::include::cvc5::cvc5::{Result, Solver};
use eikon::include::cvc5::cvc5_types::UnknownExplanation;
use eikon::stream;
use eikon_parser::commands::{
    CheckSatAssumingCommand, CheckSatCommand, Cmd, DatatypeDeclarationCommand,
    DeclarationDefinitionCommand, DefineFunctionRecCommand, GetDifficultyCommand,
    GetInstantiationsCommand, GetModelCommand, GetProofCommand, GetUnsatCoreCommand,
    GetUnsatCoreLemmasCommand, ResetAssertionsCommand, ResetCommand, SetBenchmarkLogicCommand,
};
use eikon_parser::sym_manager::SymManager;
use eikon_parser::{Command, SymbolManager};

pub struct CommandExecutor<'a> {
    /// The solver object, which is allocated by this class and is used for
    /// executing most commands (e.g. check-sat).
    d_solver: &'a Solver,
    /// The symbol manager, which is allocated by this class. This manages
    /// all things related to definitions of symbols and their impact on behaviors
    /// for commands (e.g. get-unsat-core, get-model, get-assignment), as well
    /// as tracking expression names. Note the symbol manager is independent from
    /// the parser, which uses this symbol manager given a text input.
    ///
    /// Certain commands (e.g. reset-assertions) have a specific impact on the
    /// symbol manager.
    d_symman: SymbolManager,

    /// Cache option value of parse-only option.
    d_parseOnly: Cell<bool>,
}

impl<'a> CommandExecutor<'a> {
    pub fn new(solver: &'a Solver) -> CommandExecutor<'a> {
        CommandExecutor {
            d_solver: solver,
            d_symman: SymbolManager::new(solver.getTermManager()),
            d_parseOnly: Cell::new(false),
        }
    }

    /// Executes a command. Recursively handles if cmd is a command
    /// sequence.  Eventually uses doCommandSingleton (which can be
    /// overridden by a derived class).
    pub fn doCommand(&self, cmd: &Command) -> bool {
        self.doCommandSingleton(&**cmd.d_cmd.as_ref().unwrap())
    }

    /// Get a pointer to the solver object owned by this CommandExecutor.
    pub fn getSolver(&self) -> &'a Solver {
        self.d_solver
    }

    /// Get a pointer to the symbol manager owned by this CommandExecutor
    pub fn getSymbolManager(&self) -> &SymbolManager {
        &self.d_symman
    }

    /// Store the current options as the original options
    pub fn storeOptionsAsOriginal(&self) {
        self.d_solver
            .d_originalOptions
            .borrow_mut()
            .copyValues(&self.d_solver.slv().getOptions().borrow());
        // cache the value of parse-only, which is set by the command line only
        // and thus will not change in a run.
        self.d_parseOnly
            .set(self.d_solver.getOptionInfo("parse-only").boolValue());
    }

    /// Set option internal. This method should be used to set options on the
    /// underlying solver that do not originate from the user. We do this to
    /// set expert or undocumented options that should not throw an exception
    /// e.g. when using --safe-options.
    /// @param key The option to set
    /// @param value The value to set
    pub fn setOptionInternal(&self, key: &str, value: &str) {
        // set option, marked not from user.
        self.d_solver.slv().setOption(key, value, Some(false));
    }

    /// Prints statistics to an output stream.
    /// Checks whether statistics should be printed according to the options.
    /// Thus, this method can always be called without checking the options.
    pub fn printStatistics(&self, out: &mut dyn ostream) {
        if self.d_solver.getOptionInfo("stats").boolValue() {
            let internal = self.d_solver.getOptionInfo("stats-internal").boolValue();
            let all = self.d_solver.getOptionInfo("stats-all").boolValue();
            {
                let stats = self.d_solver.getStatistics();
                let mut it = stats.begin(Some(internal), Some(all));
                while it != stats.end() {
                    let (name, stat) = it.star();
                    stream!(out, name, " = ", stat, endl);
                    it.inc();
                }
            }
            {
                let stats = self.d_solver.getTermManager().getStatistics();
                let mut it = stats.begin(Some(internal), Some(all));
                while it != stats.end() {
                    let (name, stat) = it.star();
                    stream!(out, name, " = ", stat, endl);
                    it.inc();
                }
            }
        }
    }

    pub fn flushOutputStreams(&self) {
        self.printStatistics(&mut *self.d_solver.getDriverOptions().err().borrow_mut());

        // make sure out and err streams are flushed too
        self.d_solver.getDriverOptions().out().borrow_mut().flush();
        self.d_solver.getDriverOptions().err().borrow_mut().flush();
    }

    /// Executes treating cmd as a singleton
    fn doCommandSingleton(&self, cmd: &(dyn Cmd + 'static)) -> bool {
        let mut status = self.solverInvoke(self.d_solver, self.d_symman.toSymManager(), cmd);

        let mut res = Result::default();
        let mut hasResult = false;
        if let Some(cs) = cmd.dynamic_cast::<CheckSatCommand>() {
            res = cs.getResult();
            hasResult = true;
        }
        if let Some(csa) = cmd.dynamic_cast::<CheckSatAssumingCommand>() {
            res = csa.getResult();
            hasResult = true;
        }

        // if we didnt set a result, return the status
        if !hasResult {
            return status;
        }

        // dump the model/proof/unsat core if option is set
        if status {
            let isResultUnsat = res.isUnsat();
            let isResultSat = res.isSat();
            let mut getterCommands: Vec<Box<dyn Cmd>> = Vec::new();
            if self.d_solver.getOptionInfo("dump-models").boolValue()
                && (isResultSat
                    || (res.isUnknown()
                        && res.getUnknownExplanation() == UnknownExplanation::INCOMPLETE))
            {
                getterCommands.push(Box::new(GetModelCommand::new()));
            }
            if self.d_solver.getOptionInfo("dump-proofs").boolValue() && isResultUnsat {
                getterCommands.push(Box::new(GetProofCommand::new(None)));
            }

            if self
                .d_solver
                .getOptionInfo("dump-instantiations")
                .boolValue()
                && GetInstantiationsCommand::isEnabled(self.d_solver, &res)
            {
                getterCommands.push(Box::new(GetInstantiationsCommand::new()));
            }

            if self.d_solver.getOptionInfo("dump-unsat-cores").boolValue() && isResultUnsat {
                getterCommands.push(Box::new(GetUnsatCoreCommand::new()));
            }

            if self
                .d_solver
                .getOptionInfo("dump-unsat-cores-lemmas")
                .boolValue()
                && isResultUnsat
            {
                getterCommands.push(Box::new(GetUnsatCoreLemmasCommand::new()));
            }

            if self.d_solver.getOptionInfo("dump-difficulty").boolValue()
                && (isResultUnsat || isResultSat || res.isUnknown())
            {
                getterCommands.push(Box::new(GetDifficultyCommand::new()));
            }

            for getterCommand in &getterCommands {
                status = self.doCommandSingleton(&**getterCommand);
                if !status {
                    break;
                }
            }
        }
        status
    }

    fn solverInvoke(&self, solver: &Solver, sm: &SymManager, cmd: &(dyn Cmd + 'static)) -> bool {
        // print output for -o raw-benchmark
        if solver.isOutputOn("raw-benchmark") {
            let out = solver.getOutput("raw-benchmark");
            stream!(&mut *out.borrow_mut(), cmd.toString(), endl);
        }

        // In parse-only mode, we do not invoke any of the commands except define-*
        // declare-*, set-logic, reset and reset-assertions commands. We invoke
        // define-* and declare-* commands because they add function names to the
        // symbol table, and reset and reset-assertions commands because they remove
        // them.
        if self.d_parseOnly.get()
            && cmd.dynamic_cast::<SetBenchmarkLogicCommand>().is_none()
            && cmd.dynamic_cast::<ResetCommand>().is_none()
            && cmd.dynamic_cast::<ResetAssertionsCommand>().is_none()
            && cmd.dynamic_cast::<DeclarationDefinitionCommand>().is_none()
            && cmd.dynamic_cast::<DatatypeDeclarationCommand>().is_none()
            && cmd.dynamic_cast::<DefineFunctionRecCommand>().is_none()
        {
            return true;
        }

        cmd.invokeAndPrintResult(solver, sm);
        !cmd.fail()
    }
}
