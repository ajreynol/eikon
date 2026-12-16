//! Port of src/main/driver_unified.cpp.
//!
//! Driver for cvc5 executable (cvc5).
//!
//! eikon: `runCvc5` takes the arguments as a slice, the program's name
//! first, and is lent the solver and the place of the command executor by
//! `main` (main.rs). Left out: `signal_handlers::install` and `cleanup`
//! (signal_handlers.rs); the expert options `show-trace-tags` and
//! `segv-spin`, which safe mode refuses; `CVC5_COMPETITION_MODE`, and the
//! muzzled build (`Configuration::isMuzzledBuild()`), which the safe build
//! is not. `_exit` is `std::process::exit`, which runs no destructors either.

use std::cell::RefCell;
use std::io::IsTerminal;

use eikon::base::configuration::Configuration;
use eikon::base::exception::Exception;
use eikon::base::istream::cin;
use eikon::include::cvc5::cvc5::Solver;
use eikon::include::cvc5::cvc5_types::modes;
use eikon::{stream, throw};
use eikon_parser::InputParser;

use crate::command_executor::CommandExecutor;
use crate::interactive_shell::InteractiveShell;
use crate::options::{parse, printUsage, printUsageCategories};
use crate::portfolio_driver::PortfolioDriver;
use crate::time_limit::install_time_limit;

/// Actual cvc5 driver functions
///
/// eikon: `pExecutor` is `main`'s (main.rs).
pub fn runCvc5<'a>(
    argv: &[String],
    solver: &'a Solver,
    pExecutor: &RefCell<Option<CommandExecutor<'a>>>,
) -> i32 {
    // Just the basename component of argv[0]
    let mut progName = String::new();

    // Create the command executor to execute the parsed commands
    *pExecutor.borrow_mut() = Some(CommandExecutor::new(solver));
    let pExecutorRef = pExecutor.borrow();
    let executor = pExecutorRef.as_ref().unwrap();
    let dopts = solver.getDriverOptions();

    // Parse the options
    let mut filenames = parse(solver, argv, &mut progName);
    if solver.getOptionInfo("help").boolValue() {
        printUsage(&progName, &mut *dopts.out().borrow_mut(), None);
        std::process::exit(1);
    } else if solver.getOptionInfo("help-regular").boolValue() {
        printUsage(&progName, &mut *dopts.out().borrow_mut(), Some(true));
        std::process::exit(1);
    } else if solver.getOptionInfo("help-option-categories").boolValue() {
        printUsageCategories(solver, &mut *dopts.out().borrow_mut());
        std::process::exit(1);
    }
    for name in ["show-config", "copyright", "version"] {
        if solver.getOptionInfo(name).boolValue() {
            std::process::exit(0);
        }
    }

    let _limit = install_time_limit(solver.getOptionInfo("tlimit").uintValue());

    // We only accept one input file
    if filenames.len() > 1 {
        throw!(Exception::new("Too many input files specified."));
    }

    // If no file supplied we will read from standard input
    let inputFromStdin = filenames.is_empty() || filenames[0] == "-";

    // If we're reading from stdin, use interactive mode if we are a TTY.
    if !solver.getOptionInfo("interactive").setByUser {
        executor.setOptionInternal(
            "interactive",
            if inputFromStdin && std::io::stdin().is_terminal() {
                "true"
            } else {
                "false"
            },
        );
    }

    // Auto-detect input language by filename extension
    let mut filenameStr = String::from("<stdin>");
    if !inputFromStdin {
        filenameStr = filenames.swap_remove(0);
    }
    let filename = filenameStr.as_str();
    if solver.getOption("input-language") == "LANG_AUTO" {
        if inputFromStdin {
            // We can't do any fancy detection on stdin
            executor.setOptionInternal("input-language", "smt2");
        } else if filename.ends_with(".smt2") {
            executor.setOptionInternal("input-language", "smt2");
        } else if filename.ends_with(".sy") || filename.ends_with(".sl") {
            // version 2 sygus is the default
            executor.setOptionInternal("input-language", "sygus2");
        }
    }
    let ilang = if solver.getOption("input-language") == "LANG_SYGUS_V2" {
        // Enable the sygus API. We set this here instead of in set defaults
        // to simplify checking at the API level. In particular, the sygus
        // option is the authority on whether sygus commands are currently
        // allowed in the API.
        executor.setOptionInternal("sygus", "true");
        modes::InputLanguage::SYGUS_2_1
    } else {
        modes::InputLanguage::SMT_LIB_2_6
    };

    if solver.getOption("output-language") == "LANG_AUTO" {
        executor.setOptionInternal("output-language", &solver.getOption("input-language"));
    }

    let mut returnValue = 0;
    {
        solver.setInfo("filename", &filenameStr);

        // Parse and execute commands until we are done
        if solver.getOptionInfo("interactive").boolValue() && inputFromStdin {
            // We use the interactive shell when piping from stdin, even some cases
            // where the input stream is not a TTY. We do this to avoid memory issues
            // involving tokens that span multiple lines.
            // We compute whether the interactive shell is actually interactive
            // (via isatty). If we are not interactive, we disable certain output
            // information, e.g. for querying the user.
            let isInteractive = std::io::stdin().is_terminal();
            // set incremental if we are in interactive mode
            if !solver.getOptionInfo("incremental").setByUser {
                executor
                    .setOptionInternal("incremental", if isInteractive { "true" } else { "false" });
            }
            // now store options as original
            executor.storeOptionsAsOriginal();
            let mut shell =
                InteractiveShell::new(executor, dopts.r#in(), dopts.out(), Some(isInteractive));

            if isInteractive {
                let out = solver.getDriverOptions().out();
                stream!(&mut *out.borrow_mut(), Configuration::aboutAndCopyright());
            }

            loop {
                // read and execute all available commands
                if !shell.readAndExecCommands() {
                    break;
                }
            }
        } else {
            if !solver.getOptionInfo("incremental").setByUser {
                executor.setOptionInternal("incremental", "false");
            }
            // we don't need to check that terms passed to API methods are well
            // formed, since this should be an invariant of the parser
            // eikon: cvc5 sets the option wf-checking with setOptionInternal
            // unless the user set it; in eikon it is an internal setting,
            // which the user cannot set.
            solver
                .slv()
                .getOptions()
                .borrow_mut()
                .write_expr()
                .wellFormedChecking = false;
            // now store options as original
            executor.storeOptionsAsOriginal();

            let parser = InputParser::new(executor.getSolver(), Some(executor.getSymbolManager()));
            if inputFromStdin {
                parser.setStreamInput(ilang, cin(), filename);
            } else {
                parser.setFileInput(ilang, filename);
            }

            let driver = PortfolioDriver::new(&parser);
            returnValue = if driver.solve(executor) { 0 } else { 1 };
        }

        executor.flushOutputStreams();

        #[cfg(feature = "debug")]
        {
            let info = solver.getOptionInfo("early-exit");
            if info.boolValue() && info.setByUser {
                std::process::exit(returnValue);
            }
        }
        #[cfg(not(feature = "debug"))]
        {
            if solver.getOptionInfo("early-exit").boolValue() {
                std::process::exit(returnValue);
            }
        }
    }

    drop(pExecutorRef);
    *pExecutor.borrow_mut() = None;

    returnValue
}
