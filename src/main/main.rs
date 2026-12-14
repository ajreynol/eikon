//! Port of src/main/main.{h,cpp}.
//!
//! cvc5's main() routine is just an exception-safe wrapper around runCvc5.
//!
//! eikon: this file is also the root of the executable's crate, which
//! declares the modules of src/main. main.h declares the globals that
//! driver_unified.cpp and signal_handlers.cpp define, and `runCvc5`:
//! `progPath` is left out, as nothing reads it; `progName` is a local of
//! `runCvc5`, as its only other reader is the SIGSEGV handler, which eikon
//! does not install (signal_handlers.rs); `segvSpin` is left out with the
//! expert option `segv-spin`, which safe mode refuses. `pExecutor` holds the
//! command executor, which borrows the solver that `main` lends, so it is a
//! local of `main` that `runCvc5` is given, not a global. `main` runs on a
//! thread of its own, with a large stack (`STACK_SIZE`), as cvc5's
//! `signal_handlers::install` raises the limit of its stack, which eikon
//! cannot do (docs/porting.md, "Where Rust forces a difference").
//! `CVC5_COMPETITION_MODE` and CoCoA, which the safe build does not have, are
//! left out.

use std::cell::RefCell;

use eikon::base::exception::{Exception, catch};
use eikon::base::ostream::endl;
use eikon::include::cvc5::cvc5::{CVC5ApiException, CVC5ApiOptionException, Solver, TermManager};
use eikon::{OptionException, stream};

mod command_executor;
mod driver_unified;
mod getopt;
mod interactive_shell;
mod options {
    include!(concat!(env!("OUT_DIR"), "/src/main/options.rs"));
}
mod portfolio_driver;
mod signal_handlers;
mod time_limit;

use command_executor::CommandExecutor;
use driver_unified::runCvc5;

/// eikon: the size of the stack that cvc5's `main` runs on, 1 GiB. cvc5
/// raises the soft limit of its stack to the hard limit, which is often
/// unlimited (signal_handlers.cpp, `install`); the memory is only reserved
/// until it is used.
const STACK_SIZE: usize = 1 << 30;

/// eikon: runs cvc5's `main` on a thread with a stack of `STACK_SIZE`, and
/// exits with what it returns. A panic that is not an exception (a failure
/// of eikon's) has been reported by the panic hook, and exits as Rust's
/// `main` does when it panics.
fn main() {
    let thread = std::thread::Builder::new()
        .name("main".to_string())
        .stack_size(STACK_SIZE)
        .spawn(cvc5_main)
        .expect("could not start the main thread");
    match thread.join() {
        Ok(code) => std::process::exit(code),
        Err(_) => std::process::exit(101),
    }
}

/// cvc5's `main(int argc, char* argv[])`. The arguments that are not
/// Unicode are read with replacement characters.
fn cvc5_main() -> i32 {
    let argv: Vec<String> = std::env::args_os()
        .map(|a| a.to_string_lossy().into_owned())
        .collect();
    let tm = TermManager::new();
    let solver = Box::new(Solver::new(&tm));
    let pExecutor: RefCell<Option<CommandExecutor<'_>>> = RefCell::new(None);
    let e = match catch(|| runCvc5(&argv, &solver, &pExecutor)) {
        Ok(r) => return r,
        Err(e) => e,
    };
    if e.is::<CVC5ApiOptionException>() || e.is::<OptionException>() {
        // Two `catch`es in cvc5, which print the same: `e.getMessage()`,
        // which is `what()`.
        eprintln!(
            "(error \"{}\")\n\nPlease use --help to get help on command-line options.",
            e.what()
        );
    } else if e.is::<CVC5ApiException>() || e.is::<Exception>() {
        // eikon: cvc5 catches `CVC5ApiException` here, and an
        // `internal::Exception` reaches `std::terminate`; eikon prints it as
        // an API exception (docs/cvc5-changes.md, "A large `--tlimit`
        // terminates cvc5 on macOS").
        let dopts = solver.getDriverOptions();
        let os = if solver.getOption("output-language") == "LANG_SMTLIB_V2_6" {
            dopts.out()
        } else {
            dopts.err()
        };
        stream!(
            &mut *os.borrow_mut(),
            "(error \"",
            e.toString(),
            "\")",
            endl
        );
        if solver.getOptionInfo("stats").boolValue()
            && let Some(executor) = pExecutor.borrow().as_ref()
        {
            executor.printStatistics(&mut *dopts.err().borrow_mut());
        }
    } else {
        // eikon: what no `catch` takes reaches `std::terminate`, and so
        // cvc5's handler.
        signal_handlers::cvc5terminate();
    }
    // Make sure that the command executor is destroyed before the node manager.
    *pExecutor.borrow_mut() = None;
    std::process::exit(1);
}
