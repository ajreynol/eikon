//! Port of src/main/signal_handlers.{h,cpp}.
//!
//! Implementation of signal handlers.
//!
//! It is important to only call async-signal-safe functions from signal
//! handlers. See: http://man7.org/linux/man-pages/man7/signal-safety.7.html
//! for a list of async-signal-safe POSIX.1 functions.
//!
//! eikon: a signal handler, and raising the limit of the stack, need the C
//! library, which eikon does not call (docs/porting.md, "Where Rust forces a
//! difference"). So `install` and `cleanup` are left out, and with them the
//! handlers of SIGINT, SIGTERM, SIGXCPU, SIGILL and SIGSEGV: these signals
//! end eikon as they end any process, without cvc5's message ("cvc5
//! interrupted by user.") and statistics; a CPU-time limit (`ulimit -t`)
//! ends it by SIGXCPU, where cvc5 prints "cvc5 interrupted by timeout." and
//! aborts. eikon's main thread has a large stack instead (main.rs). What
//! remains are `timeout_handler`, which the time limit calls from its
//! thread (time_limit.rs), and `cvc5terminate`, which `main` calls for an
//! exception that no `catch` takes, as `std::set_terminate` makes cvc5's
//! runtime do. Neither prints statistics: `print_statistics` reads the
//! command executor, which the time limit's thread cannot reach, and
//! `printStatisticsSafe`, which writes to a file descriptor, is not ported
//! (include/cvc5/cvc5.rs). `segvSpin` and the debugger's spin are left out
//! with the expert option `segv-spin`, which safe mode refuses, and the
//! `LastExceptionBuffer` of debug builds with the handlers.

use std::io::Write;

/// `timeout_handler()`: the time limit has passed.
pub fn timeout_handler() {
    let _ = std::io::stderr().write_all(b"cvc5 interrupted by timeout.\n");
    std::process::abort();
}

/// `cvc5terminate()`: an exception reached the runtime.
pub fn cvc5terminate() -> ! {
    #[cfg(feature = "debug")]
    let _ = std::io::stderr().write_all(
        b"\n\
          cvc5 was terminated by the C++ runtime.\n\
          Perhaps an exception was thrown during stack unwinding.  \
          (Don't do that.)\n",
    );
    #[cfg(not(feature = "debug"))]
    let _ = std::io::stderr().write_all(
        b"cvc5 was terminated by the C++ runtime.\n\
          Perhaps an exception was thrown during stack unwinding.\n",
    );
    std::process::abort();
}
