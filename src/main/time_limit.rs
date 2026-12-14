//! Port of src/main/time_limit.{h,cpp}.
//!
//! Implementation of global time limit on cvc5.
//!
//! We implement the time limit internally using the setitimer mechanism on
//! POSIX systems. The time limit is checked when a timer expires, and
//! signals a timeout. cvc5 has a std::thread variant for systems without
//! setitimer: we can spawn a new thread which waits for the time limit, and
//! the main thread communicates to the timer thread that it wants to finish.
//!
//! eikon: `setitimer` and the signal it sends need the C library, which
//! eikon does not call (docs/porting.md, "Where Rust forces a difference"),
//! so the time limit is cvc5's thread variant. The thread waits on a channel
//! instead of polling a flag every 100 ms: dropping the `TimeLimit` drops
//! the channel's sender, which wakes the thread and ends it. A wait too long
//! for the clock never times out, where `setitimer` fails on macOS and cvc5
//! terminates (docs/cvc5-changes.md, "A large `--tlimit` terminates cvc5 on
//! macOS").

use std::sync::mpsc;
use std::time::Duration;

use crate::signal_handlers;

/// This class makes sure that the main thread signals back to the time
/// limit mechanism when it wants to terminate. This is necessary if we
/// use our custom std::thread-based timers. Following RAII, we signal
/// this using a destructor so that we can never forget to abort the time
/// limit thread.
///
/// eikon: the destructor is that of the sender it holds, if a limit is set.
pub struct TimeLimit {
    _abort_timer: Option<mpsc::Sender<()>>,
}

/// Installs an overall wall-clock time limit for the solver binary.
/// It retrieves the time limit and creates a thread that waits for it, and
/// calls timeout_handler() in signal_handlers.rs when it expires, unless the
/// returned TimeLimit has been dropped before.
pub fn install_time_limit(ms: u64) -> TimeLimit {
    // Skip if no time limit shall be set.
    if ms == 0 {
        return TimeLimit { _abort_timer: None };
    }

    let (abort_timer, wait) = mpsc::channel::<()>();
    std::thread::spawn(move || {
        // A message or the sender's drop is the main thread finishing.
        if let Err(mpsc::RecvTimeoutError::Timeout) = wait.recv_timeout(Duration::from_millis(ms)) {
            // trigger the timeout handler
            signal_handlers::timeout_handler();
        }
    });
    TimeLimit {
        _abort_timer: Some(abort_timer),
    }
}
