//! Port of test/unit/test.h, and the googletest assertions the ported tests
//! use that Rust's test harness lacks. test.h declares `TestInternal`, the
//! googletest fixture the tests derive from; Rust's tests need no fixture
//! class, so it has no counterpart here.

use std::process::Command;

/// googletest's `ASSERT_THROW(statement, exception)`: the statement throws an
/// exception of that class, or of one derived from it.
#[macro_export]
macro_rules! ASSERT_THROW {
    ($stmt:expr, $exc:ty) => {
        match eikon::base::exception::catch(|| {
            $stmt;
        }) {
            Ok(()) => panic!("expected {} to throw", stringify!($stmt)),
            Err(t) => assert!(
                t.is::<$exc>(),
                "{} threw something other than {}: {}",
                stringify!($stmt),
                stringify!($exc),
                t.toString()
            ),
        }
    };
}

/// googletest's `ASSERT_NO_THROW(statement)`
#[macro_export]
macro_rules! ASSERT_NO_THROW {
    ($stmt:expr) => {
        if let Err(t) = eikon::base::exception::catch(|| {
            $stmt;
        }) {
            panic!("{} threw: {}", stringify!($stmt), t.toString());
        }
    };
}

const DEATH_TEST: &str = "EIKON_DEATH_TEST";

/// googletest's `ASSERT_DEATH(statement, regex)`: running `statement`
/// terminates the process, and what it writes to standard error contains
/// `expected`. The test runs again in a child process, which runs only the
/// statement numbered `which` within the calling test.
pub fn assert_death(which: u32, statement: impl FnOnce(), expected: &str) {
    let test = std::thread::current()
        .name()
        .expect("a death test runs on a test thread")
        .to_string();
    if std::env::var(DEATH_TEST).ok().as_deref() == Some(&format!("{test}#{which}")) {
        statement();
        // It should not have returned.
        std::process::exit(0);
    }
    if std::env::var(DEATH_TEST).is_ok() {
        // The child is running another statement of this test.
        return;
    }
    let out = Command::new(std::env::current_exe().unwrap())
        .args([&test, "--exact", "--nocapture", "--test-threads=1"])
        .env(DEATH_TEST, format!("{test}#{which}"))
        .output()
        .expect("could not run the death test");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success(),
        "statement {which} of {test} did not terminate the process"
    );
    assert!(
        stderr.contains(expected),
        "statement {which} of {test} terminated, but its output lacks {expected:?}:\n{stderr}"
    );
}

/// `ASSERT_DEATH(statement, regex)`, numbered within its test.
#[macro_export]
macro_rules! ASSERT_DEATH {
    ($which:expr, $stmt:expr, $expected:expr) => {
        $crate::test::assert_death(
            $which,
            || {
                $stmt;
            },
            $expected,
        )
    };
}
