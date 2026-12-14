//! Port of src/base/check.{h,cpp}.
//!
//! cvc5's `Assert(cond) << msg` and its relatives are macros here:
//! `Assert!(cond)`, `Assert!(cond, "msg {}", x)`. A fatal failure prints where
//! it happened to standard error and aborts, as `FatalStream` does. `Assert!`
//! checks only with the `assertions` feature (cvc5's `CVC5_ASSERTIONS`), which
//! the safe build leaves off.

use std::fmt;
use std::io::Write;

use crate::base::exception::{Exception, ExceptionClass};
use crate::exception_class;

/// `class FatalStream`: reports a fatal failure and aborts.
pub struct FatalStream;

impl FatalStream {
    /// `FatalStream(function, file, line)` followed by its destructor: the
    /// header, the message, a line break, and `abort()`.
    pub fn fail(function: &str, file: &str, line: u32, msg: fmt::Arguments<'_>) -> ! {
        let mut err = std::io::stderr().lock();
        let _ = writeln!(err, "Fatal failure within {function} at {file}:{line}");
        let _ = err.write_fmt(msg);
        let _ = writeln!(err);
        let _ = err.flush();
        std::process::abort()
    }
}

/// `CVC5_FATAL() << msg`
#[macro_export]
macro_rules! CVC5_FATAL {
    ($($arg:tt)*) => {
        $crate::base::check::FatalStream::fail(
            $crate::function_name!(), file!(), line!(), format_args!($($arg)*))
    };
}

/// `AlwaysAssert(cond) << msg`
#[macro_export]
macro_rules! AlwaysAssert {
    ($cond:expr) => {
        $crate::AlwaysAssert!($cond, "")
    };
    ($cond:expr, $($arg:tt)*) => {{
        // Bound first, so that a comparison of floats (`x <= 1.0`) fails as in
        // C++ when it is false, NaN included, without Clippy's
        // `neg_cmp_op_on_partial_ord`.
        let cond: bool = $cond;
        if !cond {
            $crate::CVC5_FATAL!(
                "Check failure\n\n {}\n{}", stringify!($cond), format_args!($($arg)*))
        }
    }};
}

/// `Assert(cond) << msg`: `AlwaysAssert` with the `assertions` feature, and
/// nothing otherwise (the condition is type-checked but not evaluated).
#[macro_export]
macro_rules! Assert {
    ($cond:expr) => {
        $crate::Assert!($cond, "")
    };
    ($cond:expr, $($arg:tt)*) => {
        if cfg!(feature = "assertions") {
            $crate::AlwaysAssert!($cond, $($arg)*)
        }
    };
}

/// `CVC5_EQUAL(lhs, rhs)`: `lhs == rhs`, evaluating `lhs` first, as Rust
/// evaluates `==` (cvc5's lambda forces the order that C++ leaves open).
#[macro_export]
macro_rules! CVC5_EQUAL {
    ($lhs:expr, $rhs:expr) => {
        ($lhs) == ($rhs)
    };
}

/// `AssertEqual(lhs, rhs)`
#[macro_export]
macro_rules! AssertEqual {
    ($lhs:expr, $rhs:expr) => {
        $crate::Assert!($lhs == $rhs)
    };
}

/// `DebugUnhandled() << msg`
#[macro_export]
macro_rules! DebugUnhandled {
    () => {
        $crate::Assert!(false)
    };
    ($($arg:tt)*) => {
        $crate::Assert!(false, $($arg)*)
    };
}

/// `Unreachable() << msg`
#[macro_export]
macro_rules! Unreachable {
    () => { $crate::Unreachable!("") };
    ($($arg:tt)*) => {
        $crate::CVC5_FATAL!("Unreachable code reached {}", format_args!($($arg)*))
    };
}

/// `Unhandled() << msg`
#[macro_export]
macro_rules! Unhandled {
    () => { $crate::Unhandled!("") };
    ($($arg:tt)*) => {
        $crate::CVC5_FATAL!("Unhandled case encountered {}", format_args!($($arg)*))
    };
}

/// `Unimplemented() << msg`
#[macro_export]
macro_rules! Unimplemented {
    () => { $crate::Unimplemented!("") };
    ($($arg:tt)*) => {
        $crate::CVC5_FATAL!("Unimplemented code encountered {}", format_args!($($arg)*))
    };
}

/// `InternalError() << msg`
#[macro_export]
macro_rules! InternalError {
    () => { $crate::InternalError!("") };
    ($($arg:tt)*) => {
        $crate::CVC5_FATAL!("Internal error detected {}", format_args!($($arg)*))
    };
}

/// `IllegalArgument(arg, msg...)`
#[macro_export]
macro_rules! IllegalArgument {
    ($arg:expr) => {
        $crate::throw!($crate::base::exception::IllegalArgumentException::new(
            "", stringify!($arg), $crate::function_name!(), Some("")))
    };
    ($arg:expr, $($msg:tt)*) => {
        $crate::throw!($crate::base::exception::IllegalArgumentException::new(
            "", stringify!($arg), $crate::function_name!(), Some(&format!($($msg)*))))
    };
}

/// `PrettyCheckArgument(cond, arg, msg...)`
#[macro_export]
macro_rules! PrettyCheckArgument {
    ($cond:expr, $arg:expr) => {
        $crate::PrettyCheckArgument!($cond, $arg, "")
    };
    ($cond:expr, $arg:expr, $($msg:tt)*) => {
        if !($cond) {
            $crate::throw!($crate::base::exception::IllegalArgumentException::new(
                stringify!($cond), stringify!($arg), $crate::function_name!(),
                Some(&format!($($msg)*))))
        }
    };
}

/// `AlwaysAssertArgument(cond, arg, msg...)`
#[macro_export]
macro_rules! AlwaysAssertArgument {
    ($cond:expr, $arg:expr) => {
        if !($cond) {
            $crate::throw!($crate::base::check::AssertArgumentException::new(
                stringify!($cond), stringify!($arg), $crate::function_name!(),
                file!(), line!(), None))
        }
    };
    ($cond:expr, $arg:expr, $($msg:tt)*) => {
        if !($cond) {
            $crate::throw!($crate::base::check::AssertArgumentException::new(
                stringify!($cond), stringify!($arg), $crate::function_name!(),
                file!(), line!(), Some(&format!($($msg)*))))
        }
    };
}

/// `AssertArgument(cond, arg, msg...)`: `AlwaysAssertArgument` with the
/// `assertions` feature, and nothing otherwise.
#[macro_export]
macro_rules! AssertArgument {
    ($($arg:tt)*) => {
        if cfg!(feature = "assertions") {
            $crate::AlwaysAssertArgument!($($arg)*)
        }
    };
}

/// `class AssertArgumentException : public Exception`
#[derive(Clone, Debug)]
pub struct AssertArgumentException {
    pub(crate) base: Exception,
}

exception_class!(AssertArgumentException: Exception, base);

impl AssertArgumentException {
    /// Both public constructors: with a message (`fmt, ...`), and without.
    pub fn new(
        condStr: &str,
        argDesc: &str,
        function: &str,
        file: &str,
        line: u32,
        msg: Option<&str>,
    ) -> Self {
        let mut e = AssertArgumentException {
            base: Exception::default(),
        };
        let extra = format!("`{argDesc}' is a bad argument; expected {condStr} to hold");
        e.construct(
            "Illegal argument detected",
            Some(&extra),
            function,
            file,
            line,
            msg,
        );
        e
    }

    /// Both `construct` overloads: with a message, and without.
    fn construct(
        &mut self,
        header: &str,
        extra: Option<&str>,
        function: &str,
        file: &str,
        line: u32,
        msg: Option<&str>,
    ) {
        let buf = match (extra, msg) {
            (None, Some(msg)) => format!("{header}\n{function}\n{file}:{line}\n{msg}"),
            (Some(extra), Some(msg)) => {
                format!("{header}\n{function}\n{file}:{line}:\n\n  {extra}\n{msg}")
            }
            (None, None) => format!("{header}.\n{function}\n{file}:{line}\n"),
            (Some(extra), None) => format!("{header}.\n{function}\n{file}:{line}:\n\n  {extra}\n"),
        };
        self.base.setMessage(buf);
    }
}

impl fmt::Display for AssertArgumentException {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        ExceptionClass::toStream(self, &mut crate::base::ostream::formatter_stream::new(f))
    }
}
