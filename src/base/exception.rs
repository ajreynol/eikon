//! Port of src/base/exception.{h,cpp}.
//!
//! cvc5 throws C++ exceptions; eikon throws them as panics whose payload is a
//! [`Thrown`], and catches them with [`catch`] where cvc5 has a `try`
//! (docs/porting.md, "Where Rust forces a difference"). cvc5's exception
//! classes inherit from [`Exception`], and it from `std::exception`
//! ([`stdexcept`]); here each class holds its base class as its first field,
//! and [`ExceptionClass`] gives the dynamic type tests that a C++ `catch` of a
//! base class performs.

use std::any::{Any, TypeId};
use std::cell::RefCell;
use std::fmt;
use std::panic::{self, AssertUnwindSafe};
use std::sync::Once;

use crate::base::ostream::{formatter_stream, ostream, stringstream};
use crate::base::stdexcept;

/// The name of the enclosing function, for messages that use
/// `__PRETTY_FUNCTION__` in cvc5.
#[macro_export]
macro_rules! function_name {
    () => {{
        fn f() {}
        fn type_name_of<T>(_: T) -> &'static str {
            ::std::any::type_name::<T>()
        }
        let name = type_name_of(f);
        &name[..name.len() - 3]
    }};
}

/// `throw e;`
#[macro_export]
macro_rules! throw {
    ($e:expr) => {
        $crate::base::exception::throw($e)
    };
}

/// The interface every exception class implements: what a C++ `catch` needs
/// to know of a thrown object, and the virtual methods of `std::exception`
/// and `Exception`.
pub trait ExceptionClass: Any + Send + fmt::Debug {
    /// `virtual const char* what() const noexcept`
    fn what(&self) -> &str;
    /// The subobject of class `t`, if this object is a `t` or derives from
    /// it: what `catch (T& e)` binds `e` to.
    fn upcast(&self, t: TypeId) -> Option<&dyn Any>;
    /// `virtual void toStream(std::ostream& os) const` of `Exception`. A
    /// class that does not derive from `Exception` prints `what()`.
    fn toStream(&self, os: &mut dyn ostream) -> fmt::Result {
        os.write_str(self.what())
    }
}

/// Declares that `$class` derives from `$base` (another exception class),
/// holding it in the field `$field`, and overrides none of its virtual
/// methods.
#[macro_export]
macro_rules! exception_class {
    ($class:ty : $base:ty, $field:ident) => {
        impl $crate::base::exception::ExceptionClass for $class {
            fn what(&self) -> &str {
                $crate::base::exception::ExceptionClass::what(&self.$field)
            }
            fn upcast(&self, t: ::std::any::TypeId) -> Option<&dyn ::std::any::Any> {
                if t == ::std::any::TypeId::of::<$class>() {
                    Some(self)
                } else {
                    $crate::base::exception::ExceptionClass::upcast(&self.$field, t)
                }
            }
            fn toStream(&self, os: &mut dyn $crate::base::ostream::ostream) -> ::std::fmt::Result {
                $crate::base::exception::ExceptionClass::toStream(&self.$field, os)
            }
        }
    };
}

/// A thrown exception: the payload of the panic that `throw` raises.
#[derive(Debug)]
pub struct Thrown(pub Box<dyn ExceptionClass>);

impl Thrown {
    /// Whether the thrown object is a `T` or derives from it.
    pub fn is<T: ExceptionClass>(&self) -> bool {
        self.0.upcast(TypeId::of::<T>()).is_some()
    }
    /// The thrown object as a `T`, if it is one or derives from one.
    pub fn get<T: ExceptionClass>(&self) -> Option<&T> {
        self.0
            .upcast(TypeId::of::<T>())
            .and_then(|a| a.downcast_ref::<T>())
    }
    /// `e.what()`
    pub fn what(&self) -> &str {
        self.0.what()
    }
    /// `cout << e`
    pub fn toString(&self) -> String {
        let mut s = stringstream::new();
        let _ = self.0.toStream(&mut s);
        s.str()
    }
}

static QUIET_HOOK: Once = Once::new();

/// Panics carrying a [`Thrown`] are exceptions on their way to a `catch`, so
/// the panic hook says nothing about them; any other panic is reported as
/// usual.
fn install_quiet_hook() {
    QUIET_HOOK.call_once(|| {
        let previous = panic::take_hook();
        panic::set_hook(Box::new(move |info| {
            if info.payload().downcast_ref::<Thrown>().is_none() {
                previous(info);
            }
        }));
    });
}

/// `throw e;`
pub fn throw<E: ExceptionClass>(e: E) -> ! {
    install_quiet_hook();
    panic::panic_any(Thrown(Box::new(e)))
}

/// `try { f() } catch (Exception& e) { ... }`: runs `f`, and returns what an
/// exception thrown by it carried. Panics that are not exceptions continue to
/// unwind.
pub fn catch<R>(f: impl FnOnce() -> R) -> Result<R, Thrown> {
    install_quiet_hook();
    match panic::catch_unwind(AssertUnwindSafe(f)) {
        Ok(r) => Ok(r),
        Err(payload) => match payload.downcast::<Thrown>() {
            Ok(thrown) => Err(*thrown),
            Err(other) => panic::resume_unwind(other),
        },
    }
}

/// `throw;` inside a `catch`: throws the caught exception again.
pub fn rethrow(t: Thrown) -> ! {
    panic::panic_any(t)
}

/// `class Exception : public std::exception`
#[derive(Clone, Debug)]
pub struct Exception {
    pub(crate) base: stdexcept::exception,
    pub(crate) d_msg: String,
}

impl Default for Exception {
    /// `Exception()`
    fn default() -> Self {
        Exception {
            base: stdexcept::exception,
            d_msg: "Unknown exception".to_string(),
        }
    }
}

impl Exception {
    /// `Exception(const std::string& msg)` and `Exception(const char* msg)`
    pub fn new(msg: impl Into<String>) -> Self {
        Exception {
            base: stdexcept::exception,
            d_msg: msg.into(),
        }
    }
    /// NON-VIRTUAL METHOD for setting and printing the error message
    pub fn setMessage(&mut self, msg: impl Into<String>) {
        self.d_msg = msg.into();
    }
    pub fn getMessage(&self) -> String {
        self.d_msg.clone()
    }
    /// Get this exception as a string.
    pub fn toString(&self) -> String {
        let mut ss = stringstream::new();
        let _ = ExceptionClass::toStream(self, &mut ss);
        ss.str()
    }
}

impl ExceptionClass for Exception {
    /// overridden from base class std::exception
    fn what(&self) -> &str {
        &self.d_msg
    }
    fn upcast(&self, t: TypeId) -> Option<&dyn Any> {
        if t == TypeId::of::<Exception>() {
            Some(self)
        } else {
            self.base.upcast(t)
        }
    }
    fn toStream(&self, os: &mut dyn ostream) -> fmt::Result {
        os.write_str(&self.d_msg)
    }
}

impl fmt::Display for Exception {
    /// `std::ostream& operator<<(std::ostream& os, const Exception& e)`
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        ExceptionClass::toStream(self, &mut formatter_stream::new(f))
    }
}

/// `class IllegalArgumentException : public Exception`
#[derive(Clone, Debug)]
pub struct IllegalArgumentException {
    pub(crate) base: Exception,
}

exception_class!(IllegalArgumentException: Exception, base);

impl IllegalArgumentException {
    const s_header: &'static str = "Illegal argument detected";

    /// `IllegalArgumentException(condStr, argDesc, function, tail)`, and
    /// without `tail`, the three-argument constructor.
    pub fn new(condStr: &str, argDesc: &str, function: &str, tail: Option<&str>) -> Self {
        let mut e = IllegalArgumentException {
            base: Exception::default(),
        };
        let extra = Self::format_extra(condStr, argDesc);
        e.construct(Self::s_header, Some(&extra), function, tail);
        e
    }

    /// This is a convenience function for building usages that are
    /// variadic. In eikon the caller formats the message with `format!`.
    pub fn formatVariadic(msg: Option<String>) -> String {
        msg.unwrap_or_default()
    }

    fn format_extra(condStr: &str, argDesc: &str) -> String {
        let mut s = format!("`{argDesc}' is a bad argument");
        if !condStr.is_empty() {
            s.push_str(&format!("; expected {condStr} to hold"));
        }
        s
    }

    /// Both `construct` overloads: with `tail`, and without.
    fn construct(&mut self, header: &str, extra: Option<&str>, function: &str, tail: Option<&str>) {
        let buf = match (extra, tail) {
            (None, Some(tail)) => format!("{header}\n{function}\n{tail}"),
            (Some(extra), Some(tail)) => format!("{header}\n{function}\n\n  {extra}\n{tail}"),
            (None, None) => format!("{header}.\n{function}\n"),
            (Some(extra), None) => format!("{header}.\n{function}\n\n  {extra}\n"),
        };
        self.base.setMessage(buf.clone());
        #[cfg(feature = "debug")]
        LastExceptionBuffer::with_current(|buffer| {
            if buffer.getContents().is_none() {
                buffer.setContents(Some(&buf));
            }
        });
    }
}

/// `CheckArgument(cond, arg, tail)` and `CheckArgument(cond, arg)`
pub fn CheckArgument<T: ?Sized>(cond: bool, _arg: &T, tail: Option<&str>) {
    if !cond {
        throw(IllegalArgumentException::new(
            "",
            "",
            tail.unwrap_or(""),
            None,
        ));
    }
}

/// `class LastExceptionBuffer`: the message of the last exception, kept for
/// the signal handlers of debug builds.
#[derive(Default)]
pub struct LastExceptionBuffer {
    d_contents: Option<String>,
}

thread_local! {
    static s_currentBuffer: RefCell<Option<LastExceptionBuffer>> = const { RefCell::new(None) };
}

impl LastExceptionBuffer {
    pub fn new() -> Self {
        LastExceptionBuffer { d_contents: None }
    }
    pub fn setContents(&mut self, string: Option<&str>) {
        self.d_contents = string.map(str::to_string);
    }
    pub fn getContents(&self) -> Option<&str> {
        self.d_contents.as_deref()
    }
    /// `getCurrent()`, given to `f` while it is borrowed.
    pub fn with_current<R>(f: impl FnOnce(&mut LastExceptionBuffer) -> R) -> Option<R> {
        s_currentBuffer.with(|b| b.borrow_mut().as_mut().map(f))
    }
    /// `setCurrent(buffer)`
    pub fn setCurrent(buffer: Option<LastExceptionBuffer>) {
        s_currentBuffer.with(|b| *b.borrow_mut() = buffer);
    }
    /// `currentContents()`
    pub fn currentContents() -> Option<String> {
        Self::with_current(|b| b.getContents().map(str::to_string)).flatten()
    }
}
