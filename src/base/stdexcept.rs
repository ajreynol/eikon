//! eikon only: the exception classes of the C++ standard library (`<exception>`
//! and `<stdexcept>`) that cvc5 throws or catches, in the scheme of
//! [`crate::base::exception`]. Their names are the C++ names.

use std::any::{Any, TypeId};

use crate::base::exception::ExceptionClass;
use crate::exception_class;

/// `std::exception`
#[derive(Clone, Copy, Debug, Default)]
pub struct exception;

impl ExceptionClass for exception {
    fn what(&self) -> &str {
        "std::exception"
    }
    fn upcast(&self, t: TypeId) -> Option<&dyn Any> {
        if t == TypeId::of::<exception>() {
            Some(self)
        } else {
            None
        }
    }
}

/// `std::logic_error`
#[derive(Clone, Debug)]
pub struct logic_error {
    pub(crate) base: exception,
    d_what: String,
}

impl logic_error {
    /// `logic_error(const std::string& what_arg)`
    pub fn new(what_arg: impl Into<String>) -> Self {
        logic_error {
            base: exception,
            d_what: what_arg.into(),
        }
    }
}

impl ExceptionClass for logic_error {
    fn what(&self) -> &str {
        &self.d_what
    }
    fn upcast(&self, t: TypeId) -> Option<&dyn Any> {
        if t == TypeId::of::<logic_error>() {
            Some(self)
        } else {
            self.base.upcast(t)
        }
    }
}

/// `std::invalid_argument`
#[derive(Clone, Debug)]
pub struct invalid_argument {
    pub(crate) base: logic_error,
}

exception_class!(invalid_argument: logic_error, base);

impl invalid_argument {
    /// `invalid_argument(const std::string& what_arg)`
    pub fn new(what_arg: impl Into<String>) -> Self {
        invalid_argument {
            base: logic_error::new(what_arg),
        }
    }
}

/// `std::out_of_range`
#[derive(Clone, Debug)]
pub struct out_of_range {
    pub(crate) base: logic_error,
}

exception_class!(out_of_range: logic_error, base);

impl out_of_range {
    /// `out_of_range(const std::string& what_arg)`
    pub fn new(what_arg: impl Into<String>) -> Self {
        out_of_range {
            base: logic_error::new(what_arg),
        }
    }
}
