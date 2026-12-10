//! Port of src/smt/logic_exception.h.
//!
//! Exceptions for features used outside the current logic. eikon always uses
//! the safe build's prefix; stable and unrestricted builds are out of scope.

use crate::base::exception::Exception;
use crate::exception_class;

#[derive(Clone, Debug)]
pub struct LogicException {
    pub(crate) base: Exception,
}

exception_class!(LogicException: Exception, base);

impl Default for LogicException {
    fn default() -> Self {
        Self::new("Feature used while operating in incorrect state")
    }
}

impl LogicException {
    pub fn new(msg: impl Into<String>) -> Self {
        Self {
            base: Exception::new(msg),
        }
    }
}

#[derive(Clone, Debug)]
pub struct SafeLogicException {
    pub(crate) base: LogicException,
}

exception_class!(SafeLogicException: LogicException, base);

impl SafeLogicException {
    pub fn new(s: impl AsRef<str>) -> Self {
        Self {
            base: LogicException::new(format!("Logic restricted in safe mode. {}", s.as_ref())),
        }
    }
}
