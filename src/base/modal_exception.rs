//! Port of src/base/modal_exception.h.

use crate::base::exception::Exception;
use crate::exception_class;

#[derive(Clone, Debug)]
pub struct ModalException {
    base: Exception,
}

exception_class!(ModalException: Exception, base);

impl Default for ModalException {
    fn default() -> Self {
        Self::new("Feature used while operating in incorrect state")
    }
}

impl ModalException {
    pub fn new(msg: impl Into<String>) -> Self {
        Self {
            base: Exception::new(msg),
        }
    }
}

/// A modal error after which the solver may continue.
#[derive(Clone, Debug)]
pub struct RecoverableModalException {
    base: ModalException,
}

exception_class!(RecoverableModalException: ModalException, base);

impl RecoverableModalException {
    pub fn new(msg: impl Into<String>) -> Self {
        Self {
            base: ModalException::new(msg),
        }
    }
}
