//! Port of src/options/option_exception.{h,cpp}.
//!
//! Options-related exceptions.
//!
//! eikon: cvc5 defines the destructors in option_exception.cpp only to make
//! them the classes' key functions, which Rust has no use for.

use crate::base::exception::Exception;
use crate::exception_class;

/// Class representing an option-parsing exception such as badly-typed
/// or missing arguments, arguments out of bounds, etc.
#[derive(Clone, Debug)]
pub struct OptionException {
    pub(crate) base: Exception,
}

exception_class!(OptionException: Exception, base);

impl OptionException {
    /// The string to be added in front of the actual error message
    const s_errPrefix: &'static str = "Error in option parsing: ";

    /// `OptionException(const std::string& s)`
    pub fn new(s: impl AsRef<str>) -> Self {
        OptionException {
            base: Exception::new(format!("{}{}", Self::s_errPrefix, s.as_ref())),
        }
    }

    /// Get the error message without the prefix that is automatically added for
    /// OptionExceptions.
    pub fn getRawMessage(&self) -> String {
        self.base.getMessage()[Self::s_errPrefix.len()..].to_string()
    }
}

/// Class representing an option-parsing exception involving an illegal
/// combination of options. In contrast to OptionException, it is treated as an
/// unrecoverable exception in the API.
///
/// At a high level, this exception is used when the user requests a illegal
/// combination of options. It is *not* used in other cases, e.g., when the
/// user requests an option that does not exist.
///
/// In particular, we use this exception in two places:
/// (1) If the SetDefaults detects an options misconfiguration, e.g., at the
///     beginning of a `check-sat` command, in which case any exception is
///     treated as unrecoverable.
/// (2) If we discover an illegal combination of options during a `set-option`
///     command (e.g., due to restrictions on `safe-mode`).
///
/// The latter is made a fatal exception for consistency, since some
/// options misconfigurations are discovered during SetDefaults and others
/// are detected eagerly. In either case we should abort.
#[derive(Clone, Debug)]
pub struct FatalOptionException {
    pub(crate) base: Exception,
}

exception_class!(FatalOptionException: Exception, base);

impl FatalOptionException {
    /// The string to be added in front of the actual error message
    const s_errPrefix: &'static str = "Fatal error in option parsing: ";

    /// `FatalOptionException(const std::string& s)`
    pub fn new(s: impl AsRef<str>) -> Self {
        FatalOptionException {
            base: Exception::new(format!("{}{}", Self::s_errPrefix, s.as_ref())),
        }
    }

    /// Get the error message without the prefix that is automatically added for
    /// OptionExceptions.
    /// @return The raw error message.
    pub fn getRawMessage(&self) -> String {
        self.base.getMessage()[Self::s_errPrefix.len()..].to_string()
    }
}
