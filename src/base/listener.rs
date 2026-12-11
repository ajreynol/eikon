//! Port of src/base/listener.{h,cpp}.
//!
//! Utility classes for listener pattern.
//!
//! Utilities for the development of a Listener interface class.
//!
//! This class provides a single notification that must be overwritten.

/// Listener interface class.
///
/// The interface provides a notify() function.
pub trait Listener {
    /// Note that notify may throw arbitrary exceptions.
    fn notify(&self);
}
