//! Port of src/expr/dtype_selector.{h,cpp}.
//!
//! A class representing a datatype selector.
//!
//! eikon: a DTypeSelector is shared as an `Rc` where cvc5 shares a
//! `std::shared_ptr`, and what DTypeConstructor::resolve sets through it is
//! in `Cell`s and `RefCell`s (docs/porting.md, "Conventions to confirm").
//! Its friends DType and DTypeConstructor reach its fields, which are
//! `pub(crate)`; `DatatypeConstructorArg`, a friend in cvc5, is a class of
//! the API, which is not yet ported.
//!
//! Not yet ported: `std::hash<DTypeSelector>`, which hashes the name with
//! the C++ standard library's `std::hash<std::string>`, and which only the
//! API's hash functions use. Printing a type (`toStream`) uses `Display`,
//! which writes a short form until printer/printer is ported.

use std::cell::{Cell, RefCell};
use std::fmt;

use crate::Assert;
use crate::base::ostream::{formatter_stream, ostream};
use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;

/// A datatype selector for a constructor argument (i.e., a datatype field).
pub struct DTypeSelector {
    /// the name of this selector
    pub(crate) d_name: RefCell<std::string::String>,
    /// the selector expression
    pub(crate) d_selector: RefCell<Node>,
    /// the updater expression
    pub(crate) d_updater: RefCell<Node>,
    /// The constructor associated with this selector. This field is initialized
    /// by the constructor of this selector during a call to
    /// DTypeConstructor::resolve.
    pub(crate) d_constructor: RefCell<Node>,
    /// whether this class has been resolved
    pub(crate) d_resolved: Cell<bool>,
}

impl DTypeSelector {
    /// constructor
    pub fn new(name: std::string::String, selector: Node, updater: Node) -> DTypeSelector {
        Assert!(!name.is_empty());
        DTypeSelector {
            d_name: RefCell::new(name),
            d_selector: RefCell::new(selector),
            d_updater: RefCell::new(updater),
            d_constructor: RefCell::new(Node::null()),
            d_resolved: Cell::new(false),
        }
    }

    /// Get the name of this constructor argument.
    pub fn getName(&self) -> std::string::String {
        // may have a null byte at the end for self selectors, cut off
        let d_name = self.d_name.borrow();
        if let Some(pos) = d_name.find('\0') {
            return d_name[..pos].to_string();
        }
        d_name.clone()
    }

    /// Get the selector for this constructor argument; this call is
    /// only permitted after resolution.
    pub fn getSelector(&self) -> Node {
        Assert!(self.d_resolved.get());
        self.d_selector.borrow().clone()
    }

    /// Get the upater for this constructor argument; this call is
    /// only permitted after resolution.
    pub fn getUpdater(&self) -> Node {
        Assert!(self.d_resolved.get());
        self.d_updater.borrow().clone()
    }

    /// Get the associated constructor for this constructor argument;
    /// this call is only permitted after resolution.
    pub fn getConstructor(&self) -> Node {
        Assert!(self.d_resolved.get());
        self.d_constructor.borrow().clone()
    }

    /// Get the type of the selector for this constructor argument.
    pub fn getType(&self) -> TypeNode {
        let d_selector = self.d_selector.borrow().clone();
        Assert!(!d_selector.isNull());
        d_selector.getType(None)
    }

    /// Get the range type of this argument.
    pub fn getRangeType(&self) -> TypeNode {
        self.getType().getRangeType()
    }

    /// Returns true iff this constructor argument has been resolved.
    pub fn isResolved(&self) -> bool {
        self.d_resolved.get()
    }

    /// prints this datatype constructor argument to stream
    pub fn toStream(&self, out: &mut dyn ostream) {
        let _ = write!(out, "{}: ", self.getName());
        let mut t = TypeNode::null();
        if self.d_resolved.get() {
            // don't try to print the range type of null, instead we print null itself.
            if !self.getType().isNull() {
                t = self.getRangeType();
            }
        } else if self.d_selector.borrow().isNull() {
            let d_name = self.d_name.borrow();
            let typeName = match d_name.find('\0') {
                Some(pos) => &d_name[pos + 1..],
                None => &d_name[..],
            };
            let _ = write!(
                out,
                "{}",
                if typeName.is_empty() {
                    "[self]"
                } else {
                    typeName
                }
            );
            return;
        } else {
            let _ = write!(out, "unresolved");
            return;
        }
        crate::stream!(out, t);
    }
}

impl fmt::Display for DTypeSelector {
    /// `std::ostream& operator<<(std::ostream& os, const DTypeSelector& arg)`
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.toStream(&mut formatter_stream::new(f));
        Ok(())
    }
}
