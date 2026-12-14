//! Port of src/parser/command_status.{h,cpp}.
//!
//! Command status utility
//!
//! eikon: `CommandStatus` is a trait (docs/porting.md, "Inheritance and
//! virtual methods"), and a status is shared as an `Rc<dyn CommandStatus>`.
//! `CommandSuccess` and `CommandInterrupted` have one object each, the
//! thread's singleton that `instance()` returns; `clone()` returns that
//! singleton itself, and a new copy for the other classes, as cvc5's does.
//! The command that holds a status drops its `Rc`, where cvc5 deletes the
//! status unless it is the singleton. `upcast` gives the `dynamic_cast` to
//! a derived class, as `ExceptionClass` does for exceptions: each class
//! answers with itself or passes the question to its base class
//! (docs/porting.md, "Inheritance and virtual methods").

use std::any::{Any, TypeId};
use std::rc::Rc;

use eikon::base::ostream::{StreamOut, ostream};
use eikon::printer::printer::Printer;
use eikon::stream;

pub trait CommandStatus {
    fn toStream(&self, out: &mut dyn ostream);
    fn clone(&self) -> Rc<dyn CommandStatus>;
    /// eikon: the object as the class `t`, if it is one or derives from one,
    /// for `dynamic_cast`.
    fn upcast(&self, t: TypeId) -> Option<&dyn Any>;
}

impl dyn CommandStatus {
    /// `dynamic_cast<const D*>(this)`: this status as a `D`, if it is one or
    /// derives from one.
    pub fn dynamic_cast<D: 'static>(&self) -> Option<&D> {
        self.upcast(TypeId::of::<D>())
            .and_then(|a| a.downcast_ref::<D>())
    }
}

impl StreamOut for dyn CommandStatus + '_ {
    /// `std::ostream& operator<<(std::ostream&, const CommandStatus&)`
    fn stream_out(&self, out: &mut dyn ostream) {
        self.toStream(out);
    }
}

/// `std::ostream& operator<<(std::ostream&, const CommandStatus*)`
pub fn stream_out_ptr(out: &mut dyn ostream, s: Option<&dyn CommandStatus>) {
    match s {
        None => stream!(out, "null"),
        Some(s) => stream!(out, s),
    }
}

pub struct CommandSuccess {}

thread_local! {
    static CommandSuccess_s_instance: Rc<CommandSuccess> = Rc::new(CommandSuccess {});
    static CommandInterrupted_s_instance: Rc<CommandInterrupted> =
        Rc::new(CommandInterrupted {});
}

impl CommandSuccess {
    pub fn instance() -> Rc<dyn CommandStatus> {
        CommandSuccess_s_instance.with(|s| s.clone())
    }
}

impl CommandStatus for CommandSuccess {
    fn toStream(&self, out: &mut dyn ostream) {
        <dyn Printer>::getPrinter(out).toStreamCmdSuccess(out);
    }
    fn clone(&self) -> Rc<dyn CommandStatus> {
        CommandSuccess::instance()
    }
    fn upcast(&self, t: TypeId) -> Option<&dyn Any> {
        (t == TypeId::of::<CommandSuccess>()).then_some(self as &dyn Any)
    }
}

pub struct CommandInterrupted {}

impl CommandInterrupted {
    pub fn instance() -> Rc<dyn CommandStatus> {
        CommandInterrupted_s_instance.with(|s| s.clone())
    }
}

impl CommandStatus for CommandInterrupted {
    fn toStream(&self, out: &mut dyn ostream) {
        <dyn Printer>::getPrinter(out).toStreamCmdInterrupted(out);
    }
    fn clone(&self) -> Rc<dyn CommandStatus> {
        CommandInterrupted::instance()
    }
    fn upcast(&self, t: TypeId) -> Option<&dyn Any> {
        (t == TypeId::of::<CommandInterrupted>()).then_some(self as &dyn Any)
    }
}

#[derive(Clone, Default)]
pub struct CommandUnsupported {}

impl CommandUnsupported {
    pub fn new() -> CommandUnsupported {
        CommandUnsupported {}
    }
}

impl CommandStatus for CommandUnsupported {
    fn toStream(&self, out: &mut dyn ostream) {
        <dyn Printer>::getPrinter(out).toStreamCmdUnsupported(out);
    }
    fn clone(&self) -> Rc<dyn CommandStatus> {
        Rc::new(Clone::clone(self))
    }
    fn upcast(&self, t: TypeId) -> Option<&dyn Any> {
        (t == TypeId::of::<CommandUnsupported>()).then_some(self as &dyn Any)
    }
}

#[derive(Clone)]
pub struct CommandFailure {
    d_message: String,
}

impl CommandFailure {
    pub fn new(message: &str) -> CommandFailure {
        CommandFailure {
            d_message: message.to_string(),
        }
    }
    pub fn getMessage(&self) -> String {
        self.d_message.clone()
    }
}

impl CommandStatus for CommandFailure {
    fn toStream(&self, out: &mut dyn ostream) {
        <dyn Printer>::getPrinter(out).toStreamCmdFailure(out, &self.d_message);
    }
    fn clone(&self) -> Rc<dyn CommandStatus> {
        Rc::new(Clone::clone(self))
    }
    fn upcast(&self, t: TypeId) -> Option<&dyn Any> {
        (t == TypeId::of::<CommandFailure>()).then_some(self as &dyn Any)
    }
}

/// The execution of the command resulted in a non-fatal error and further
/// commands can be processed. This status is for example used when a user asks
/// for an unsat core in a place that is not immediately preceded by an
/// unsat/valid response.
#[derive(Clone)]
pub struct CommandRecoverableFailure {
    d_message: String,
}

impl CommandRecoverableFailure {
    pub fn new(message: &str) -> CommandRecoverableFailure {
        CommandRecoverableFailure {
            d_message: message.to_string(),
        }
    }
    pub fn getMessage(&self) -> String {
        self.d_message.clone()
    }
}

impl CommandStatus for CommandRecoverableFailure {
    fn toStream(&self, out: &mut dyn ostream) {
        <dyn Printer>::getPrinter(out).toStreamCmdRecoverableFailure(out, &self.d_message);
    }
    fn clone(&self) -> Rc<dyn CommandStatus> {
        Rc::new(Clone::clone(self))
    }
    fn upcast(&self, t: TypeId) -> Option<&dyn Any> {
        (t == TypeId::of::<CommandRecoverableFailure>()).then_some(self as &dyn Any)
    }
}
