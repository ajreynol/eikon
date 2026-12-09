//! Port of src/proof/unsat_core.{h,cpp}.
//!
//! Representation of unsat cores.
//!
//! eikon: the two constructors are `new` (of the assertions) and
//! `new_names`; `begin` and `end` are `iter`, an iterator over the
//! assertions. The constructors' `Trace("core")` is not ported, as the safe
//! build has no tracing (docs/porting.md, "Safe mode decides the scope").

use crate::base::ostream::{StreamOut, ostream};
use crate::expr::node::Node;
use crate::options::io_utils as ioutils;
use crate::printer::printer::Printer;

#[derive(Clone, Debug, Default)]
pub struct UnsatCore {
    /// Whether we are using names for this unsat core
    d_useNames: bool,
    /// The unsat core
    d_core: Vec<Node>,
    /// The names of assertions in the above core
    d_names: Vec<String>,
}

impl UnsatCore {
    /// Initialize using assertions
    pub fn new(core: &[Node]) -> UnsatCore {
        UnsatCore {
            d_useNames: false,
            d_core: core.to_vec(),
            d_names: Vec::new(),
        }
    }

    /// Initialize using assertion names
    pub fn new_names(names: &[String]) -> UnsatCore {
        UnsatCore {
            d_useNames: true,
            d_core: Vec::new(),
            d_names: names.to_vec(),
        }
    }

    /// Whether we are using names for this unsat core
    pub fn useNames(&self) -> bool {
        self.d_useNames
    }

    /// Get the assertions in the unsat core
    pub fn getCore(&self) -> &Vec<Node> {
        &self.d_core
    }

    /// Get their names
    pub fn getCoreNames(&self) -> &Vec<String> {
        &self.d_names
    }

    /// `begin()` and `end()`: the assertions in the unsat core
    pub fn iter(&self) -> std::slice::Iter<'_, Node> {
        self.d_core.iter()
    }

    /// prints this UnsatCore object to the stream out.
    pub fn toStream(&self, out: &mut dyn ostream) {
        let mut scope = ioutils::Scope::new(out);
        <dyn Printer>::getPrinter(&mut *scope).toStream_core(&mut *scope, self);
    }
}

/// `std::ostream& operator<<(std::ostream& out, const UnsatCore& core)`
impl StreamOut for UnsatCore {
    fn stream_out(&self, out: &mut dyn ostream) {
        self.toStream(out);
    }
}
