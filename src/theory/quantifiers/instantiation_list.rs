//! Port of src/theory/quantifiers/instantiation_list.{h,cpp}.
//!
//! List of instantiations.
//!
//! eikon: `InstantiationVec` keeps its vector of terms only. Its inference id
//! and proof argument are set only for `--dump-instantiations-debug`, which
//! is expert, so safe mode never sets it, and its constructor's other
//! callers give the defaults (docs/porting.md, "Safe mode decides the
//! scope"); the printer leaves out the `:source` that prints them. The
//! `operator<<`s are `StreamOut`.

use crate::base::ostream::{StreamOut, ostream};
use crate::expr::node::Node;
use crate::printer::printer::Printer;

pub struct InstantiationVec {
    /// The vector of terms
    pub d_vec: Vec<Node>,
}

impl InstantiationVec {
    pub fn new(vec: &[Node]) -> Self {
        Self {
            d_vec: vec.to_vec(),
        }
    }
}

/// A list of instantiations for a quantified formula
#[derive(Default)]
pub struct InstantiationList {
    /// The quantified formula
    pub d_quant: Node,
    /// The instantiation list
    pub d_inst: Vec<InstantiationVec>,
}

impl InstantiationList {
    /// Initialize
    pub fn initialize(&mut self, q: &Node) {
        self.d_quant = q.clone();
    }
}

/// Print the instantiation list to stream out
impl StreamOut for InstantiationList {
    fn stream_out(&self, out: &mut dyn ostream) {
        <dyn Printer>::getPrinter(out).toStream_instantiationList(out, self);
    }
}

/// The list of skolemization for a quantified formula
pub struct SkolemList {
    /// The quantified formula
    pub d_quant: Node,
    /// The list of skolems for the quantified formula
    pub d_sks: Vec<Node>,
}

impl SkolemList {
    pub fn new(q: &Node, sks: &[Node]) -> Self {
        Self {
            d_quant: q.clone(),
            d_sks: sks.to_vec(),
        }
    }
}

/// Print the skolem list to stream out
impl StreamOut for SkolemList {
    fn stream_out(&self, out: &mut dyn ostream) {
        <dyn Printer>::getPrinter(out).toStream_skolemList(out, self);
    }
}
