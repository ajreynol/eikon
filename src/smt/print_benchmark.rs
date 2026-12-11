//! Port of src/smt/print_benchmark.{h,cpp}.
//!
//! Print benchmark utility.
//!
//! Only `markNoPrint`, used by quantifier attributes, is ported so far.

use crate::attribute;
use crate::expr::node::Node;

struct BenchmarkNoPrintAttributeId;
attribute!(BenchmarkNoPrintAttribute = Attribute<BenchmarkNoPrintAttributeId, bool>);

pub struct PrintBenchmark;

impl PrintBenchmark {
    /// Mark a symbol that should be excluded from benchmark outputs.
    pub fn markNoPrint(sym: &Node) {
        sym.setAttribute(BenchmarkNoPrintAttribute, true);
    }
}
