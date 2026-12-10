//! Port of src/theory/bv/theory_bv_utils.{h,cpp}.
//!
//! Util functions for theory BV.
//!
//! eikon: cvc5's namespace `bv::utils` is the module `utils` here, which
//! `crate::theory::bv` re-exports.
//!
//! Not yet ported: all but `getExtractHigh`, `getExtractLow` and `mkConst`,
//! which the evaluator and bit-vector enumerator use.
//! Of the overloads of `mkConst`, the two that take a size and a value are
//! one function, generic over the value, as `BitVector::new` is.

pub mod utils {
    use crate::expr::node::{Node, TNode};
    use crate::expr::node_manager::NodeManager;
    use crate::util::bitvector::{BitVector, BitVectorExtract};
    use crate::util::integer::Integer;

    pub fn getExtractHigh(node: &TNode) -> u32 {
        node.getOperator().getConst::<BitVectorExtract>().d_high
    }

    pub fn getExtractLow(node: &TNode) -> u32 {
        node.getOperator().getConst::<BitVectorExtract>().d_low
    }

    /// Create bit-vector constant of given size and value.
    pub fn mkConst(nm: &NodeManager, size: u32, value: impl Into<Integer>) -> Node {
        nm.mkConst(&BitVector::new(size, value))
    }
}
