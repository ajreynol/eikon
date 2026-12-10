//! Port of src/theory/bv/theory_bv_utils.{h,cpp}.
//!
//! Util functions for theory BV.
//!
//! eikon: cvc5's namespace `bv::utils` is the module `utils` here, which
//! `crate::theory::bv` re-exports.
//!
//! Ported: getSize, the extract indices, mkConst, mkZero, mkOne and mkExtract,
//! used by the evaluator, UF rewriter and enumerator. The other utilities wait.
//! Of the overloads of `mkConst`, the two that take a size and a value are
//! one function, generic over the value, as `BitVector::new` is.

pub mod utils {
    use crate::Assert;
    use crate::expr::node::{Node, TNode};
    use crate::expr::node_manager::NodeManager;
    use crate::util::bitvector::{BitVector, BitVectorExtract};
    use crate::util::integer::Integer;

    pub fn getSize(node: &TNode) -> u32 {
        node.getType(None).getBitVectorSize()
    }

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

    pub fn mkZero(nm: &NodeManager, size: u32) -> Node {
        Assert!(size > 0);
        mkConst(nm, size, 0u32)
    }
    pub fn mkOne(nm: &NodeManager, size: u32) -> Node {
        Assert!(size > 0);
        mkConst(nm, size, 1u32)
    }
    pub fn mkExtract(node: &TNode, high: u32, low: u32) -> Node {
        let nm = node.getNodeManager();
        let extractOp = nm.mkConst(&BitVectorExtract::new(high, low));
        nm.mkNode(&extractOp, node)
    }
}
