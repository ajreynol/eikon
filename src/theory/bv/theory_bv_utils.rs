//! Port of src/theory/bv/theory_bv_utils.{h,cpp}.
//!
//! Util functions for theory BV.
//!
//! eikon: cvc5's namespace `bv::utils` is the module `utils` here, which
//! `crate::theory::bv` re-exports.
//!
//! Ported: size/extract/extension accessors, isBvConstTerm, Boolean and BV
//! constant constructors, mkExtract and vector mkConcat, used by the evaluator,
//! UF rewriter, BV rewrite rules and enumerator. The other utilities wait.
//! Of the overloads of `mkConst`, the two that take a size and a value are
//! one function, generic over the value, as `BitVector::new` is.

pub mod utils {
    use crate::Assert;
    use crate::Kind;
    use crate::expr::node::{Node, TNode};
    use crate::expr::node_manager::NodeManager;
    use crate::util::bitvector::{BitVector, BitVectorExtract, BitVectorSignExtend};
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

    pub fn getSignExtendAmount(node: &TNode) -> u32 {
        node.getOperator()
            .getConst::<BitVectorSignExtend>()
            .d_signExtendAmount
    }

    pub fn isBvConstTerm(node: &TNode) -> bool {
        if node.getNumChildren() == 0 {
            return node.isConst();
        }
        node.begin().all(TNode::isConst)
    }

    pub fn mkTrue(nm: &NodeManager) -> Node {
        nm.mkConst(&true)
    }
    pub fn mkFalse(nm: &NodeManager) -> Node {
        nm.mkConst(&false)
    }

    pub fn mkZero(nm: &NodeManager, size: u32) -> Node {
        Assert!(size > 0);
        mkConst(nm, size, 0u32)
    }
    pub fn mkOne(nm: &NodeManager, size: u32) -> Node {
        Assert!(size > 0);
        mkConst(nm, size, 1u32)
    }

    pub fn mkOnes(nm: &NodeManager, size: u32) -> Node {
        Assert!(size > 0);
        mkConst_bv(nm, &BitVector::mkOnes(size))
    }

    pub fn mkMinSigned(nm: &NodeManager, size: u32) -> Node {
        Assert!(size > 0);
        mkConst_bv(nm, &BitVector::mkMinSigned(size))
    }

    /// Create bit-vector constant of given size and value.
    pub fn mkConst(nm: &NodeManager, size: u32, value: impl Into<Integer>) -> Node {
        nm.mkConst(&BitVector::new(size, value))
    }

    /// The overload taking an existing BitVector.
    pub fn mkConst_bv(nm: &NodeManager, value: &BitVector) -> Node {
        nm.mkConst(value)
    }
    pub fn mkExtract(node: &TNode, high: u32, low: u32) -> Node {
        let nm = node.getNodeManager();
        let extractOp = nm.mkConst(&BitVectorExtract::new(high, low));
        nm.mkNode(&extractOp, node)
    }

    /// The two-node overload.
    pub fn mkConcat_pair(t1: &TNode, t2: &TNode) -> Node {
        t1.getNodeManager().mkNode(Kind::BITVECTOR_CONCAT, (t1, t2))
    }

    /// The vector overload, returning its only child for a singleton.
    pub fn mkConcat(children: &[Node]) -> Node {
        if children.len() > 1 {
            children[0]
                .getNodeManager()
                .mkNode(Kind::BITVECTOR_CONCAT, children)
        } else {
            children[0].clone()
        }
    }
}
