//! Port of src/theory/bv/theory_bv_utils.{h,cpp}.
//!
//! Util functions for theory BV.
//!
//! eikon: cvc5's namespace `bv::utils` is the module `utils` here, which
//! `crate::theory::bv` re-exports.
//!
//! Ported: size/extract/extension accessors, isBvConstTerm, Boolean and BV
//! constant constructors, mkExtract, mkBit (the bit-blaster) and mkConcat, used by the evaluator,
//! UF rewriter, BV rewrite rules, enumerator and invertibility conditions. The
//! other utilities wait.
//! Of the overloads of `mkConst`, the two that take a size and a value are
//! one function, generic over the value, as `BitVector::new` is.

pub mod utils {
    use crate::Assert;
    use crate::Kind;
    use crate::expr::node::{Node, TNode};
    use crate::expr::node_manager::NodeManager;
    use crate::util::bitvector::{
        BitVector, BitVectorBit, BitVectorExtract, BitVectorRepeat, BitVectorSignExtend,
    };
    use crate::util::integer::Integer;
    use std::borrow::Borrow;

    pub fn getSize(node: &TNode) -> u32 {
        node.getType(None).getBitVectorSize()
    }

    pub fn getBit(node: &TNode, i: u32) -> bool {
        Assert!(i < getSize(node) && node.getKind() == Kind::CONST_BITVECTOR);
        *node.getConst::<BitVector>().extract(i, i).getValue() == 1u32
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

    pub fn isOnes(node: &TNode) -> bool {
        if !node.isConst() {
            return false;
        }
        node == &mkOnes(&node.getNodeManager(), getSize(node))
    }
    pub fn isZero(node: &TNode) -> bool {
        if !node.isConst() {
            return false;
        }
        node == &mkZero(&node.getNodeManager(), getSize(node))
    }
    pub fn isOne(node: &TNode) -> bool {
        if !node.isConst() {
            return false;
        }
        node == &mkOne(&node.getNodeManager(), getSize(node))
    }
    pub fn isPow2Const(node: &TNode, isNeg: &mut bool) -> u32 {
        if node.getKind() != Kind::CONST_BITVECTOR {
            return 0;
        }
        let bv = node.getConst::<BitVector>().clone();
        let p = bv.isPow2();
        if p != 0 {
            *isNeg = false;
            return p;
        }
        let p = (-bv).isPow2();
        if p != 0 {
            *isNeg = true;
            return p;
        }
        0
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

    pub fn mkMaxSigned(nm: &NodeManager, size: u32) -> Node {
        Assert!(size > 0);
        mkConst_bv(nm, &BitVector::mkMaxSigned(size))
    }

    /// Create bit-vector constant of given size and value.
    pub fn mkConst(nm: &NodeManager, size: u32, value: impl Into<Integer>) -> Node {
        nm.mkConst(&BitVector::new(size, value))
    }

    /// The overload taking an existing BitVector.
    pub fn mkConst_bv(nm: &NodeManager, value: &BitVector) -> Node {
        nm.mkConst(value)
    }

    /// The vector overload; sorting mutates its input as in cvc5.
    pub fn mkSortedNode(kind: Kind, children: &mut [Node]) -> Node {
        Assert!(matches!(
            kind,
            Kind::BITVECTOR_AND | Kind::BITVECTOR_OR | Kind::BITVECTOR_XOR
        ));
        Assert!(!children.is_empty());
        if children.len() == 1 {
            return children[0].clone();
        }
        children.sort();
        children[0].getNodeManager().mkNode(kind, &*children)
    }

    /// Construct an associative/commutative node, retaining a singleton.
    /// This template is defined in the upstream header.
    pub fn mkNaryNode<N: Borrow<TNode>>(nm: &NodeManager, k: Kind, nodes: &[N]) -> Node {
        Assert!(matches!(
            k,
            Kind::AND
                | Kind::OR
                | Kind::XOR
                | Kind::BITVECTOR_AND
                | Kind::BITVECTOR_OR
                | Kind::BITVECTOR_XOR
                | Kind::BITVECTOR_ADD
                | Kind::BITVECTOR_SUB
                | Kind::BITVECTOR_MULT
        ));
        if nodes.len() == 1 {
            return Node::from(nodes[0].borrow());
        }
        let children: Vec<TNode> = nodes.iter().map(|n| n.borrow().clone()).collect();
        nm.mkNode(k, children)
    }

    pub fn mkSignExtend(node: &TNode, amount: u32) -> Node {
        let nm = node.getNodeManager();
        let op = nm.mkConst(&BitVectorSignExtend::new(amount));
        nm.mkNode(&op, node)
    }
    pub fn mkExtract(node: &TNode, high: u32, low: u32) -> Node {
        let nm = node.getNodeManager();
        let extractOp = nm.mkConst(&BitVectorExtract::new(high, low));
        nm.mkNode(&extractOp, node)
    }
    /// Create extract node of bit-width 1 where the resulting node represents
    /// the bit at given index.
    pub fn mkBit(node: &TNode, index: u32) -> Node {
        let nm = node.getNodeManager();
        let bitOp = nm.mkConst(&BitVectorBit::new(index));
        nm.mkNode(&bitOp, node)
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

    pub fn mkRepeat(node: &TNode, repeat: u32) -> Node {
        Assert!(repeat != 0);
        let nm = node.getNodeManager();
        let rop = nm.mkConst(&BitVectorRepeat::new(repeat));
        nm.mkNode(&rop, node)
    }
}
