//! Port of src/theory/bv/theory_bv_rewrite_rules_simplification.h.
//!
//! BV simplification specializations. Tracing and commented-out code are
//! omitted. BvIteConstChildren and the XOR cleanup rules retain the upstream
//! calling conditions: equal ITE branches and constant-only XORs are handled
//! by earlier normalization rules before these rules run.

use super::theory_bv_rewrite_rules::*;
use super::utils;
use crate::expr::node::{Node, TNode};
use crate::expr::node_builder::NodeBuilder;
use crate::{
    Assert, BitVector, BitVectorBit, BitVectorSignExtend, BitVectorZeroExtend, IntToBitVector,
    Integer, Kind, Rational, Unhandled,
};

impl RewriteRuleImplementation for RewriteRule<{ BitConst as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_BIT && node[0].isConst()
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let pos = node.getOperator().getConst::<BitVectorBit>().d_bitIndex;
        if utils::getBit(&node[0], pos) {
            utils::mkTrue(&nm)
        } else {
            utils::mkFalse(&nm)
        }
    }
}

impl RewriteRuleImplementation for RewriteRule<{ BvIteConstCond as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_ITE && node[0].isConst()
    }
    fn apply(node: &TNode) -> Node {
        Node::from(&node[if utils::isZero(&node[0]) { 2 } else { 1 }])
    }
}

impl RewriteRuleImplementation for RewriteRule<{ BvIteEqualChildren as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_ITE && node[1] == node[2]
    }
    fn apply(node: &TNode) -> Node {
        Node::from(&node[1])
    }
}

impl RewriteRuleImplementation for RewriteRule<{ BvIteConstChildren as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_ITE
            && utils::getSize(&node[1]) == 1
            && node[1].isConst()
            && node[2].isConst()
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        // This rule is called only after BvIteEqualChildren reaches a fixpoint,
        // as required by TheoryBVRewriter::RewriteITEBv at the pin.
        if utils::isOne(&node[1]) && utils::isZero(&node[2]) {
            return Node::from(&node[0]);
        }
        Assert!(utils::isZero(&node[1]) && utils::isOne(&node[2]));
        nm.mkNode(Kind::BITVECTOR_NOT, &node[0])
    }
}

impl RewriteRuleImplementation for RewriteRule<{ BvIteEqualCond as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_ITE
            && ((node[1].getKind() == Kind::BITVECTOR_ITE && node[0] == node[1][0])
                || (node[2].getKind() == Kind::BITVECTOR_ITE && node[0] == node[2][0]))
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let t0 = if node[1].getKind() == Kind::BITVECTOR_ITE && node[0] == node[1][0] {
            &node[1][1]
        } else {
            &node[1]
        };
        let e1 = if node[2].getKind() == Kind::BITVECTOR_ITE && node[0] == node[2][0] {
            &node[2][2]
        } else {
            &node[2]
        };
        nm.mkNode(Kind::BITVECTOR_ITE, (&node[0], t0, e1))
    }
}

impl RewriteRuleImplementation for RewriteRule<{ BvIteMergeThenIf as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_ITE
            && node[1].getKind() == Kind::BITVECTOR_ITE
            && node[1][1] == node[2]
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        Assert!(node[1].getKind() == Kind::BITVECTOR_ITE);
        let cond = nm.mkNode(
            Kind::BITVECTOR_AND,
            (&node[0], nm.mkNode(Kind::BITVECTOR_NOT, &node[1][0])),
        );
        nm.mkNode(Kind::BITVECTOR_ITE, (&cond, &node[1][2], &node[2]))
    }
}

impl RewriteRuleImplementation for RewriteRule<{ BvIteMergeElseIf as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_ITE
            && node[1].getKind() == Kind::BITVECTOR_ITE
            && node[1][2] == node[2]
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        Assert!(node[1].getKind() == Kind::BITVECTOR_ITE);
        let cond = nm.mkNode(Kind::BITVECTOR_AND, (&node[0], &node[1][0]));
        nm.mkNode(Kind::BITVECTOR_ITE, (&cond, &node[1][1], &node[2]))
    }
}

impl RewriteRuleImplementation for RewriteRule<{ BvIteMergeThenElse as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_ITE
            && node[2].getKind() == Kind::BITVECTOR_ITE
            && node[1] == node[2][1]
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        Assert!(node[2].getKind() == Kind::BITVECTOR_ITE);
        let cond = nm.mkNode(
            Kind::BITVECTOR_AND,
            (
                nm.mkNode(Kind::BITVECTOR_NOT, &node[0]),
                nm.mkNode(Kind::BITVECTOR_NOT, &node[2][0]),
            ),
        );
        nm.mkNode(Kind::BITVECTOR_ITE, (&cond, &node[2][2], &node[1]))
    }
}

impl RewriteRuleImplementation for RewriteRule<{ BvIteMergeElseElse as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_ITE
            && node[2].getKind() == Kind::BITVECTOR_ITE
            && node[1] == node[2][2]
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        Assert!(node[2].getKind() == Kind::BITVECTOR_ITE);
        let cond = nm.mkNode(
            Kind::BITVECTOR_AND,
            (nm.mkNode(Kind::BITVECTOR_NOT, &node[0]), &node[2][0]),
        );
        nm.mkNode(Kind::BITVECTOR_ITE, (&cond, &node[2][1], &node[1]))
    }
}

impl RewriteRuleImplementation for RewriteRule<{ BvComp as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_COMP
            && utils::getSize(&node[0]) == 1
            && (node[0].isConst() || node[1].isConst())
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        if node[0].isConst() {
            return if utils::isZero(&node[0]) {
                nm.mkNode(Kind::BITVECTOR_NOT, &node[1])
            } else {
                Node::from(&node[1])
            };
        }
        if utils::isZero(&node[1]) {
            nm.mkNode(Kind::BITVECTOR_NOT, &node[0])
        } else {
            Node::from(&node[0])
        }
    }
}

impl RewriteRuleImplementation for RewriteRule<{ ShlByConst as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_SHL && node[1].getKind() == Kind::CONST_BITVECTOR
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let amount = node[1].getConst::<BitVector>().toInteger();
        if amount == 0 {
            return Node::from(&node[0]);
        }
        let a = &node[0];
        let size = utils::getSize(a);
        if amount >= size {
            return utils::mkZero(&nm, size);
        }
        Assert!(amount < Integer::from(1).multiplyByPow2(32));
        let uint32_amount = amount.toUnsignedInt();
        let left = utils::mkExtract(a, size - 1 - uint32_amount, 0);
        let right = utils::mkZero(&nm, uint32_amount);
        utils::mkConcat_pair(&left, &right)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ LshrByConst as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_LSHR && node[1].getKind() == Kind::CONST_BITVECTOR
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let amount = node[1].getConst::<BitVector>().toInteger();
        if amount == 0 {
            return Node::from(&node[0]);
        }
        let a = &node[0];
        let size = utils::getSize(a);
        if amount >= size {
            return utils::mkZero(&nm, size);
        }
        Assert!(amount < Integer::from(1).multiplyByPow2(32));
        let uint32_amount = amount.toUnsignedInt();
        let right = utils::mkExtract(a, size - 1, uint32_amount);
        let left = utils::mkZero(&nm, uint32_amount);
        utils::mkConcat_pair(&left, &right)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ AshrByConst as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_ASHR && node[1].getKind() == Kind::CONST_BITVECTOR
    }
    fn apply(node: &TNode) -> Node {
        let amount = node[1].getConst::<BitVector>().toInteger();
        if amount == 0 {
            return Node::from(&node[0]);
        }
        let a = &node[0];
        let size = utils::getSize(a);
        let sign_bit = utils::mkExtract(a, size - 1, size - 1);
        if amount >= size {
            return utils::mkRepeat(&sign_bit, size);
        }
        Assert!(amount < Integer::from(1).multiplyByPow2(32));
        let uint32_amount = amount.toUnsignedInt();
        if uint32_amount == 0 {
            return Node::from(a);
        }
        let left = utils::mkRepeat(&sign_bit, uint32_amount);
        let right = utils::mkExtract(a, size - 1, uint32_amount);
        utils::mkConcat_pair(&left, &right)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ AndOrXorConcatPullUp as u32 }> {
    fn applies(node: &TNode) -> bool {
        if !matches!(
            node.getKind(),
            Kind::BITVECTOR_AND | Kind::BITVECTOR_OR | Kind::BITVECTOR_XOR
        ) {
            return false;
        }
        let mut n = Node::null();
        for c in node {
            if c.getKind() == Kind::BITVECTOR_CONCAT {
                for cc in c {
                    if cc.isConst() {
                        n = Node::from(cc);
                        break;
                    }
                }
                break;
            }
        }
        if n.isNull() {
            return false;
        }
        utils::isZero(&n) || utils::isOne(&n) || utils::isOnes(&n)
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let kind = node.getKind();
        let mut concat = Node::null();
        let mut y = Node::null();
        let mut z = Node::null();
        let mut c = Node::null();
        let mut xb = NodeBuilder::new(&nm, Some(kind));
        let mut yb = NodeBuilder::new(&nm, Some(Kind::BITVECTOR_CONCAT));
        let mut zb = NodeBuilder::new(&nm, Some(Kind::BITVECTOR_CONCAT));
        let mut res = NodeBuilder::new(&nm, Some(Kind::BITVECTOR_CONCAT));
        for child in node {
            if concat.isNull() && child.getKind() == Kind::BITVECTOR_CONCAT {
                concat = Node::from(child);
            } else {
                let _ = &mut xb << child;
            }
        }
        let x = if xb.getNumChildren() > 1 {
            xb.constructNode()
        } else {
            Node::from(&xb[0])
        };
        for child in &concat {
            if c.isNull() {
                if utils::isZero(child) || utils::isOne(child) || utils::isOnes(child) {
                    c = Node::from(child);
                } else {
                    let _ = &mut yb << child;
                }
            } else {
                let _ = &mut zb << child;
            }
        }
        Assert!(!c.isNull());
        Assert!(yb.getNumChildren() != 0 || zb.getNumChildren() != 0);
        let nc = yb.getNumChildren();
        if nc > 0 {
            y = if nc > 1 {
                yb.constructNode()
            } else {
                Node::from(&yb[0])
            };
        }
        let nc = zb.getNumChildren();
        if nc > 0 {
            z = if nc > 1 {
                zb.constructNode()
            } else {
                Node::from(&zb[0])
            };
        }
        let m = utils::getSize(&x);
        #[cfg(feature = "assertions")]
        let n = utils::getSize(&c);
        let my = if y.isNull() { 0 } else { utils::getSize(&y) };
        let mz = if z.isNull() { 0 } else { utils::getSize(&z) };
        #[cfg(feature = "assertions")]
        Assert!(mz == m - my - n);
        Assert!(my != 0 || mz != 0);
        if my != 0 {
            let _ = &mut res << &nm.mkNode(kind, (utils::mkExtract(&x, m - 1, m - my), &y));
        }
        let _ = &mut res << &nm.mkNode(kind, (utils::mkExtract(&x, m - my - 1, mz), &c));
        if mz != 0 {
            let _ = &mut res << &nm.mkNode(kind, (utils::mkExtract(&x, mz - 1, 0), &z));
        }
        res.constructNode()
    }
}

impl RewriteRuleImplementation for RewriteRule<{ XorOnes as u32 }> {
    fn applies(node: &TNode) -> bool {
        if node.getKind() != Kind::BITVECTOR_XOR {
            return false;
        }
        let c = utils::mkOnes(&node.getNodeManager(), utils::getSize(node));
        node.begin().any(|n| n == &c)
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let ones = utils::mkOnes(&nm, utils::getSize(node));
        let mut children = Vec::new();
        let mut found_ones = false;
        // XorSimplify has already handled constant-only inputs.
        for child in node {
            if child == &ones {
                found_ones = !found_ones;
            } else {
                children.push(Node::from(child));
            }
        }
        let mut result = utils::mkNaryNode(&nm, Kind::BITVECTOR_XOR, &children);
        if found_ones {
            result = nm.mkNode(Kind::BITVECTOR_NOT, result);
        }
        result
    }
}

impl RewriteRuleImplementation for RewriteRule<{ XorZero as u32 }> {
    fn applies(node: &TNode) -> bool {
        if node.getKind() != Kind::BITVECTOR_XOR {
            return false;
        }
        let c = utils::mkZero(&node.getNodeManager(), utils::getSize(node));
        node.begin().any(|n| n == &c)
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let mut children = Vec::new();
        let zero = utils::mkConst(&nm, utils::getSize(node), 0);
        // XorSimplify has already handled constant-only inputs.
        for child in node {
            if child != &zero {
                children.push(Node::from(child));
            }
        }
        utils::mkNaryNode(&nm, Kind::BITVECTOR_XOR, &children)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ NotIdemp as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_NOT && node[0].getKind() == Kind::BITVECTOR_NOT
    }
    fn apply(node: &TNode) -> Node {
        let mut ret = Node::from(&node[0][0]);
        while ret.getKind() == Kind::BITVECTOR_NOT && ret[0].getKind() == Kind::BITVECTOR_NOT {
            ret = Node::from(&ret[0][0]);
        }
        ret
    }
}

impl RewriteRuleImplementation for RewriteRule<{ UltZero as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_ULT
            && (utils::isZero(&node[0]) || utils::isZero(&node[1]))
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        if utils::isZero(&node[1]) {
            return utils::mkFalse(&nm);
        }
        nm.mkNode(
            Kind::DISTINCT,
            (utils::mkZero(&nm, utils::getSize(&node[0])), &node[1]),
        )
    }
}

impl RewriteRuleImplementation for RewriteRule<{ UltOne as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_ULT && utils::isOne(&node[1])
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        nm.mkNode(
            Kind::EQUAL,
            (&node[0], utils::mkZero(&nm, utils::getSize(&node[0]))),
        )
    }
}

impl RewriteRuleImplementation for RewriteRule<{ UltOnes as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_ULT
            && (utils::isOnes(&node[0]) || utils::isOnes(&node[1]))
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        if utils::isOnes(&node[1]) {
            return nm.mkNode(
                Kind::DISTINCT,
                (&node[0], utils::mkOnes(&nm, utils::getSize(&node[1]))),
            );
        }
        nm.mkConst(&false)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ UltSelf as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_ULT && node[1] == node[0]
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        utils::mkFalse(&nm)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ UleZero as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_ULE
            && node[1] == utils::mkZero(&node.getNodeManager(), utils::getSize(&node[0]))
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        nm.mkNode(Kind::EQUAL, (&node[0], &node[1]))
    }
}

impl RewriteRuleImplementation for RewriteRule<{ UleSelf as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_ULE && node[1] == node[0]
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        utils::mkTrue(&nm)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ ZeroUle as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_ULE
            && node[0] == utils::mkZero(&node.getNodeManager(), utils::getSize(&node[0]))
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        utils::mkTrue(&nm)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ UleMax as u32 }> {
    fn applies(node: &TNode) -> bool {
        if node.getKind() != Kind::BITVECTOR_ULE {
            return false;
        }
        let size = utils::getSize(&node[0]);
        node.getKind() == Kind::BITVECTOR_ULE
            && node[1] == utils::mkOnes(&node.getNodeManager(), size)
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        utils::mkTrue(&nm)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ SltSelf as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_SLT && node[1] == node[0]
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        utils::mkFalse(&nm)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ MultPow2 as u32 }> {
    fn applies(node: &TNode) -> bool {
        if node.getKind() != Kind::BITVECTOR_MULT {
            return false;
        }
        for cn in node {
            let mut cIsNeg = false;
            if utils::isPow2Const(cn, &mut cIsNeg) != 0 {
                return true;
            }
        }
        false
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let size = utils::getSize(node);
        let mut children = Vec::new();
        let mut exponent = 0u32;
        let mut isNeg = false;
        for cn in node {
            let mut cIsNeg = false;
            let exp = utils::isPow2Const(cn, &mut cIsNeg);
            if exp != 0 {
                exponent = exponent.wrapping_add(exp - 1);
                if cIsNeg {
                    isNeg = !isNeg;
                }
            } else {
                children.push(Node::from(cn));
            }
        }
        if exponent >= size {
            return utils::mkZero(&nm, size);
        }
        let mut a = if children.is_empty() {
            utils::mkOne(&nm, size)
        } else {
            utils::mkNaryNode(&nm, Kind::BITVECTOR_MULT, &children)
        };
        if isNeg && size > 1 {
            a = nm.mkNode(Kind::BITVECTOR_NEG, a);
        }
        if exponent == 0 {
            return a;
        }
        let extract = utils::mkExtract(&a, size - exponent - 1, 0);
        let zeros = utils::mkConst(&nm, exponent, 0);
        utils::mkConcat_pair(&extract, &zeros)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ ExtractMultLeadingBit as u32 }> {
    fn applies(node: &TNode) -> bool {
        if node.getKind() != Kind::BITVECTOR_EXTRACT {
            return false;
        }
        let low = utils::getExtractLow(node);
        let node = &node[0];
        if node.getKind() != Kind::BITVECTOR_MULT
            || node.getNumChildren() != 2
            || utils::getSize(node) <= 64
        {
            return false;
        }
        if node[0].getKind() != Kind::BITVECTOR_CONCAT
            || node[1].getKind() != Kind::BITVECTOR_CONCAT
            || !node[0][0].isConst()
            || !node[1][0].isConst()
        {
            return false;
        }
        let n = utils::getSize(node);
        let int1 = node[0][0].getConst::<BitVector>().toInteger();
        let int2 = node[1][0].getConst::<BitVector>().toInteger();
        let int1_size = utils::getSize(&node[0][0]);
        let int2_size = utils::getSize(&node[1][0]);
        let zeroes1 = if int1.isZero() {
            int1_size
        } else {
            int1_size - int1.length() as u32
        };
        let zeroes2 = if int2.isZero() {
            int2_size
        } else {
            int2_size - int2.length() as u32
        };
        let k = n
            .wrapping_mul(2)
            .wrapping_sub(zeroes1.wrapping_add(zeroes2));
        k <= low
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        utils::mkConst(&nm, utils::getSize(node), 0)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ NegIdemp as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_NEG && node[0].getKind() == Kind::BITVECTOR_NEG
    }
    fn apply(node: &TNode) -> Node {
        Node::from(&node[0][0])
    }
}

impl RewriteRuleImplementation for RewriteRule<{ UdivPow2 as u32 }> {
    fn applies(node: &TNode) -> bool {
        let mut isNeg = false;
        if node.getKind() == Kind::BITVECTOR_UDIV && utils::isPow2Const(&node[1], &mut isNeg) != 0 {
            return !isNeg;
        }
        false
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let size = utils::getSize(node);
        let a = &node[0];
        let mut isNeg = false;
        let power = utils::isPow2Const(&node[1], &mut isNeg) - 1;
        let mut ret = if power == 0 {
            Node::from(a)
        } else {
            let extract = utils::mkExtract(a, size - 1, power);
            let zeros = utils::mkConst(&nm, power, 0);
            nm.mkNode(Kind::BITVECTOR_CONCAT, (&zeros, &extract))
        };
        if isNeg && size > 1 {
            ret = nm.mkNode(Kind::BITVECTOR_NEG, ret);
        }
        ret
    }
}

impl RewriteRuleImplementation for RewriteRule<{ UdivZero as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_UDIV
            && node[1] == utils::mkConst(&node.getNodeManager(), utils::getSize(node), 0)
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        utils::mkOnes(&nm, utils::getSize(node))
    }
}

impl RewriteRuleImplementation for RewriteRule<{ UdivOne as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_UDIV
            && node[1] == utils::mkConst(&node.getNodeManager(), utils::getSize(node), 1)
    }
    fn apply(node: &TNode) -> Node {
        Node::from(&node[0])
    }
}

impl RewriteRuleImplementation for RewriteRule<{ UremPow2 as u32 }> {
    fn applies(node: &TNode) -> bool {
        let mut isNeg = false;
        if node.getKind() == Kind::BITVECTOR_UREM && utils::isPow2Const(&node[1], &mut isNeg) != 0 {
            return !isNeg;
        }
        false
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let a = &node[0];
        let mut isNeg = false;
        let power = utils::isPow2Const(&node[1], &mut isNeg) - 1;
        if power == 0 {
            utils::mkZero(&nm, utils::getSize(node))
        } else {
            let extract = utils::mkExtract(a, power - 1, 0);
            let zeros = utils::mkZero(&nm, utils::getSize(node) - power);
            nm.mkNode(Kind::BITVECTOR_CONCAT, (&zeros, &extract))
        }
    }
}

impl RewriteRuleImplementation for RewriteRule<{ UremOne as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_UREM
            && node[1] == utils::mkConst(&node.getNodeManager(), utils::getSize(node), 1)
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        utils::mkConst(&nm, utils::getSize(node), 0)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ UremSelf as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_UREM && node[0] == node[1]
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        utils::mkConst(&nm, utils::getSize(node), 0)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ ShiftZero as u32 }> {
    fn applies(node: &TNode) -> bool {
        matches!(
            node.getKind(),
            Kind::BITVECTOR_SHL | Kind::BITVECTOR_LSHR | Kind::BITVECTOR_ASHR
        ) && node[0] == utils::mkConst(&node.getNodeManager(), utils::getSize(node), 0)
    }
    fn apply(node: &TNode) -> Node {
        Node::from(&node[0])
    }
}

impl RewriteRuleImplementation for RewriteRule<{ UgtUrem as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_UGT
            && node[0].getKind() == Kind::BITVECTOR_UREM
            && node[0][1] == node[1]
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let t = &node[0][0];
        let x = &node[1];
        let zero = utils::mkConst(&nm, utils::getSize(x), 0);
        nm.mkNode(
            Kind::AND,
            (x.eqNode(&zero), nm.mkNode(Kind::BITVECTOR_UGT, (t, &zero))),
        )
    }
}

impl RewriteRuleImplementation for RewriteRule<{ MergeSignExtend as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_SIGN_EXTEND
            && matches!(
                node[0].getKind(),
                Kind::BITVECTOR_SIGN_EXTEND | Kind::BITVECTOR_ZERO_EXTEND
            )
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let amount1 = node
            .getOperator()
            .getConst::<BitVectorSignExtend>()
            .d_signExtendAmount;
        if node[0].getKind() == Kind::BITVECTOR_ZERO_EXTEND {
            let amount2 = node[0]
                .getOperator()
                .getConst::<BitVectorZeroExtend>()
                .d_zeroExtendAmount;
            if amount2 == 0 {
                let mut nb = NodeBuilder::new(&nm, Some(Kind::BITVECTOR_SIGN_EXTEND));
                let op = nm.mkConst(&BitVectorSignExtend::new(amount1));
                let _ = &mut nb << &op << &node[0][0];
                return nb.constructNode();
            }
            let mut nb = NodeBuilder::new(&nm, Some(Kind::BITVECTOR_ZERO_EXTEND));
            let op = nm.mkConst(&BitVectorZeroExtend::new(amount1.wrapping_add(amount2)));
            let _ = &mut nb << &op << &node[0][0];
            return nb.constructNode();
        }
        Assert!(node[0].getKind() == Kind::BITVECTOR_SIGN_EXTEND);
        let amount2 = node[0]
            .getOperator()
            .getConst::<BitVectorSignExtend>()
            .d_signExtendAmount;
        utils::mkSignExtend(&node[0][0], amount1.wrapping_add(amount2))
    }
}

impl RewriteRuleImplementation for RewriteRule<{ SignExtendEqConst as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::EQUAL
            && ((node[0].getKind() == Kind::BITVECTOR_SIGN_EXTEND && node[1].isConst())
                || (node[1].getKind() == Kind::BITVECTOR_SIGN_EXTEND && node[0].isConst()))
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let (t, c) = if node[0].getKind() == Kind::BITVECTOR_SIGN_EXTEND {
            (&node[0][0], &node[1])
        } else {
            (&node[1][0], &node[0])
        };
        let pos_msb_t = utils::getSize(t) - 1;
        let c_hi = c
            .getConst::<BitVector>()
            .extract(utils::getSize(c) - 1, pos_msb_t);
        let c_lo = c.getConst::<BitVector>().extract(pos_msb_t, 0);
        let zero = BitVector::new(c_hi.getSize(), 0);
        if c_hi == zero || c_hi == !zero {
            return nm.mkNode(Kind::EQUAL, (t, utils::mkConst_bv(&nm, &c_lo)));
        }
        utils::mkFalse(&nm)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ ZeroExtendUltConst as u32 }> {
    fn applies(node: &TNode) -> bool {
        if node.getKind() == Kind::BITVECTOR_ULT
            && ((node[0].getKind() == Kind::BITVECTOR_ZERO_EXTEND && node[1].isConst())
                || (node[1].getKind() == Kind::BITVECTOR_ZERO_EXTEND && node[0].isConst()))
        {
            let (t, c) = if node[0].getKind() == Kind::BITVECTOR_ZERO_EXTEND {
                (&node[0][0], &node[1])
            } else {
                (&node[1][0], &node[0])
            };
            let tSize = utils::getSize(t);
            let cSize = utils::getSize(c);
            if tSize == cSize {
                return false;
            }
            let c_hi = c.getConst::<BitVector>().extract(cSize - 1, tSize);
            let zero = BitVector::new(c_hi.getSize(), 0);
            return c_hi == zero;
        }
        false
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let is_lhs = node[0].getKind() == Kind::BITVECTOR_ZERO_EXTEND;
        let (t, c) = if is_lhs {
            (&node[0][0], &node[1])
        } else {
            (&node[1][0], &node[0])
        };
        let c_lo = utils::mkConst_bv(
            &nm,
            &c.getConst::<BitVector>().extract(utils::getSize(t) - 1, 0),
        );
        if is_lhs {
            nm.mkNode(Kind::BITVECTOR_ULT, (t, &c_lo))
        } else {
            nm.mkNode(Kind::BITVECTOR_ULT, (&c_lo, t))
        }
    }
}

impl RewriteRuleImplementation for RewriteRule<{ SignExtendUltConst as u32 }> {
    fn applies(node: &TNode) -> bool {
        if node.getKind() == Kind::BITVECTOR_ULT
            && ((node[0].getKind() == Kind::BITVECTOR_SIGN_EXTEND && node[1].isConst())
                || (node[1].getKind() == Kind::BITVECTOR_SIGN_EXTEND && node[0].isConst()))
        {
            let is_lhs = node[0].getKind() == Kind::BITVECTOR_SIGN_EXTEND;
            let (x, c) = if is_lhs {
                (&node[0][0], &node[1])
            } else {
                (&node[1][0], &node[0])
            };
            let bv_c = c.getConst::<BitVector>().clone();
            let size_c = utils::getSize(c);
            let msb_x_pos = utils::getSize(x) - 1;
            let mut bv_msb_x = BitVector::new_size(size_c);
            bv_msb_x.setBit(msb_x_pos, true);
            let bv_upper_bits =
                (!BitVector::new_size(size_c)).leftShift(&BitVector::new(size_c, msb_x_pos));
            return (is_lhs
                && (bv_c <= bv_msb_x
                    || bv_c >= bv_upper_bits
                    || (bv_msb_x < bv_c && bv_c <= bv_upper_bits)))
                || (!is_lhs
                    && (bv_c < bv_msb_x
                        || bv_c >= !bv_msb_x.clone()
                        || (!bv_upper_bits <= bv_c && bv_c <= !bv_msb_x)));
        }
        false
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let is_lhs = node[0].getKind() == Kind::BITVECTOR_SIGN_EXTEND;
        let (x, c) = if is_lhs {
            (&node[0][0], &node[1])
        } else {
            (&node[1][0], &node[0])
        };
        let bv_c = c.getConst::<BitVector>().clone();
        let size_c = utils::getSize(c);
        let msb_x_pos = utils::getSize(x) - 1;
        let c_lo = utils::mkConst_bv(&nm, &bv_c.extract(msb_x_pos, 0));
        let mut bv_msb_x = BitVector::new_size(size_c);
        bv_msb_x.setBit(msb_x_pos, true);
        let bv_upper_bits =
            (!BitVector::new_size(size_c)).leftShift(&BitVector::new(size_c, msb_x_pos));
        if is_lhs {
            if bv_msb_x < bv_c && bv_c <= bv_upper_bits {
                let msb_x = utils::mkExtract(x, msb_x_pos, msb_x_pos);
                return nm.mkNode(Kind::EQUAL, (msb_x, utils::mkZero(&nm, 1)));
            }
            Assert!(bv_c <= bv_msb_x || bv_c >= bv_upper_bits);
            return nm.mkNode(Kind::BITVECTOR_ULT, (x, &c_lo));
        }
        if !bv_upper_bits.clone() <= bv_c && bv_c <= !bv_msb_x.clone() {
            let msb_x = utils::mkExtract(x, msb_x_pos, msb_x_pos);
            return nm.mkNode(Kind::EQUAL, (msb_x, utils::mkOne(&nm, 1)));
        }
        Assert!(bv_c < bv_msb_x || bv_c >= !bv_msb_x);
        nm.mkNode(Kind::BITVECTOR_ULT, (&c_lo, x))
    }
}

impl RewriteRuleImplementation for RewriteRule<{ IneqElimConversion as u32 }> {
    fn applies(node: &TNode) -> bool {
        let k = node.getKind();
        if matches!(
            k,
            Kind::BITVECTOR_ULT | Kind::BITVECTOR_ULE | Kind::BITVECTOR_UGT | Kind::BITVECTOR_UGE
        ) {
            for nc in node {
                if !matches!(nc.getKind(), Kind::INT_TO_BITVECTOR | Kind::CONST_BITVECTOR) {
                    return false;
                }
            }
            return true;
        }
        false
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let mut children = Vec::new();
        for nc in node {
            if nc.getKind() == Kind::INT_TO_BITVECTOR {
                let bvSize = nc.getOperator().getConst::<IntToBitVector>().d_size;
                let w = nm.mkConstInt(&Rational::from(Integer::from(2).pow(bvSize)));
                children.push(nm.mkNode(Kind::INTS_MODULUS, (&nc[0], &w)));
            } else {
                Assert!(nc.getKind() == Kind::CONST_BITVECTOR);
                children.push(nm.mkNode(Kind::BITVECTOR_UBV_TO_INT, nc));
            }
        }
        let arithKind = match node.getKind() {
            Kind::BITVECTOR_ULT => Kind::LT,
            Kind::BITVECTOR_ULE => Kind::LEQ,
            Kind::BITVECTOR_UGT => Kind::GT,
            Kind::BITVECTOR_UGE => Kind::GEQ,
            _ => {
                Unhandled!("Unknown kind for IneqElimConversion {}", node.toString());
            }
        };
        nm.mkNode(arithKind, children)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ MultSlice as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_MULT
            && node.getNumChildren() == 2
            && utils::getSize(&node[0]).is_multiple_of(2)
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let bitwidth = utils::getSize(&node[0]);
        let zeros = utils::mkConst(&nm, bitwidth / 2, 0);
        let a = &node[0];
        let bottom_a = utils::mkExtract(a, bitwidth / 2 - 1, 0);
        let top_a = utils::mkExtract(a, bitwidth - 1, bitwidth / 2);
        let b = &node[1];
        let bottom_b = utils::mkExtract(b, bitwidth / 2 - 1, 0);
        let top_b = utils::mkExtract(b, bitwidth - 1, bitwidth / 2);
        let term1 = nm.mkNode(
            Kind::BITVECTOR_MULT,
            (
                nm.mkNode(Kind::BITVECTOR_CONCAT, (&zeros, &bottom_a)),
                nm.mkNode(Kind::BITVECTOR_CONCAT, (&zeros, &bottom_b)),
            ),
        );
        let term2 = nm.mkNode(
            Kind::BITVECTOR_CONCAT,
            (nm.mkNode(Kind::BITVECTOR_MULT, (&top_b, &bottom_a)), &zeros),
        );
        let term3 = nm.mkNode(
            Kind::BITVECTOR_CONCAT,
            (nm.mkNode(Kind::BITVECTOR_MULT, (&top_a, &bottom_b)), &zeros),
        );
        nm.mkNode(Kind::BITVECTOR_ADD, (&term1, &term2, &term3))
    }
}

impl RewriteRuleImplementation for RewriteRule<{ UltAddOne as u32 }> {
    fn applies(node: &TNode) -> bool {
        if node.getKind() != Kind::BITVECTOR_ULT {
            return false;
        }
        let y1 = &node[1];
        if y1.getKind() != Kind::BITVECTOR_ADD {
            return false;
        }
        if y1[0].getKind() != Kind::CONST_BITVECTOR && y1[1].getKind() != Kind::CONST_BITVECTOR {
            return false;
        }
        if y1[0].getKind() == Kind::CONST_BITVECTOR && y1[1].getKind() == Kind::CONST_BITVECTOR {
            return false;
        }
        if y1.getNumChildren() != 2 {
            return false;
        }
        let one = if y1[0].getKind() == Kind::CONST_BITVECTOR {
            &y1[0]
        } else {
            &y1[1]
        };
        one == &utils::mkConst(&node.getNodeManager(), utils::getSize(one), 1)
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let x = &node[0];
        let y1 = &node[1];
        let y = if y1[0].getKind() != Kind::CONST_BITVECTOR {
            &y1[0]
        } else {
            &y1[1]
        };
        let size = utils::getSize(x);
        let not_y_eq_1 = y.eqNode(&utils::mkOnes(&nm, size)).notNode();
        let not_y_lt_x = nm.mkNode(Kind::BITVECTOR_ULT, (y, x)).notNode();
        nm.mkNode(Kind::AND, (&not_y_eq_1, &not_y_lt_x))
    }
}

fn extract_ext_tuple(node: &TNode) -> (Node, Node, bool) {
    let nm = node.getNodeManager();
    let mut a = Node::from(&node[0]);
    let mut b = Node::from(&node[1]);
    for i in 0..2 {
        if a.getKind() == Kind::BITVECTOR_CONCAT
            && a.getNumChildren() == 2
            && b.getKind() == Kind::BITVECTOR_SIGN_EXTEND
        {
            let a0Size = utils::getSize(&a[0]);
            if a[0] == utils::mkZero(&nm, a0Size)
                && utils::getSize(&a[1]) <= a0Size
                && utils::getSize(&b[0]) <= utils::getSignExtendAmount(&b)
            {
                return (Node::from(&a[1]), Node::from(&b[0]), false);
            }
        }
        if i == 0
            && a.getKind() == Kind::BITVECTOR_SIGN_EXTEND
            && b.getKind() == Kind::BITVECTOR_SIGN_EXTEND
            && utils::getSize(&a[0]) <= utils::getSignExtendAmount(&a)
            && utils::getSize(&b[0]) <= utils::getSignExtendAmount(&b)
        {
            return (Node::from(&a[0]), Node::from(&b[0]), true);
        }
        std::mem::swap(&mut a, &mut b);
    }
    (Node::null(), Node::null(), false)
}

impl RewriteRuleImplementation for RewriteRule<{ MultSltMult as u32 }> {
    fn applies(node: &TNode) -> bool {
        if node.getKind() != Kind::BITVECTOR_SLT
            || node[0].getKind() != Kind::BITVECTOR_MULT
            || node[1].getKind() != Kind::BITVECTOR_MULT
        {
            return false;
        }
        if node[0].getNumChildren() > 2 || node[1].getNumChildren() > 2 {
            return false;
        }
        let (ml0, ml1, is_sext_l) = extract_ext_tuple(&node[0]);
        if ml0.isNull() {
            return false;
        }
        let (mr0, mr1, is_sext_r) = extract_ext_tuple(&node[1]);
        if mr0.isNull() || is_sext_l != is_sext_r {
            return false;
        }
        let (addxt, a) = if ml0.getKind() == Kind::BITVECTOR_ADD {
            (&ml0, &ml1)
        } else if is_sext_l && ml1.getKind() == Kind::BITVECTOR_ADD {
            (&ml1, &ml0)
        } else {
            return false;
        };
        if addxt.getNumChildren() > 2 {
            return false;
        }
        let x = if is_sext_l && mr0 == *a {
            &mr1
        } else if mr1 == *a {
            &mr0
        } else {
            return false;
        };
        addxt[0] == *x || addxt[1] == *x
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let (ml0, ml1, is_sext) = extract_ext_tuple(&node[0]);
        let (mr0, mr1, _) = extract_ext_tuple(&node[1]);
        let (addxt, a) = if ml0.getKind() == Kind::BITVECTOR_ADD {
            (&ml0, &ml1)
        } else {
            Assert!(is_sext && ml1.getKind() == Kind::BITVECTOR_ADD);
            (&ml1, &ml0)
        };
        let x = if is_sext && mr0 == *a { &mr1 } else { &mr0 };
        let t = nm.mkNode(Kind::BITVECTOR_SUB, (addxt, x));
        let zero_t = utils::mkZero(&nm, utils::getSize(&t));
        let zero_a = utils::mkZero(&nm, utils::getSize(a));
        let mut nb = NodeBuilder::new(&nm, Some(Kind::AND));
        let k = if is_sext {
            Kind::BITVECTOR_SLT
        } else {
            Kind::BITVECTOR_ULT
        };
        let _ = &mut nb << &t.eqNode(&zero_t).notNode();
        let _ = &mut nb << &a.eqNode(&zero_a).notNode();
        let _ = &mut nb
            << &nm
                .mkNode(k, (addxt, x))
                .eqNode(&nm.mkNode(Kind::BITVECTOR_SGT, (a, &zero_a)));
        nb.constructNode()
    }
}
