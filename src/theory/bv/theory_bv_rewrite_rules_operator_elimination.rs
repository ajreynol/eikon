//! Port of src/theory/bv/theory_bv_rewrite_rules_operator_elimination.h.
//!
//! BV operator elimination, including signed division/remainder/modulus and
//! overflow predicates. Tracing is omitted, as in the safe build.

use super::theory_bv_rewrite_rules::*;
use super::utils;
use crate::expr::node::{Node, TNode};
use crate::expr::node_builder::NodeBuilder;
use crate::{
    Assert, BitVectorExtract, BitVectorRepeat, BitVectorRotateLeft, BitVectorRotateRight,
    BitVectorSignExtend, BitVectorZeroExtend, Kind, Rational,
};

impl RewriteRuleImplementation for RewriteRule<{ SizeEliminate as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_SIZE && node[0].getType(None).isBitVector()
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        nm.mkConstInt(&Rational::from(utils::getSize(&node[0])))
    }
}

impl RewriteRuleImplementation for RewriteRule<{ UgtEliminate as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_UGT
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        nm.mkNode(Kind::BITVECTOR_ULT, (&node[1], &node[0]))
    }
}

impl RewriteRuleImplementation for RewriteRule<{ UgeEliminate as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_UGE
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        nm.mkNode(Kind::BITVECTOR_ULE, (&node[1], &node[0]))
    }
}

impl RewriteRuleImplementation for RewriteRule<{ SgtEliminate as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_SGT
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        nm.mkNode(Kind::BITVECTOR_SLT, (&node[1], &node[0]))
    }
}

impl RewriteRuleImplementation for RewriteRule<{ SgeEliminate as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_SGE
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        nm.mkNode(Kind::BITVECTOR_SLE, (&node[1], &node[0]))
    }
}

impl RewriteRuleImplementation for RewriteRule<{ SleEliminate as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_SLE
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        nm.mkNode(Kind::BITVECTOR_SLT, (&node[1], &node[0]))
            .notNode()
    }
}

impl RewriteRuleImplementation for RewriteRule<{ UleEliminate as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_ULE
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        nm.mkNode(Kind::BITVECTOR_ULT, (&node[1], &node[0]))
            .notNode()
    }
}

impl RewriteRuleImplementation for RewriteRule<{ SubEliminate as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_SUB
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let negb = nm.mkNode(Kind::BITVECTOR_NEG, &node[1]);
        nm.mkNode(Kind::BITVECTOR_ADD, (&node[0], &negb))
    }
}

impl RewriteRuleImplementation for RewriteRule<{ RepeatEliminate as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_REPEAT
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let amount = node
            .getOperator()
            .getConst::<BitVectorRepeat>()
            .d_repeatAmount;
        Assert!(amount >= 1);
        if amount == 1 {
            return Node::from(&node[0]);
        }
        let mut result = NodeBuilder::new(&nm, Some(Kind::BITVECTOR_CONCAT));
        for _ in 0..amount {
            let _ = &mut result << &node[0];
        }
        result.constructNode()
    }
}

impl RewriteRuleImplementation for RewriteRule<{ RotateLeftEliminate as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_ROTATE_LEFT
    }
    fn apply(node: &TNode) -> Node {
        let a = &node[0];
        let mut amount = node
            .getOperator()
            .getConst::<BitVectorRotateLeft>()
            .d_rotateLeftAmount;
        amount %= utils::getSize(a);
        if amount == 0 {
            return Node::from(a);
        }
        let aSize = utils::getSize(a);
        let left = utils::mkExtract(a, aSize - 1 - amount, 0);
        let right = utils::mkExtract(a, aSize - 1, aSize - amount);
        utils::mkConcat_pair(&left, &right)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ RotateRightEliminate as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_ROTATE_RIGHT
    }
    fn apply(node: &TNode) -> Node {
        let a = &node[0];
        let mut amount = node
            .getOperator()
            .getConst::<BitVectorRotateRight>()
            .d_rotateRightAmount;
        amount %= utils::getSize(a);
        if amount == 0 {
            return Node::from(a);
        }
        let left = utils::mkExtract(a, amount - 1, 0);
        let right = utils::mkExtract(a, utils::getSize(a) - 1, amount);
        utils::mkConcat_pair(&left, &right)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ NandEliminate as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_NAND && node.getNumChildren() == 2
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let inner = nm.mkNode(Kind::BITVECTOR_AND, (&node[0], &node[1]));
        nm.mkNode(Kind::BITVECTOR_NOT, inner)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ NorEliminate as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_NOR && node.getNumChildren() == 2
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let inner = nm.mkNode(Kind::BITVECTOR_OR, (&node[0], &node[1]));
        nm.mkNode(Kind::BITVECTOR_NOT, inner)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ XnorEliminate as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_XNOR && node.getNumChildren() == 2
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let inner = nm.mkNode(Kind::BITVECTOR_XOR, (&node[0], &node[1]));
        nm.mkNode(Kind::BITVECTOR_NOT, inner)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ SdivEliminate as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_SDIV
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let a = &node[0];
        let b = &node[1];
        let size = utils::getSize(a);
        let one = utils::mkConst(&nm, 1, 1);
        let a_lt_0 = nm.mkNode(Kind::EQUAL, (utils::mkExtract(a, size - 1, size - 1), &one));
        let b_lt_0 = nm.mkNode(Kind::EQUAL, (utils::mkExtract(b, size - 1, size - 1), &one));
        let abs_a = nm.mkNode(Kind::ITE, (&a_lt_0, nm.mkNode(Kind::BITVECTOR_NEG, a), a));
        let abs_b = nm.mkNode(Kind::ITE, (&b_lt_0, nm.mkNode(Kind::BITVECTOR_NEG, b), b));
        let result = nm.mkNode(Kind::BITVECTOR_UDIV, (&abs_a, &abs_b));
        let neg_result = nm.mkNode(Kind::BITVECTOR_NEG, &result);
        let condition = nm.mkNode(Kind::XOR, (&a_lt_0, &b_lt_0));
        nm.mkNode(Kind::ITE, (&condition, &neg_result, &result))
    }
}

impl RewriteRuleImplementation for RewriteRule<{ SremEliminate as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_SREM
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let a = &node[0];
        let b = &node[1];
        let size = utils::getSize(a);
        let one = utils::mkConst(&nm, 1, 1);
        let a_lt_0 = nm.mkNode(Kind::EQUAL, (utils::mkExtract(a, size - 1, size - 1), &one));
        let b_lt_0 = nm.mkNode(Kind::EQUAL, (utils::mkExtract(b, size - 1, size - 1), &one));
        let abs_a = nm.mkNode(Kind::ITE, (&a_lt_0, nm.mkNode(Kind::BITVECTOR_NEG, a), a));
        let abs_b = nm.mkNode(Kind::ITE, (&b_lt_0, nm.mkNode(Kind::BITVECTOR_NEG, b), b));
        let result = nm.mkNode(Kind::BITVECTOR_UREM, (&abs_a, &abs_b));
        let neg_result = nm.mkNode(Kind::BITVECTOR_NEG, &result);
        nm.mkNode(Kind::ITE, (&a_lt_0, &neg_result, &result))
    }
}

impl RewriteRuleImplementation for RewriteRule<{ SmodEliminate as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_SMOD
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let s = &node[0];
        let t = &node[1];
        let size = utils::getSize(s);
        let msb_s = utils::mkExtract(s, size - 1, size - 1);
        let msb_t = utils::mkExtract(t, size - 1, size - 1);
        let bit1 = utils::mkConst(&nm, 1, 1);
        let bit0 = utils::mkConst(&nm, 1, 0);
        let abs_s = msb_s
            .eqNode(&bit0)
            .iteNode(s, &nm.mkNode(Kind::BITVECTOR_NEG, s));
        let abs_t = msb_t
            .eqNode(&bit0)
            .iteNode(t, &nm.mkNode(Kind::BITVECTOR_NEG, t));
        let u = nm.mkNode(Kind::BITVECTOR_UREM, (&abs_s, &abs_t));
        let neg_u = nm.mkNode(Kind::BITVECTOR_NEG, &u);
        let cond0 = u.eqNode(&utils::mkConst(&nm, size, 0));
        let cond1 = msb_s.eqNode(&bit0).andNode(&msb_t.eqNode(&bit0));
        let cond2 = msb_s.eqNode(&bit1).andNode(&msb_t.eqNode(&bit0));
        let cond3 = msb_s.eqNode(&bit0).andNode(&msb_t.eqNode(&bit1));
        let add_neg = nm.mkNode(Kind::BITVECTOR_ADD, (&neg_u, t));
        let add = nm.mkNode(Kind::BITVECTOR_ADD, (&u, t));
        let ite3 = cond3.iteNode(&add, &neg_u);
        let ite2 = cond2.iteNode(&add_neg, &ite3);
        let ite1 = cond1.iteNode(&u, &ite2);
        cond0.iteNode(&u, &ite1)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ ZeroExtendEliminate as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_ZERO_EXTEND
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let amount = node
            .getOperator()
            .getConst::<BitVectorZeroExtend>()
            .d_zeroExtendAmount;
        if amount == 0 {
            return Node::from(&node[0]);
        }
        let zero = utils::mkConst(&nm, amount, 0);
        utils::mkConcat_pair(&zero, &node[0])
    }
}

impl RewriteRuleImplementation for RewriteRule<{ RedorEliminate as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_REDOR
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let size = utils::getSize(&node[0]);
        let comp = nm.mkNode(
            Kind::BITVECTOR_COMP,
            (&node[0], utils::mkConst(&nm, size, 0)),
        );
        nm.mkNode(Kind::BITVECTOR_NOT, comp)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ RedandEliminate as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_REDAND
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let size = utils::getSize(&node[0]);
        nm.mkNode(Kind::BITVECTOR_COMP, (&node[0], utils::mkOnes(&nm, size)))
    }
}

impl RewriteRuleImplementation for RewriteRule<{ NegoEliminate as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_NEGO
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        nm.mkNode(
            Kind::EQUAL,
            (
                &node[0],
                utils::mkMinSigned(&nm, node[0].getType(None).getBitVectorSize()),
            ),
        )
    }
}

impl RewriteRuleImplementation for RewriteRule<{ UaddoEliminate as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_UADDO
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let bvZero = utils::mkZero(&nm, 1);
        let bvOne = utils::mkOne(&nm, 1);
        let add = nm.mkNode(
            Kind::BITVECTOR_ADD,
            (
                utils::mkConcat_pair(&bvZero, &node[0]),
                utils::mkConcat_pair(&bvZero, &node[1]),
            ),
        );
        let size = add.getType(None).getBitVectorSize();
        nm.mkNode(
            Kind::EQUAL,
            (utils::mkExtract(&add, size - 1, size - 1), bvOne),
        )
    }
}

impl RewriteRuleImplementation for RewriteRule<{ SaddoEliminate as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_SADDO
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let size = node[0].getType(None).getBitVectorSize();
        let zero = utils::mkZero(&nm, 1);
        let one = utils::mkOne(&nm, 1);
        let extOp = nm.mkConst(&BitVectorExtract::new(size - 1, size - 1));
        let sign0 = nm.mkNode(&extOp, &node[0]);
        let sign1 = nm.mkNode(&extOp, &node[1]);
        let add = nm.mkNode(Kind::BITVECTOR_ADD, (&node[0], &node[1]));
        let signa = nm.mkNode(&extOp, &add);
        let both_neg = nm.mkNode(Kind::AND, (sign0.eqNode(&one), sign1.eqNode(&one)));
        let both_pos = nm.mkNode(Kind::AND, (sign0.eqNode(&zero), sign1.eqNode(&zero)));
        let result_neg = signa.eqNode(&one);
        let result_pos = signa.eqNode(&zero);
        nm.mkNode(
            Kind::OR,
            (
                nm.mkNode(Kind::AND, (&both_neg, &result_pos)),
                nm.mkNode(Kind::AND, (&both_pos, &result_neg)),
            ),
        )
    }
}

impl RewriteRuleImplementation for RewriteRule<{ UmuloEliminate as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_UMULO
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let size = node[0].getType(None).getBitVectorSize();
        if size == 1 {
            return utils::mkFalse(&nm);
        }
        let mut tmp = Vec::new();
        let mut uppc = utils::mkExtract(&node[0], size - 1, size - 1);
        for i in 1..size {
            tmp.push(nm.mkNode(
                Kind::BITVECTOR_AND,
                (utils::mkExtract(&node[1], i, i), &uppc),
            ));
            uppc = nm.mkNode(
                Kind::BITVECTOR_OR,
                (
                    utils::mkExtract(&node[0], size - 1 - i, size - 1 - i),
                    &uppc,
                ),
            );
        }
        let bvZero = utils::mkZero(&nm, 1);
        let zext_t1 = utils::mkConcat_pair(&bvZero, &node[0]);
        let zext_t2 = utils::mkConcat_pair(&bvZero, &node[1]);
        let mul = nm.mkNode(Kind::BITVECTOR_MULT, (&zext_t1, &zext_t2));
        tmp.push(utils::mkExtract(&mul, size, size));
        nm.mkNode(
            Kind::EQUAL,
            (nm.mkNode(Kind::BITVECTOR_OR, tmp), utils::mkOne(&nm, 1)),
        )
    }
}

impl RewriteRuleImplementation for RewriteRule<{ SmuloEliminate as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_SMULO
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let size = node[0].getType(None).getBitVectorSize();
        let one = utils::mkOne(&nm, 1);
        if size == 1 {
            return nm.mkNode(
                Kind::EQUAL,
                (nm.mkNode(Kind::BITVECTOR_AND, (&node[0], &node[1])), one),
            );
        }
        let sextOp1 = nm.mkConst(&BitVectorSignExtend::new(1));
        let mul = nm.mkNode(
            Kind::BITVECTOR_MULT,
            (nm.mkNode(&sextOp1, &node[0]), nm.mkNode(&sextOp1, &node[1])),
        );
        if size == 2 {
            return nm.mkNode(
                Kind::EQUAL,
                (
                    nm.mkNode(
                        Kind::BITVECTOR_XOR,
                        (
                            utils::mkExtract(&mul, size, size),
                            utils::mkExtract(&mul, size - 1, size - 1),
                        ),
                    ),
                    one,
                ),
            );
        }
        let sextOpN = nm.mkConst(&BitVectorSignExtend::new(size - 1));
        let sign0 = utils::mkExtract(&node[0], size - 1, size - 1);
        let sign1 = utils::mkExtract(&node[1], size - 1, size - 1);
        let xor0 = nm.mkNode(Kind::BITVECTOR_XOR, (&node[0], nm.mkNode(&sextOpN, &sign0)));
        let xor1 = nm.mkNode(Kind::BITVECTOR_XOR, (&node[1], nm.mkNode(&sextOpN, &sign1)));
        let mut ppc = utils::mkExtract(&xor0, size - 2, size - 2);
        let mut res = nm.mkNode(Kind::BITVECTOR_AND, (utils::mkExtract(&xor1, 1, 1), &ppc));
        for i in 1..size - 2 {
            ppc = nm.mkNode(
                Kind::BITVECTOR_OR,
                (&ppc, utils::mkExtract(&xor0, size - 2 - i, size - 2 - i)),
            );
            res = nm.mkNode(
                Kind::BITVECTOR_OR,
                (
                    &res,
                    nm.mkNode(
                        Kind::BITVECTOR_AND,
                        (utils::mkExtract(&xor1, i + 1, i + 1), &ppc),
                    ),
                ),
            );
        }
        nm.mkNode(
            Kind::EQUAL,
            (
                nm.mkNode(
                    Kind::BITVECTOR_OR,
                    (
                        &res,
                        nm.mkNode(
                            Kind::BITVECTOR_XOR,
                            (
                                utils::mkExtract(&mul, size, size),
                                utils::mkExtract(&mul, size - 1, size - 1),
                            ),
                        ),
                    ),
                ),
                one,
            ),
        )
    }
}

impl RewriteRuleImplementation for RewriteRule<{ UsuboEliminate as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_USUBO
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let one = utils::mkOne(&nm, 1);
        let zextOp = nm.mkConst(&BitVectorZeroExtend::new(1));
        let sub = nm.mkNode(
            Kind::BITVECTOR_SUB,
            (nm.mkNode(&zextOp, &node[0]), nm.mkNode(&zextOp, &node[1])),
        );
        let size = sub.getType(None).getBitVectorSize();
        let extOp = nm.mkConst(&BitVectorExtract::new(size - 1, size - 1));
        nm.mkNode(Kind::EQUAL, (nm.mkNode(&extOp, &sub), one))
    }
}

impl RewriteRuleImplementation for RewriteRule<{ SsuboEliminate as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_SSUBO
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let size = node[0].getType(None).getBitVectorSize();
        let one = utils::mkOne(&nm, 1);
        let zero = utils::mkZero(&nm, 1);
        let extOp = nm.mkConst(&BitVectorExtract::new(size - 1, size - 1));
        let sign0 = nm.mkNode(&extOp, &node[0]);
        let sign1 = nm.mkNode(&extOp, &node[1]);
        let sub = nm.mkNode(Kind::BITVECTOR_SUB, (&node[0], &node[1]));
        let signs = nm.mkNode(&extOp, &sub);
        let neg_pos = nm.mkNode(Kind::AND, (sign0.eqNode(&one), sign1.eqNode(&zero)));
        let pos_neg = nm.mkNode(Kind::AND, (sign0.eqNode(&zero), sign1.eqNode(&one)));
        let result_neg = signs.eqNode(&one);
        let result_pos = signs.eqNode(&zero);
        nm.mkNode(
            Kind::OR,
            (
                nm.mkNode(Kind::AND, (&neg_pos, &result_pos)),
                nm.mkNode(Kind::AND, (&pos_neg, &result_neg)),
            ),
        )
    }
}

impl RewriteRuleImplementation for RewriteRule<{ SdivoEliminate as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_SDIVO
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let size = node[0].getType(None).getBitVectorSize();
        nm.mkNode(
            Kind::AND,
            (
                node[0].eqNode(&utils::mkMinSigned(&nm, size)),
                node[1].eqNode(&utils::mkOnes(&nm, size)),
            ),
        )
    }
}
