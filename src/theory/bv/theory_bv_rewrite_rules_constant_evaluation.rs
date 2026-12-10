//! Port of src/theory/bv/theory_bv_rewrite_rules_constant_evaluation.h.
//!
//! Active constant-evaluation rule specializations. Dead EvalAnd/EvalOr/EvalXor
//! are omitted (see "Dead BV constant-evaluation rules" in cvc5-changes.md),
//! as are commented-out definitions and tracing.

use super::theory_bv_rewrite_rules::*;
use super::utils;
use crate::expr::node::{Node, TNode};
use crate::{Assert, BitVector, BitVectorSignExtend, Kind, Rational};

impl RewriteRuleImplementation for RewriteRule<{ EvalNot as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_NOT && utils::isBvConstTerm(node)
    }
    fn apply(node: &TNode) -> Node {
        let a = node[0].getConst::<BitVector>().clone();
        let res = !a;
        utils::mkConst_bv(&node.getNodeManager(), &res)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ EvalMult as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_MULT && utils::isBvConstTerm(node)
    }
    fn apply(node: &TNode) -> Node {
        let mut res = node[0].getConst::<BitVector>().clone();
        for child in node.begin().skip(1) {
            let a = child.getConst::<BitVector>().clone();
            res = res * a;
        }
        utils::mkConst_bv(&node.getNodeManager(), &res)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ EvalAdd as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_ADD && utils::isBvConstTerm(node)
    }
    fn apply(node: &TNode) -> Node {
        let mut res = node[0].getConst::<BitVector>().clone();
        for child in node.begin().skip(1) {
            let a = child.getConst::<BitVector>().clone();
            res = res + a;
        }
        utils::mkConst_bv(&node.getNodeManager(), &res)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ EvalNeg as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_NEG && utils::isBvConstTerm(node)
    }
    fn apply(node: &TNode) -> Node {
        let a = node[0].getConst::<BitVector>().clone();
        let res = -a;
        utils::mkConst_bv(&node.getNodeManager(), &res)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ EvalUdiv as u32 }> {
    fn applies(node: &TNode) -> bool {
        utils::isBvConstTerm(node) && node.getKind() == Kind::BITVECTOR_UDIV
    }
    fn apply(node: &TNode) -> Node {
        let a = node[0].getConst::<BitVector>().clone();
        let b = node[1].getConst::<BitVector>().clone();
        let res = a.unsignedDivTotal(&b);
        utils::mkConst_bv(&node.getNodeManager(), &res)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ EvalUrem as u32 }> {
    fn applies(node: &TNode) -> bool {
        utils::isBvConstTerm(node) && node.getKind() == Kind::BITVECTOR_UREM
    }
    fn apply(node: &TNode) -> Node {
        let a = node[0].getConst::<BitVector>().clone();
        let b = node[1].getConst::<BitVector>().clone();
        let res = a.unsignedRemTotal(&b);
        utils::mkConst_bv(&node.getNodeManager(), &res)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ EvalShl as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_SHL && utils::isBvConstTerm(node)
    }
    fn apply(node: &TNode) -> Node {
        let a = node[0].getConst::<BitVector>().clone();
        let b = node[1].getConst::<BitVector>().clone();
        let res = a.leftShift(&b);
        utils::mkConst_bv(&node.getNodeManager(), &res)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ EvalLshr as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_LSHR && utils::isBvConstTerm(node)
    }
    fn apply(node: &TNode) -> Node {
        let a = node[0].getConst::<BitVector>().clone();
        let b = node[1].getConst::<BitVector>().clone();
        let res = a.logicalRightShift(&b);
        utils::mkConst_bv(&node.getNodeManager(), &res)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ EvalAshr as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_ASHR && utils::isBvConstTerm(node)
    }
    fn apply(node: &TNode) -> Node {
        let a = node[0].getConst::<BitVector>().clone();
        let b = node[1].getConst::<BitVector>().clone();
        let res = a.arithRightShift(&b);
        utils::mkConst_bv(&node.getNodeManager(), &res)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ EvalUlt as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_ULT && utils::isBvConstTerm(node)
    }
    fn apply(node: &TNode) -> Node {
        let a = node[0].getConst::<BitVector>().clone();
        let b = node[1].getConst::<BitVector>().clone();
        let nm = node.getNodeManager();
        if a.unsignedLessThan(&b) {
            utils::mkTrue(&nm)
        } else {
            utils::mkFalse(&nm)
        }
    }
}

impl RewriteRuleImplementation for RewriteRule<{ EvalUltBv as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_ULTBV && utils::isBvConstTerm(node)
    }
    fn apply(node: &TNode) -> Node {
        let a = node[0].getConst::<BitVector>().clone();
        let b = node[1].getConst::<BitVector>().clone();
        let nm = node.getNodeManager();
        if a.unsignedLessThan(&b) {
            utils::mkConst(&nm, 1, 1)
        } else {
            utils::mkConst(&nm, 1, 0)
        }
    }
}

impl RewriteRuleImplementation for RewriteRule<{ EvalSlt as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_SLT && utils::isBvConstTerm(node)
    }
    fn apply(node: &TNode) -> Node {
        let a = node[0].getConst::<BitVector>().clone();
        let b = node[1].getConst::<BitVector>().clone();
        let nm = node.getNodeManager();
        if a.signedLessThan(&b) {
            utils::mkTrue(&nm)
        } else {
            utils::mkFalse(&nm)
        }
    }
}

impl RewriteRuleImplementation for RewriteRule<{ EvalSltBv as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_SLTBV && utils::isBvConstTerm(node)
    }
    fn apply(node: &TNode) -> Node {
        let a = node[0].getConst::<BitVector>().clone();
        let b = node[1].getConst::<BitVector>().clone();
        let nm = node.getNodeManager();
        if a.signedLessThan(&b) {
            utils::mkConst(&nm, 1, 1)
        } else {
            utils::mkConst(&nm, 1, 0)
        }
    }
}

impl RewriteRuleImplementation for RewriteRule<{ EvalITEBv as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_ITE && utils::isBvConstTerm(node)
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        if node[0] == utils::mkConst(&nm, 1, 1) {
            Node::from(&node[1])
        } else {
            Assert!(node[0] == utils::mkConst(&nm, 1, 0));
            Node::from(&node[2])
        }
    }
}

impl RewriteRuleImplementation for RewriteRule<{ EvalUle as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_ULE && utils::isBvConstTerm(node)
    }
    fn apply(node: &TNode) -> Node {
        let a = node[0].getConst::<BitVector>().clone();
        let b = node[1].getConst::<BitVector>().clone();
        let nm = node.getNodeManager();
        if a.unsignedLessThanEq(&b) {
            utils::mkTrue(&nm)
        } else {
            utils::mkFalse(&nm)
        }
    }
}

impl RewriteRuleImplementation for RewriteRule<{ EvalSle as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_SLE && utils::isBvConstTerm(node)
    }
    fn apply(node: &TNode) -> Node {
        let a = node[0].getConst::<BitVector>().clone();
        let b = node[1].getConst::<BitVector>().clone();
        let nm = node.getNodeManager();
        if a.signedLessThanEq(&b) {
            utils::mkTrue(&nm)
        } else {
            utils::mkFalse(&nm)
        }
    }
}

impl RewriteRuleImplementation for RewriteRule<{ EvalExtract as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_EXTRACT && utils::isBvConstTerm(node)
    }
    fn apply(node: &TNode) -> Node {
        let a = node[0].getConst::<BitVector>().clone();
        let lo = utils::getExtractLow(node);
        let hi = utils::getExtractHigh(node);
        let res = a.extract(hi, lo);
        utils::mkConst_bv(&node.getNodeManager(), &res)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ EvalConcat as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_CONCAT && utils::isBvConstTerm(node)
    }
    fn apply(node: &TNode) -> Node {
        let mut res = node[0].getConst::<BitVector>().clone();
        for child in node.begin().skip(1) {
            let a = child.getConst::<BitVector>().clone();
            res = res.concat(&a);
        }
        utils::mkConst_bv(&node.getNodeManager(), &res)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ EvalSignExtend as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_SIGN_EXTEND && utils::isBvConstTerm(node)
    }
    fn apply(node: &TNode) -> Node {
        let a = node[0].getConst::<BitVector>().clone();
        let amount = node
            .getOperator()
            .getConst::<BitVectorSignExtend>()
            .d_signExtendAmount;
        let res = a.signExtend(amount);
        utils::mkConst_bv(&node.getNodeManager(), &res)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ EvalEquals as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::EQUAL && utils::isBvConstTerm(node)
    }
    fn apply(node: &TNode) -> Node {
        let a = node[0].getConst::<BitVector>().clone();
        let b = node[1].getConst::<BitVector>().clone();
        let nm = node.getNodeManager();
        if a == b {
            utils::mkTrue(&nm)
        } else {
            utils::mkFalse(&nm)
        }
    }
}

impl RewriteRuleImplementation for RewriteRule<{ EvalComp as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_COMP && utils::isBvConstTerm(node)
    }
    fn apply(node: &TNode) -> Node {
        let a = node[0].getConst::<BitVector>().clone();
        let b = node[1].getConst::<BitVector>().clone();
        let nm = node.getNodeManager();
        if a == b {
            utils::mkConst(&nm, 1, 1)
        } else {
            utils::mkConst(&nm, 1, 0)
        }
    }
}

impl RewriteRuleImplementation for RewriteRule<{ EvalConstBvSym as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::CONST_BITVECTOR_SYMBOLIC
            && node[0].isConst()
            && node[1].isConst()
            && node[1].getConst::<Rational>().sgn() >= 0
            && node[1]
                .getConst::<Rational>()
                .getNumerator()
                .fitsUnsignedInt()
    }
    fn apply(node: &TNode) -> Node {
        let a = node[0].getConst::<Rational>().getNumerator();
        let b = node[1].getConst::<Rational>().getNumerator();
        utils::mkConst(&node.getNodeManager(), b.toUnsignedInt(), a)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ EvalEagerAtom as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_EAGER_ATOM && node[0].isConst()
    }
    fn apply(node: &TNode) -> Node {
        Node::from(&node[0])
    }
}
