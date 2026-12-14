//! Port of src/theory/bv/theory_bv_rewrite_rules_normalization.h.
//!
//! BV normalization specializations. Multiplication coefficients follow the
//! upstream invariant: nonconstant factors first, at most one constant last.
//! Tracing and commented-out code are omitted, as in the safe build.
//! The coefficient maps are libc++'s `std::map`, which frees its factors in
//! the order of its tree (docs/porting.md, "Order of destruction").

use super::theory_bv_rewrite_rules::*;
use super::utils;
use crate::base::std_map;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm::hasSubterm;
use crate::expr::node_builder::NodeBuilder;
use crate::expr::node_value::NodeValue;
use crate::util::hash::{HashMap, HashSet};
use crate::{Assert, BitVector, Kind, Unreachable};

impl RewriteRuleImplementation for RewriteRule<{ ExtractNot as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_EXTRACT && node[0].getKind() == Kind::BITVECTOR_NOT
    }
    fn apply(node: &TNode) -> Node {
        let low = utils::getExtractLow(node);
        let high = utils::getExtractHigh(node);
        let a = utils::mkExtract(&node[0][0], high, low);
        node.getNodeManager().mkNode(Kind::BITVECTOR_NOT, a)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ ExtractSignExtend as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_EXTRACT
            && node[0].getKind() == Kind::BITVECTOR_SIGN_EXTEND
    }
    fn apply(node: &TNode) -> Node {
        let extendee = &node[0][0];
        let extendee_size = utils::getSize(extendee);
        let high = utils::getExtractHigh(node);
        let low = utils::getExtractLow(node);
        if high < extendee_size {
            utils::mkExtract(extendee, high, low)
        } else if low < extendee_size && high >= extendee_size {
            let low_extract = utils::mkExtract(extendee, extendee_size - 1, low);
            let new_amount = high - extendee_size + 1;
            utils::mkSignExtend(&low_extract, new_amount)
        } else {
            Assert!(low >= extendee_size);
            let top = utils::getSize(extendee) - 1;
            let most_significant_bit = utils::mkExtract(extendee, top, top);
            utils::mkRepeat(&most_significant_bit, high - low + 1)
        }
    }
}

impl RewriteRuleImplementation for RewriteRule<{ FlattenAssocCommut as u32 }> {
    fn applies(node: &TNode) -> bool {
        let kind = node.getKind();
        if !matches!(
            kind,
            Kind::BITVECTOR_ADD
                | Kind::BITVECTOR_MULT
                | Kind::BITVECTOR_OR
                | Kind::BITVECTOR_XOR
                | Kind::BITVECTOR_AND
        ) {
            return false;
        }
        node.begin().any(|n| n.getKind() == kind)
    }
    fn apply(node: &TNode) -> Node {
        let mut processingStack = vec![Node::from(node)];
        let mut children = Vec::new();
        let kind = node.getKind();
        while let Some(current) = processingStack.pop() {
            if current.getKind() == kind {
                processingStack.extend(current.begin().map(Node::from));
            } else {
                children.push(current);
                if children.len() > NodeValue::MAX_CHILDREN as usize {
                    return Node::from(node);
                }
            }
        }
        if matches!(kind, Kind::BITVECTOR_ADD | Kind::BITVECTOR_MULT) {
            utils::mkNaryNode(&node.getNodeManager(), kind, &children)
        } else {
            utils::mkSortedNode(kind, &mut children)
        }
    }
}

fn addToCoefMap(map: &mut std_map::map<Node, BitVector>, term: &TNode, coef: &BitVector) {
    if let Some(value) = map.get_mut(&Node::from(term)) {
        *value = &*value + coef;
    } else {
        map.insert(Node::from(term), coef.clone());
    }
}

fn updateCoefMap(
    current: &TNode,
    size: u32,
    factorToCoefficient: &mut std_map::map<Node, BitVector>,
    constSum: &mut BitVector,
) {
    match current.getKind() {
        Kind::BITVECTOR_MULT => {
            let mut coeff = BitVector::default();
            let mut term = Node::null();
            if current.getNumChildren() == 2 {
                Assert!(!current[0].isConst());
                if current[1].isConst() {
                    coeff = current[1].getConst::<BitVector>().clone();
                    term = Node::from(&current[0]);
                }
            } else if current[current.getNumChildren() - 1].isConst() {
                let nm = current.getNodeManager();
                let mut nb = NodeBuilder::new(&nm, Some(Kind::BITVECTOR_MULT));
                for child in current.begin().take(current.getNumChildren() - 1) {
                    Assert!(!child.isConst());
                    let _ = &mut nb << child;
                }
                term = nb.constructNode();
                coeff = current[current.getNumChildren() - 1]
                    .getConst::<BitVector>()
                    .clone();
            }
            if term.isNull() {
                coeff = BitVector::new(size, 1);
                term = Node::from(current);
            }
            if term.getKind() == Kind::BITVECTOR_SUB {
                addToCoefMap(factorToCoefficient, &term[0], &coeff);
                addToCoefMap(factorToCoefficient, &term[1], &(-coeff));
            } else if term.getKind() == Kind::BITVECTOR_NEG {
                addToCoefMap(
                    factorToCoefficient,
                    &term[0],
                    &(-BitVector::new_bv(size, &coeff)),
                );
            } else {
                addToCoefMap(factorToCoefficient, &term, &coeff);
            }
        }
        Kind::BITVECTOR_SUB => {
            Assert!(current.getNumChildren() == 2);
            addToCoefMap(factorToCoefficient, &current[0], &BitVector::new(size, 1));
            addToCoefMap(
                factorToCoefficient,
                &current[1],
                &(-BitVector::new(size, 1)),
            );
        }
        Kind::BITVECTOR_NEG => addToCoefMap(
            factorToCoefficient,
            &current[0],
            &(-BitVector::new(size, 1)),
        ),
        Kind::CONST_BITVECTOR => {
            *constSum = &*constSum + &*current.getConst::<BitVector>();
        }
        _ => addToCoefMap(factorToCoefficient, current, &BitVector::new(size, 1)),
    }
}

fn addToChildren(term: &TNode, size: u32, coeff: &BitVector, children: &mut Vec<Node>) {
    let nm = term.getNodeManager();
    if *coeff == BitVector::new(size, 0) {
        return;
    }
    if *coeff == BitVector::new(size, 1) {
        children.push(Node::from(term));
    } else if *coeff == -BitVector::new(size, 1) {
        children.push(nm.mkNode(Kind::BITVECTOR_NEG, term));
    } else if term.getKind() == Kind::BITVECTOR_MULT {
        let mut nb = NodeBuilder::new(&nm, Some(Kind::BITVECTOR_MULT));
        for child in term {
            let _ = &mut nb << child;
        }
        let _ = &mut nb << &utils::mkConst_bv(&nm, coeff);
        children.push(nb.constructNode());
    } else {
        let coeffNode = utils::mkConst_bv(&nm, coeff);
        children.push(nm.mkNode(Kind::BITVECTOR_MULT, (term, &coeffNode)));
    }
}

impl RewriteRuleImplementation for RewriteRule<{ AddCombineLikeTerms as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_ADD
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let size = utils::getSize(node);
        let mut constSum = BitVector::new(size, 0);
        let mut factorToCoefficient = std_map::map::new();
        for current in node {
            updateCoefMap(current, size, &mut factorToCoefficient, &mut constSum);
        }
        let mut children = Vec::new();
        for (term, coeff) in &factorToCoefficient {
            addToChildren(term, size, coeff, &mut children);
        }
        if constSum != BitVector::new(size, 0) {
            children.push(utils::mkConst_bv(&nm, &constSum));
        }
        let csize = children.len();
        // Preserve cvc5's GC-sensitive idempotency guard, after reconstruction.
        if csize == node.getNumChildren() {
            return Node::from(node);
        }
        if csize == 0 {
            utils::mkZero(&nm, size)
        } else {
            utils::mkNaryNode(&nm, Kind::BITVECTOR_ADD, &children)
        }
    }
}

impl RewriteRuleImplementation for RewriteRule<{ MultSimplify as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_MULT
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let size = utils::getSize(node);
        let mut constant = BitVector::new(size, 1);
        let mut isNeg = false;
        let mut children = Vec::new();
        for current in node {
            let mut c = Node::from(current);
            if c.getKind() == Kind::BITVECTOR_NEG {
                isNeg = !isNeg;
                c = Node::from(&c[0]);
            }
            if c.getKind() == Kind::CONST_BITVECTOR {
                constant = constant * &*c.getConst::<BitVector>();
                if constant == BitVector::new(size, 0) {
                    return utils::mkConst(&nm, size, 0);
                }
            } else {
                children.push(c);
            }
        }
        let oValue = BitVector::new(size, 1);
        let noValue = BitVector::mkOnes(size);
        if children.is_empty() {
            return utils::mkConst_bv(&nm, &if isNeg { -constant } else { constant });
        }
        children.sort();
        if constant == noValue {
            isNeg = !isNeg;
        } else if constant != oValue {
            if isNeg {
                isNeg = !isNeg;
                constant = -constant;
            }
            children.push(utils::mkConst_bv(&nm, &constant));
        }
        let mut ret = utils::mkNaryNode(&nm, Kind::BITVECTOR_MULT, &children);
        if isNeg && size > 1 {
            ret = nm.mkNode(Kind::BITVECTOR_NEG, ret);
        }
        ret
    }
}

impl RewriteRuleImplementation for RewriteRule<{ MultDistribConst as u32 }> {
    fn applies(node: &TNode) -> bool {
        if node.getKind() != Kind::BITVECTOR_MULT || node.getNumChildren() != 2 {
            return false;
        }
        Assert!(!node[0].isConst());
        if !node[1].isConst() {
            return false;
        }
        matches!(
            node[0].getKind(),
            Kind::BITVECTOR_ADD | Kind::BITVECTOR_SUB | Kind::BITVECTOR_NEG
        )
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let constant = &node[1];
        let factor = &node[0];
        Assert!(constant.getKind() == Kind::CONST_BITVECTOR);
        if factor.getKind() == Kind::BITVECTOR_NEG {
            let const_bv = constant.getConst::<BitVector>().clone();
            return nm.mkNode(
                Kind::BITVECTOR_MULT,
                (&factor[0], utils::mkConst_bv(&nm, &(-const_bv))),
            );
        }
        let children: Vec<Node> = factor
            .begin()
            .map(|child| nm.mkNode(Kind::BITVECTOR_MULT, (child, constant)))
            .collect();
        utils::mkNaryNode(&nm, factor.getKind(), &children)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ MultDistrib as u32 }> {
    fn applies(node: &TNode) -> bool {
        if node.getKind() != Kind::BITVECTOR_MULT || node.getNumChildren() != 2 {
            return false;
        }
        if matches!(node[0].getKind(), Kind::BITVECTOR_ADD | Kind::BITVECTOR_SUB) {
            return !matches!(node[1].getKind(), Kind::BITVECTOR_ADD | Kind::BITVECTOR_SUB);
        }
        matches!(node[1].getKind(), Kind::BITVECTOR_ADD | Kind::BITVECTOR_SUB)
    }
    fn apply(node: &TNode) -> Node {
        let is_rhs_factor = matches!(node[0].getKind(), Kind::BITVECTOR_ADD | Kind::BITVECTOR_SUB);
        let factor = if is_rhs_factor { &node[1] } else { &node[0] };
        let sum = if is_rhs_factor { &node[0] } else { &node[1] };
        Assert!(
            !matches!(factor.getKind(), Kind::BITVECTOR_ADD | Kind::BITVECTOR_SUB)
                && matches!(sum.getKind(), Kind::BITVECTOR_ADD | Kind::BITVECTOR_SUB)
        );
        let nm = node.getNodeManager();
        let children: Vec<Node> = sum
            .begin()
            .map(|child| nm.mkNode(Kind::BITVECTOR_MULT, (child, factor)))
            .collect();
        utils::mkNaryNode(&nm, sum.getKind(), &children)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ SolveEq as u32 }> {
    fn applies(node: &TNode) -> bool {
        !(node.getKind() != Kind::EQUAL
            || (node[0].isVar() && !hasSubterm(&node[1], &node[0], None))
            || (node[1].isVar() && !hasSubterm(&node[0], &node[1], None)))
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let left = &node[0];
        let right = &node[1];
        let size = utils::getSize(left);
        let zero = BitVector::new(size, 0);
        let mut leftConst = BitVector::new(size, 0);
        let mut rightConst = BitVector::new(size, 0);
        let mut leftMap = std_map::map::new();
        let mut rightMap = std_map::map::new();
        if left.getKind() == Kind::BITVECTOR_ADD {
            for child in left {
                updateCoefMap(child, size, &mut leftMap, &mut leftConst);
            }
        } else if left.getKind() == Kind::BITVECTOR_NOT && left[0] == *right {
            return utils::mkFalse(&nm);
        } else {
            updateCoefMap(left, size, &mut leftMap, &mut leftConst);
        }
        if right.getKind() == Kind::BITVECTOR_ADD {
            for child in right {
                updateCoefMap(child, size, &mut rightMap, &mut rightConst);
            }
        } else if right.getKind() == Kind::BITVECTOR_NOT && right[0] == *left {
            return utils::mkFalse(&nm);
        } else {
            updateCoefMap(right, size, &mut rightMap, &mut rightConst);
        }
        let mut childrenLeft = Vec::new();
        let mut childrenRight = Vec::new();
        let mut iLeft = leftMap.iter().peekable();
        let mut iRight = rightMap.iter().peekable();
        let mut changed = false;
        while iLeft.peek().is_some() || iRight.peek().is_some() {
            match (iLeft.peek().copied(), iRight.peek().copied()) {
                (Some((termLeft, coeffLeft)), None) => {
                    addToChildren(termLeft, size, coeffLeft, &mut childrenLeft);
                    iLeft.next();
                }
                (None, Some((termRight, coeffRight))) => {
                    addToChildren(termRight, size, coeffRight, &mut childrenRight);
                    iRight.next();
                }
                (Some((termLeft, coeffLeft)), Some((termRight, coeffRight))) => {
                    if termLeft < termRight {
                        addToChildren(termLeft, size, coeffLeft, &mut childrenLeft);
                        iLeft.next();
                    } else if termRight < termLeft {
                        addToChildren(termRight, size, coeffRight, &mut childrenRight);
                        iRight.next();
                    } else {
                        if coeffLeft > coeffRight {
                            addToChildren(
                                termLeft,
                                size,
                                &(coeffLeft - coeffRight),
                                &mut childrenLeft,
                            );
                        } else if coeffRight > coeffLeft {
                            addToChildren(
                                termRight,
                                size,
                                &(coeffRight - coeffLeft),
                                &mut childrenRight,
                            );
                        }
                        iLeft.next();
                        iRight.next();
                        changed = true;
                    }
                }
                (None, None) => unreachable!(),
            }
        }
        if rightConst != zero {
            changed |= leftConst != zero;
            rightConst = rightConst - &leftConst;
            leftConst = zero.clone();
            if rightConst != zero {
                childrenRight.push(utils::mkConst_bv(&nm, &rightConst));
            }
        } else if leftConst != zero {
            childrenLeft.push(utils::mkConst_bv(&nm, &leftConst));
        }
        if childrenRight.is_empty() && leftConst != zero {
            Assert!(
                childrenLeft.last().unwrap().isConst()
                    && *childrenLeft.last().unwrap().getConst::<BitVector>() == leftConst
            );
            if childrenLeft.len() == 1 {
                return utils::mkFalse(&nm);
            }
            childrenRight.push(utils::mkConst_bv(&nm, &(-leftConst.clone())));
            childrenLeft.pop();
            changed = true;
        }
        let newLeft = if childrenLeft.is_empty() {
            if rightConst != zero {
                Assert!(
                    childrenRight.last().unwrap().isConst()
                        && *childrenRight.last().unwrap().getConst::<BitVector>() == rightConst
                );
                if childrenRight.len() == 1 {
                    return utils::mkFalse(&nm);
                }
                let result = utils::mkConst_bv(&nm, &(-rightConst.clone()));
                childrenRight.pop();
                changed = true;
                result
            } else {
                utils::mkConst(&nm, size, 0)
            }
        } else {
            utils::mkNaryNode(&nm, Kind::BITVECTOR_ADD, &childrenLeft)
        };
        let newRight = if childrenRight.is_empty() {
            utils::mkConst(&nm, size, 0)
        } else {
            utils::mkNaryNode(&nm, Kind::BITVECTOR_ADD, &childrenRight)
        };
        if !changed {
            return Node::from(node);
        }
        if newLeft == newRight {
            Assert!(newLeft == utils::mkConst(&nm, size, 0));
            return utils::mkTrue(&nm);
        }
        if newLeft < newRight {
            newRight.eqNode(&newLeft)
        } else {
            newLeft.eqNode(&newRight)
        }
    }
}

impl RewriteRuleImplementation for RewriteRule<{ BitwiseEq as u32 }> {
    fn applies(node: &TNode) -> bool {
        if node.getKind() != Kind::EQUAL || utils::getSize(&node[0]) != 1 {
            return false;
        }
        let term = if node[0].getKind() == Kind::CONST_BITVECTOR {
            &node[1]
        } else if node[1].getKind() == Kind::CONST_BITVECTOR {
            &node[0]
        } else {
            return false;
        };
        matches!(
            term.getKind(),
            Kind::BITVECTOR_AND
                | Kind::BITVECTOR_OR
                | Kind::BITVECTOR_NOT
                | Kind::BITVECTOR_NAND
                | Kind::BITVECTOR_NOR
                | Kind::BITVECTOR_COMP
                | Kind::BITVECTOR_NEG
        )
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let (term, c) = if node[0].getKind() == Kind::CONST_BITVECTOR {
            (&node[1], node[0].getConst::<BitVector>().clone())
        } else {
            (&node[0], node[1].getConst::<BitVector>().clone())
        };
        let eqOne = c == BitVector::new(1, 1);
        match term.getKind() {
            Kind::BITVECTOR_AND => mkNodeKind(
                if eqOne { Kind::AND } else { Kind::OR },
                term,
                &utils::mkConst(&nm, 1, if eqOne { 1 } else { 0 }),
            ),
            Kind::BITVECTOR_NAND => mkNodeKind(
                if eqOne { Kind::OR } else { Kind::AND },
                term,
                &utils::mkConst(&nm, 1, if eqOne { 0 } else { 1 }),
            ),
            Kind::BITVECTOR_OR => mkNodeKind(
                if eqOne { Kind::OR } else { Kind::AND },
                term,
                &utils::mkConst(&nm, 1, if eqOne { 1 } else { 0 }),
            ),
            Kind::BITVECTOR_NOR => mkNodeKind(
                if eqOne { Kind::AND } else { Kind::OR },
                term,
                &utils::mkConst(&nm, 1, if eqOne { 0 } else { 1 }),
            ),
            Kind::BITVECTOR_NOT => term[0].eqNode(&utils::mkConst_bv(&nm, &(!c))),
            Kind::BITVECTOR_COMP => {
                Assert!(term.getNumChildren() == 2);
                let eq = term[0].eqNode(&term[1]);
                if eqOne { eq } else { eq.notNode() }
            }
            Kind::BITVECTOR_NEG => term[0].eqNode(&utils::mkConst_bv(&nm, &c)),
            _ => Unreachable!(),
        }
    }
}

fn mkNodeKind(k: Kind, node: &TNode, c: &TNode) -> Node {
    let nm = node.getNodeManager();
    let mut nb = NodeBuilder::new(&nm, Some(k));
    for child in node {
        let _ = &mut nb << &child.eqNode(c);
    }
    nb.constructNode()
}

impl RewriteRuleImplementation for RewriteRule<{ NegSub as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_NEG && node[0].getKind() == Kind::BITVECTOR_SUB
    }
    fn apply(node: &TNode) -> Node {
        node.getNodeManager()
            .mkNode(Kind::BITVECTOR_SUB, (&node[0][1], &node[0][0]))
    }
}

impl RewriteRuleImplementation for RewriteRule<{ NegAdd as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_NEG && node[0].getKind() == Kind::BITVECTOR_ADD
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let children: Vec<Node> = node[0]
            .begin()
            .map(|child| nm.mkNode(Kind::BITVECTOR_NEG, child))
            .collect();
        utils::mkNaryNode(&nm, Kind::BITVECTOR_ADD, &children)
    }
}

#[derive(Default)]
struct Count {
    pos: u32,
    neg: u32,
}

// The bitwise passes sort their result. A negated term counted here already
// occurs as a NOT child of the live input, so reconstructing it during the
// hash-map scan finds the existing node rather than allocating in hash order.
impl Count {
    fn new(pos: u32, neg: u32) -> Self {
        Self { pos, neg }
    }
}
fn insert(map: &mut HashMap<TNode, Count>, node: &TNode, neg: bool) {
    if let Some(c) = map.get_mut(node) {
        if neg {
            c.neg += 1;
        } else {
            c.pos += 1;
        }
    } else {
        map.insert(
            node.clone(),
            if neg {
                Count::new(0, 1)
            } else {
                Count::new(1, 0)
            },
        );
    }
}

impl RewriteRuleImplementation for RewriteRule<{ AndSimplify as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_AND
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let mut subterms = HashMap::default();
        let size = utils::getSize(node);
        let mut constant = BitVector::mkOnes(size);
        for current in node {
            if current.getKind() == Kind::CONST_BITVECTOR {
                constant = constant & &*current.getConst::<BitVector>();
            } else if current.getKind() == Kind::BITVECTOR_NOT {
                insert(&mut subterms, &current[0], true);
            } else {
                insert(&mut subterms, current, false);
            }
        }
        let mut children = Vec::new();
        if constant == BitVector::new(size, 0) {
            return utils::mkZero(&nm, size);
        }
        if constant != BitVector::mkOnes(size) {
            children.push(utils::mkConst_bv(&nm, &constant));
        }
        for (term, c) in &subterms {
            if c.pos > 0 && c.neg > 0 {
                return utils::mkZero(&nm, size);
            }
            if c.neg > 0 {
                children.push(nm.mkNode(Kind::BITVECTOR_NOT, term));
            } else {
                children.push(Node::from(term));
            }
        }
        if children.is_empty() {
            return utils::mkOnes(&nm, size);
        }
        utils::mkSortedNode(Kind::BITVECTOR_AND, &mut children)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ FlattenAssocCommutNoDuplicates as u32 }> {
    fn applies(node: &TNode) -> bool {
        matches!(node.getKind(), Kind::BITVECTOR_OR | Kind::BITVECTOR_AND)
            && node.begin().any(|n| n.getKind() == node.getKind())
    }
    fn apply(node: &TNode) -> Node {
        let mut processingStack = vec![Node::from(node)];
        let mut processed = HashSet::default();
        let mut children = Vec::new();
        let kind = node.getKind();
        while let Some(current) = processingStack.pop() {
            if !processed.insert(TNode::from(&current)) {
                continue;
            }
            if current.getKind() == kind {
                processingStack.extend(current.begin().map(Node::from));
            } else {
                children.push(current);
            }
        }
        utils::mkSortedNode(kind, &mut children)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ OrSimplify as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_OR
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let mut subterms = HashMap::default();
        let size = utils::getSize(node);
        let mut constant = BitVector::new(size, 0);
        for current in node {
            if current.getKind() == Kind::CONST_BITVECTOR {
                constant = constant | &*current.getConst::<BitVector>();
            } else if current.getKind() == Kind::BITVECTOR_NOT {
                insert(&mut subterms, &current[0], true);
            } else {
                insert(&mut subterms, current, false);
            }
        }
        let mut children = Vec::new();
        if constant == BitVector::mkOnes(size) {
            return utils::mkOnes(&nm, size);
        }
        if constant != BitVector::new(size, 0) {
            children.push(utils::mkConst_bv(&nm, &constant));
        }
        for (term, c) in &subterms {
            if c.pos > 0 && c.neg > 0 {
                return utils::mkOnes(&nm, size);
            }
            if c.neg > 0 {
                children.push(nm.mkNode(Kind::BITVECTOR_NOT, term));
            } else {
                children.push(Node::from(term));
            }
        }
        if children.is_empty() {
            return utils::mkZero(&nm, size);
        }
        utils::mkSortedNode(Kind::BITVECTOR_OR, &mut children)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ XorSimplify as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_XOR
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let mut subterms = HashMap::default();
        let size = utils::getSize(node);
        let mut constant = BitVector::default();
        let mut const_set = false;
        for current in node {
            if current.getKind() == Kind::CONST_BITVECTOR {
                let bv = current.getConst::<BitVector>().clone();
                if const_set {
                    constant = constant ^ bv;
                } else {
                    const_set = true;
                    constant = bv;
                }
            } else if current.getKind() == Kind::BITVECTOR_NOT {
                insert(&mut subterms, &current[0], true);
            } else {
                insert(&mut subterms, current, false);
            }
        }
        let mut children = Vec::new();
        let mut true_count = 0u32;
        for (term, c) in &subterms {
            let pos = c.pos;
            let neg = c.neg;
            if pos % 2 != 0 && neg % 2 != 0 {
                true_count += 1;
            } else if pos % 2 != 0 {
                children.push(Node::from(term));
            } else if neg % 2 != 0 {
                children.push(nm.mkNode(Kind::BITVECTOR_NOT, term));
            }
        }
        let mut xorConst = Vec::new();
        let true_bv = BitVector::mkOnes(size);
        let false_bv = BitVector::new(size, 0);
        if true_count != 0 {
            xorConst.push(if !true_count.is_multiple_of(2) {
                true_bv
            } else {
                false_bv.clone()
            });
        }
        if const_set {
            xorConst.push(constant);
        }
        if !xorConst.is_empty() {
            let mut result = xorConst[0].clone();
            for value in xorConst.iter().skip(1) {
                result = result ^ value;
            }
            children.push(utils::mkConst_bv(&nm, &result));
        }
        if children.is_empty() {
            return utils::mkConst_bv(&nm, &false_bv);
        }
        utils::mkSortedNode(Kind::BITVECTOR_XOR, &mut children)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ BitwiseSlicing as u32 }> {
    fn applies(node: &TNode) -> bool {
        if !matches!(
            node.getKind(),
            Kind::BITVECTOR_AND | Kind::BITVECTOR_OR | Kind::BITVECTOR_XOR
        ) || utils::getSize(node) == 1
        {
            return false;
        }
        for child in node {
            if child.getKind() == Kind::CONST_BITVECTOR {
                let constant = child.getConst::<BitVector>().clone();
                if constant == BitVector::new(utils::getSize(node), 0) {
                    return false;
                }
                for j in 0..constant.getSize() {
                    if !constant.isBitSet(j) {
                        return true;
                    }
                }
                return false;
            }
        }
        false
    }
    fn apply(node: &TNode) -> Node {
        let mut found_constant = false;
        let mut constant = Node::null();
        let mut other_children = Vec::new();
        for child in node {
            if child.getKind() == Kind::CONST_BITVECTOR && !found_constant {
                constant = Node::from(child);
                found_constant = true;
            } else {
                other_children.push(Node::from(child));
            }
        }
        Assert!(found_constant && other_children.len() == node.getNumChildren() - 1);
        let nm = node.getNodeManager();
        let other = utils::mkNaryNode(&nm, node.getKind(), &other_children);
        let bv_constant = constant.getConst::<BitVector>().clone();
        let mut concat_children = Vec::new();
        let mut start = bv_constant.getSize() as i32 - 1;
        let mut end = start;
        for i in (0..end).rev() {
            if bv_constant.isBitSet((i + 1) as u32) != bv_constant.isBitSet(i as u32) {
                let other_extract = utils::mkExtract(&other, end as u32, start as u32);
                let const_extract = utils::mkExtract(&constant, end as u32, start as u32);
                concat_children.push(nm.mkNode(node.getKind(), (&const_extract, &other_extract)));
                start = i;
                end = i;
            } else {
                start -= 1;
            }
            if i == 0 {
                let other_extract = utils::mkExtract(&other, end as u32, 0);
                let const_extract = utils::mkExtract(&constant, end as u32, 0);
                concat_children.push(nm.mkNode(node.getKind(), (&const_extract, &other_extract)));
            }
        }
        utils::mkConcat(&concat_children)
    }
}
