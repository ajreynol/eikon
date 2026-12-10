//! Port of src/theory/bv/theory_bv_rewrite_rules_core.h.
//!
//! Core BV rule specializations. Tracing is omitted, as in the safe build.

use super::theory_bv_rewrite_rules::*;
use super::utils;
use crate::expr::node::{Node, TNode};
use crate::expr::node_builder::NodeBuilder;
use crate::{BitVector, Kind};

impl RewriteRuleImplementation for RewriteRule<{ ConcatFlatten as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_CONCAT
    }
    fn apply(node: &TNode) -> Node {
        let nm = node.getNodeManager();
        let mut result = NodeBuilder::new(&nm, Some(Kind::BITVECTOR_CONCAT));
        let mut processing_stack = vec![Node::from(node)];
        while let Some(current) = processing_stack.pop() {
            if current.getKind() == Kind::BITVECTOR_CONCAT {
                for child in current.rbegin() {
                    processing_stack.push(Node::from(child));
                }
            } else {
                let _ = &mut result << &current;
            }
        }
        result.constructNode()
    }
}

impl RewriteRuleImplementation for RewriteRule<{ ConcatExtractMerge as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_CONCAT
    }
    fn apply(node: &TNode) -> Node {
        let mut mergedExtracts = Vec::new();
        let mut current = Node::from(&node[0]);
        let mut mergeStarted = false;
        let mut currentHigh = 0;
        let mut currentLow = 0;
        for i in 1..node.getNumChildren() {
            let next = Node::from(&node[i]);
            if current.getKind() != Kind::BITVECTOR_EXTRACT {
                mergedExtracts.push(current);
                current = next;
                continue;
            } else if !mergeStarted {
                currentHigh = utils::getExtractHigh(&current);
                currentLow = utils::getExtractLow(&current);
            }
            let mut merged = false;
            if next.getKind() == Kind::BITVECTOR_EXTRACT && current[0] == next[0] {
                let nextHigh = utils::getExtractHigh(&next);
                let nextLow = utils::getExtractLow(&next);
                if nextHigh + 1 == currentLow {
                    currentLow = nextLow;
                    mergeStarted = true;
                    merged = true;
                }
            }
            if !merged {
                if !mergeStarted {
                    mergedExtracts.push(current);
                } else {
                    mergedExtracts.push(utils::mkExtract(&current[0], currentHigh, currentLow));
                }
                current = next;
                mergeStarted = false;
            }
        }
        if !mergeStarted {
            mergedExtracts.push(current);
        } else {
            mergedExtracts.push(utils::mkExtract(&current[0], currentHigh, currentLow));
        }
        utils::mkConcat(&mergedExtracts)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ ConcatConstantMerge as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_CONCAT
    }
    fn apply(node: &TNode) -> Node {
        let mut mergedConstants = Vec::new();
        let mut i = 0;
        let end = node.getNumChildren();
        while i < end {
            if node[i].getKind() != Kind::CONST_BITVECTOR {
                mergedConstants.push(Node::from(&node[i]));
                i += 1;
            } else {
                let mut j = i + 1;
                while j < end && node[j].getKind() == Kind::CONST_BITVECTOR {
                    j += 1;
                }
                let mut current = node[i].getConst::<BitVector>().clone();
                for k in i + 1..j {
                    current = current.concat(&node[k].getConst::<BitVector>());
                }
                mergedConstants.push(utils::mkConst_bv(&node.getNodeManager(), &current));
                i = j;
            }
        }
        utils::mkConcat(&mergedConstants)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ ExtractWhole as u32 }> {
    fn applies(node: &TNode) -> bool {
        if node.getKind() != Kind::BITVECTOR_EXTRACT {
            return false;
        }
        let length = utils::getSize(&node[0]);
        let extractHigh = utils::getExtractHigh(node);
        if extractHigh != length - 1 {
            return false;
        }
        utils::getExtractLow(node) == 0
    }
    fn apply(node: &TNode) -> Node {
        Node::from(&node[0])
    }
}

impl RewriteRuleImplementation for RewriteRule<{ ExtractConstant as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_EXTRACT && node[0].getKind() == Kind::CONST_BITVECTOR
    }
    fn apply(node: &TNode) -> Node {
        let child = Node::from(&node[0]);
        let childValue = child.getConst::<BitVector>().clone();
        utils::mkConst_bv(
            &node.getNodeManager(),
            &childValue.extract(utils::getExtractHigh(node), utils::getExtractLow(node)),
        )
    }
}

impl RewriteRuleImplementation for RewriteRule<{ ExtractConcat as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_EXTRACT && node[0].getKind() == Kind::BITVECTOR_CONCAT
    }
    fn apply(node: &TNode) -> Node {
        let mut extract_high = utils::getExtractHigh(node) as i32;
        let mut extract_low = utils::getExtractLow(node) as i32;
        let mut resultChildren = Vec::new();
        let concat = Node::from(&node[0]);
        for concatChild in concat.rbegin() {
            if extract_high < 0 {
                break;
            }
            let concatChildSize = utils::getSize(concatChild) as i32;
            if extract_low < concatChildSize {
                let extract_start = extract_low.max(0);
                let extract_end = extract_high.min(concatChildSize - 1);
                resultChildren.push(utils::mkExtract(
                    concatChild,
                    extract_end as u32,
                    extract_start as u32,
                ));
            }
            extract_low -= concatChildSize;
            extract_high -= concatChildSize;
        }
        resultChildren.reverse();
        utils::mkConcat(&resultChildren)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ ExtractExtract as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::BITVECTOR_EXTRACT && node[0].getKind() == Kind::BITVECTOR_EXTRACT
    }
    fn apply(node: &TNode) -> Node {
        let mut j = 0;
        let mut child = Node::from(&node[0]);
        loop {
            j += utils::getExtractLow(&child);
            child = Node::from(&child[0]);
            if child.getKind() != Kind::BITVECTOR_EXTRACT {
                break;
            }
        }
        let k = utils::getExtractHigh(node);
        let l = utils::getExtractLow(node);
        utils::mkExtract(&child, k + j, l + j)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ FailEq as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::EQUAL
            && node[0].getKind() == Kind::CONST_BITVECTOR
            && node[1].getKind() == Kind::CONST_BITVECTOR
            && node[0] != node[1]
    }
    fn apply(node: &TNode) -> Node {
        utils::mkFalse(&node.getNodeManager())
    }
}

impl RewriteRuleImplementation for RewriteRule<{ SimplifyEq as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::EQUAL && node[0] == node[1]
    }
    fn apply(node: &TNode) -> Node {
        utils::mkTrue(&node.getNodeManager())
    }
}

impl RewriteRuleImplementation for RewriteRule<{ ReflexivityEq as u32 }> {
    fn applies(node: &TNode) -> bool {
        node.getKind() == Kind::EQUAL && node[0] > node[1]
    }
    fn apply(node: &TNode) -> Node {
        node[1].eqNode(&node[0])
    }
}
