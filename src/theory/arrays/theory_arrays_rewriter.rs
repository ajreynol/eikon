//! Port of src/theory/arrays/theory_arrays_rewriter.{h,cpp}.
//!
//! Ported: the attributes and functions for the most frequent value of an
//! array constant, which the type rule of `STORE` uses
//! (`ArrayStoreTypeRule::computeIsConst`), and the static
//! `TheoryArraysRewriter::normalizeConstant`, which the array enumerator
//! uses. Its two overloads, with and without the cardinality of the index
//! type, are one function whose `indexCard` is an `Option`.
//!
//! Not yet ported: the rest of `TheoryArraysRewriter`, a `TheoryRewriter`,
//! which waits for the rewriter; until then the class has no members but
//! `normalizeConstant`.

use crate::Assert;
use crate::attribute;
use crate::expr::array_store_all::ArrayStoreAll;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::theory::type_enumerator::TypeEnumerator;
use crate::util::cardinality::{Cardinality, CardinalityComparison};
use crate::util::cardinality_class::CardinalityClass;
use crate::util::hash::{HashMap, HashSet};

pub mod attr {
    pub struct ArrayConstantMostFrequentValueTag;
    pub struct ArrayConstantMostFrequentValueCountTag;
}

attribute!(
    pub ArrayConstantMostFrequentValueCountAttr =
        Attribute<attr::ArrayConstantMostFrequentValueCountTag, u64>
);
attribute!(
    pub ArrayConstantMostFrequentValueAttr = Attribute<attr::ArrayConstantMostFrequentValueTag, Node>
);

pub fn getMostFrequentValue(store: &TNode) -> Node {
    store.getAttribute(ArrayConstantMostFrequentValueAttr)
}
pub fn getMostFrequentValueCount(store: &TNode) -> u64 {
    store.getAttribute(ArrayConstantMostFrequentValueCountAttr)
}

pub fn setMostFrequentValue(store: &TNode, value: &TNode) {
    store.setAttribute(ArrayConstantMostFrequentValueAttr, Node::from(value))
}
pub fn setMostFrequentValueCount(store: &TNode, count: u64) {
    store.setAttribute(ArrayConstantMostFrequentValueCountAttr, count)
}

pub struct TheoryArraysRewriter;

impl TheoryArraysRewriter {
    /// Normalize a constant whose index type has cardinality indexCard
    ///
    /// eikon: and, with `indexCard` `None`, cvc5's `normalizeConstant(nm,
    /// node)`:
    ///
    /// Puts array constant node into normal form. This is so that array
    /// constants that are distinct nodes are semantically disequal.
    ///
    /// This method should only be called on STORE chains whose AST is built
    /// from constant terms only.
    pub fn normalizeConstant(
        nm: &NodeManager,
        node: &TNode,
        indexCard: Option<&Cardinality>,
    ) -> Node {
        let Some(indexCard) = indexCard else {
            if node.isConst() {
                return Node::from(node);
            }
            let ret: Node;
            let tn: TypeNode = node[1].getType(None);
            let tcc: CardinalityClass = tn.getCardinalityClass();
            if tcc == CardinalityClass::FINITE || tcc == CardinalityClass::ONE {
                ret = TheoryArraysRewriter::normalizeConstant(nm, node, Some(&tn.getCardinality()));
            } else {
                ret =
                    TheoryArraysRewriter::normalizeConstant(nm, node, Some(&Cardinality::INTEGERS));
            }
            Assert!(
                ret.isConst(),
                "Non-constant after normalization: {}",
                ret.toString()
            );
            return ret;
        };

        // this function is called by printers when using the option "--model-u-dt-enum"
        let mut store: TNode = node[0].clone();
        let index: TNode = node[1].clone();
        let value: TNode = node[2].clone();

        let mut indices: Vec<TNode> = Vec::new();
        let mut elements: Vec<TNode> = Vec::new();

        // Normal form for nested stores is just ordering by index - but also need
        // to check if we are writing to default value

        // Go through nested stores looking for where to insert index
        // Also check whether we are replacing an existing store
        let mut replacedValue: TNode = TNode::null();
        let mut depth: u32 = 1;
        let mut valCount: u32 = 1;
        while store.getKind() == Kind::STORE {
            if index == store[1] {
                replacedValue = store[2].clone();
                store = store[0].clone();
                break;
            } else if index >= store[1] {
                break;
            }
            if value == store[2] {
                valCount += 1;
            }
            depth += 1;
            indices.push(store[1].clone());
            elements.push(store[2].clone());
            store = store[0].clone();
        }
        let mut n: Node = Node::from(&store);

        // Get the default value at the bottom of the nested stores
        while store.getKind() == Kind::STORE {
            if value == store[2] {
                valCount += 1;
            }
            depth += 1;
            store = store[0].clone();
        }
        Assert!(store.getKind() == Kind::STORE_ALL);
        let storeAll: ArrayStoreAll = store.getConst::<ArrayStoreAll>().clone();
        let defaultValue: Node = storeAll.getValue().clone();

        // Check if we are writing to default value - if so the store
        // to index can be ignored
        if value == defaultValue {
            if replacedValue.isNull() {
                // Quick exit - if writing to default value and nothing was
                // replaced, we can just return node[0]
                return Node::from(&node[0]);
            }
            // else rebuild the store without the replaced write and then exit
        } else {
            n = nm.mkNode(Kind::STORE, (&n, &index, &value));
        }

        // Build the rest of the store after inserting/deleting
        while !indices.is_empty() {
            n = nm.mkNode(
                Kind::STORE,
                (&n, indices.last().unwrap(), elements.last().unwrap()),
            );
            indices.pop();
            elements.pop();
        }

        // Ready to exit if write was to the default value (see previous comment)
        if value == defaultValue {
            return n;
        }

        if indexCard.isInfinite() {
            return n;
        }

        // When index sort is finite, we have to check whether there is any value
        // that is written to more than the default value.  If so, it must become
        // the new default value

        let mut mostFrequentValue: TNode = TNode::null();
        let mut mostFrequentValueCount: u32 = 0;
        store = node[0].clone();
        if store.getKind() == Kind::STORE {
            mostFrequentValue = (*getMostFrequentValue(&store)).clone();
            mostFrequentValueCount = getMostFrequentValueCount(&store) as u32;
        }

        // Compute the most frequently written value for n
        if valCount > mostFrequentValueCount
            || (valCount == mostFrequentValueCount && value < mostFrequentValue)
        {
            mostFrequentValue = value.clone();
            mostFrequentValueCount = valCount;
        }

        // Need to make sure the default value count is larger, or the same and the
        // default value is expression-order-less-than nextValue
        let mut compare: CardinalityComparison =
            indexCard.compare(&Cardinality::from((mostFrequentValueCount + depth) as i64));
        Assert!(compare != Cardinality::UNKNOWN);
        if compare == Cardinality::GREATER
            || (compare == Cardinality::EQUAL && (defaultValue < mostFrequentValue))
        {
            return n;
        }

        // Bad case: have to recompute value counts and/or possibly switch out
        // default value
        store = (*n).clone();
        let mut indexSet: HashSet<TNode> = HashSet::default();
        let mut elementsMap: HashMap<TNode, u32> = HashMap::default();
        let mut count: u32;
        let mut max: u32 = 0;
        let mut maxValue: TNode = TNode::null();
        while store.getKind() == Kind::STORE {
            indices.push(store[1].clone());
            indexSet.insert(store[1].clone());
            elements.push(store[2].clone());
            if let Some(it) = elementsMap.get_mut(&store[2]) {
                *it += 1;
                count = *it;
            } else {
                elementsMap.insert(store[2].clone(), 1);
                count = 1;
            }
            if count > max || (count == max && store[2] < maxValue) {
                max = count;
                maxValue = store[2].clone();
            }
            store = store[0].clone();
        }

        Assert!(depth as usize == indices.len());
        compare = indexCard.compare(&Cardinality::from((max + depth) as i64));
        Assert!(compare != Cardinality::UNKNOWN);
        if compare == Cardinality::GREATER
            || (compare == Cardinality::EQUAL && (defaultValue < maxValue))
        {
            Assert!(!replacedValue.isNull() && mostFrequentValue == replacedValue);
            return n;
        }

        // Out of luck: have to swap out default value

        // Enumerate values from index type into newIndices and sort
        let mut newIndices: Vec<Node> = Vec::new();
        let mut te = TypeEnumerator::new(&index.getType(None), None);
        let mut needToSort = false;
        let mut numTe: u32 = 0;
        while !te.isFinished()
            && (!indexCard.isFinite() || numTe < indexCard.getFiniteCardinality().toUnsignedInt())
        {
            if !indexSet.contains(&*te.star()) {
                if !newIndices.is_empty() && !(*newIndices.last().unwrap() < te.star()) {
                    needToSort = true;
                }
                newIndices.push(te.star());
            }
            numTe += 1;
            te.inc();
        }
        Assert!(
            indexCard.compare(&Cardinality::from(
                (newIndices.len() + depth as usize) as i64
            )) == Cardinality::EQUAL
        );
        if needToSort {
            newIndices.sort();
        }

        n = nm.mkConst(&ArrayStoreAll::new(
            &node.getType(None),
            &Node::from(&maxValue),
        ));
        let mut itNew = 0;
        let it_end = newIndices.len();
        while itNew != it_end || !indices.is_empty() {
            if itNew != it_end
                && (indices.is_empty() || newIndices[itNew] < *indices.last().unwrap())
            {
                n = nm.mkNode(Kind::STORE, (&n, &newIndices[itNew], &defaultValue));
                itNew += 1;
            } else if itNew == it_end || *indices.last().unwrap() < newIndices[itNew] {
                if *elements.last().unwrap() != maxValue {
                    n = nm.mkNode(
                        Kind::STORE,
                        (&n, indices.last().unwrap(), elements.last().unwrap()),
                    );
                }
                indices.pop();
                elements.pop();
            }
        }
        n
    }
}
