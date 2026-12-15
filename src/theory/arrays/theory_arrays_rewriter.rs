//! Port of src/theory/arrays/theory_arrays_rewriter.{h,cpp}.
//!
//! Array pre/post rewriting, constant and operator normalization, and named
//! rules. Tracing is omitted, as in the safe build.
//! normalizeConstant's overloads are one function with an optional indexCard.
//! Trait overrides are grouped together, in their source order.

use std::rc::Weak;

use crate::Assert;
use crate::ProofRewriteRule;
use crate::attribute;
use crate::expr::array_store_all::ArrayStoreAll;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::proof::conv_proof_generator::TConvProofGenerator;
use crate::proof::trust_id::TrustId;
use crate::theory::rewriter::Rewriter;
use crate::theory::theory_rewriter::*;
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

pub struct TheoryArraysRewriter {
    pub base: TheoryRewriter_data,
    d_rewriter: Option<Weak<Rewriter>>,
}

impl TheoryArraysRewriter {
    pub fn new(nm: &NodeManager, r: Option<&Rewriter>) -> Self {
        let ret = Self {
            base: TheoryRewriter_data::new(nm),
            d_rewriter: r.map(Rewriter::this),
        };
        for rule in [
            ProofRewriteRule::MACRO_ARRAYS_NORMALIZE_CONSTANT,
            ProofRewriteRule::ARRAYS_SELECT_CONST,
            ProofRewriteRule::MACRO_ARRAYS_NORMALIZE_OP,
        ] {
            ret.registerProofRewriteRule(rule, TheoryRewriteCtx::PRE_DSL);
        }
        ret
    }

    /// @param n The term to rewrite, expected to be a store or select whose
    /// index can be "pushed" beneath indices on the first argument.
    /// @param pg If provided, stores a set of small step rewrites that suffice
    /// to show that n rewrites to the returned term.
    /// @return the result of rewriting n.
    pub fn computeNormalizeOp(&self, n: &Node, pg: Option<&TConvProofGenerator>) -> Node {
        let nm = self.nodeManager();
        let k = n.getKind();
        Assert!(k == Kind::SELECT || k == Kind::STORE);
        let index = Node::from(&n[1]);
        let iconst = index.isConst();
        let mut arr = Node::from(&n[0]);
        let mut indices = Vec::new();
        let mut elems = Vec::new();
        let mut ctermc: Vec<Node> = Vec::new();
        let mut currTerm = n.clone();
        if pg.is_some() {
            ctermc.extend(n.begin().map(Node::from));
        }
        while arr.getKind() == Kind::STORE {
            if arr[1] == *index {
                // process being equal:
                // if store, we are redundant, remove and break
                // if select, we return the element directly
                let ret = Node::from(&arr[if k == Kind::STORE { 0 } else { 2 }]);
                if let Some(pg) = pg {
                    let mut rewTerm = ret.clone();
                    if k == Kind::STORE {
                        rewTerm = nm.mkNode(Kind::STORE, (&rewTerm, &n[1], &n[2]));
                    }
                    // proven by RARE rule array-store-overwrite or array-read-over-write
                    pg.addRewriteStep(
                        &currTerm,
                        &rewTerm,
                        None,
                        Some(false),
                        Some(TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE),
                        None,
                        None,
                    );
                }
                if k == Kind::STORE {
                    arr = ret;
                } else {
                    return ret;
                }
                break;
            }
            // store orders indices only
            if k == Kind::STORE && arr[1] < *index {
                break;
            }
            // success if we can move past
            let success = if iconst {
                arr[1].isConst()
            } else {
                let eq = self.mkEqNode(&Node::from(&arr[1]), &index);
                eq.isConst() && !*eq.getConst::<bool>()
            };
            if success {
                indices.push(Node::from(&arr[1]));
                elems.push(Node::from(&arr[2]));
                arr = Node::from(&arr[0]);
                if let Some(pg) = pg {
                    ctermc[0] = arr.clone();
                    // proven by RARE rule array-read-over-write2 or array-store-swap
                    let prevTerm = currTerm.clone();
                    currTerm = nm.mkNode(k, &ctermc[..]);
                    // the rewrite for the store is a swap, temporarily construct the rhs
                    let mut rewTerm = currTerm.clone();
                    if k == Kind::STORE {
                        rewTerm =
                            nm.mkNode(Kind::STORE, (&rewTerm, &prevTerm[0][1], &prevTerm[0][2]));
                    }
                    pg.addRewriteStep(
                        &prevTerm,
                        &rewTerm,
                        None,
                        Some(false),
                        Some(TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE),
                        None,
                        None,
                    );
                }
            } else {
                break;
            }
        }
        if indices.is_empty() {
            return Node::null();
        }
        if k == Kind::STORE {
            let mut ret = nm.mkNode(Kind::STORE, (&arr, &n[1], &n[2]));
            while !indices.is_empty() {
                ret = nm.mkNode(
                    Kind::STORE,
                    (&ret, indices.last().unwrap(), elems.last().unwrap()),
                );
                indices.pop();
                elems.pop();
            }
            ret
        } else {
            Assert!(k == Kind::SELECT);
            nm.mkNode(Kind::SELECT, (&arr, &n[1]))
        }
    }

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

    fn mkEqNode(&self, a: &Node, b: &Node) -> Node {
        let eq = a.eqNode(b);
        Rewriter::upgrade(&self.d_rewriter)
            .expect("array equality rewriting needs a Rewriter")
            .rewrite(&eq)
    }
}

impl TheoryRewriter for TheoryArraysRewriter {
    fn TheoryRewriter_data(&self) -> &TheoryRewriter_data {
        &self.base
    }

    fn rewriteViaRule(&self, id: ProofRewriteRule, n: &Node) -> Node {
        match id {
            ProofRewriteRule::MACRO_ARRAYS_NORMALIZE_CONSTANT => {
                if n.getKind() == Kind::STORE && n[0].isConst() && n[1].isConst() && n[2].isConst()
                {
                    let nn = Self::normalizeConstant(self.nodeManager(), n, None);
                    if nn != *n {
                        return nn;
                    }
                }
            }
            ProofRewriteRule::ARRAYS_SELECT_CONST => {
                if n.getKind() == Kind::SELECT && n[0].getKind() == Kind::STORE_ALL {
                    return n[0].getConst::<ArrayStoreAll>().getValue().clone();
                }
            }
            ProofRewriteRule::MACRO_ARRAYS_NORMALIZE_OP => {
                if matches!(n.getKind(), Kind::SELECT | Kind::STORE) {
                    return self.computeNormalizeOp(n, None);
                }
            }
            _ => {}
        }
        Node::null()
    }

    fn postRewrite(&self, node: &TNode) -> RewriteResponse {
        let nm = self.nodeManager();
        match node.getKind() {
            Kind::SELECT => {
                let mut store = node[0].clone();
                let index = node[1].clone();
                let mut n: Node;
                while store.getKind() == Kind::STORE {
                    let val = if index == store[1] {
                        true
                    } else if index.isConst() && store[1].isConst() {
                        false
                    } else {
                        n = self.mkEqNode(&Node::from(&store[1]), &Node::from(&index));
                        if n.getKind() != Kind::CONST_BOOLEAN {
                            break;
                        }
                        *n.getConst::<bool>()
                    };
                    if val {
                        return RewriteResponse::new(REWRITE_DONE, Node::from(&store[2]));
                    }
                    store = store[0].clone();
                }
                if store.getKind() == Kind::STORE_ALL {
                    n = store.getConst::<ArrayStoreAll>().getValue().clone();
                    Assert!(n.isConst());
                    return RewriteResponse::new(REWRITE_DONE, n);
                } else if store != node[0] {
                    n = nm.mkNode(Kind::SELECT, (&store, &index));
                    return RewriteResponse::new(REWRITE_DONE, n);
                }
            }
            Kind::STORE => {
                let mut store = node[0].clone();
                let value = node[2].clone();
                if value.getKind() == Kind::SELECT && value[0] == store && value[1] == node[1] {
                    return RewriteResponse::new(REWRITE_DONE, Node::from(&store));
                }
                let index = node[1].clone();
                if store.isConst() && index.isConst() && value.isConst() {
                    let n = Self::normalizeConstant(nm, node, None);
                    Assert!(n.isConst());
                    return RewriteResponse::new(REWRITE_DONE, n);
                }
                if store.getKind() == Kind::STORE {
                    let val = if index == store[1] {
                        true
                    } else if index.isConst() && store[1].isConst() {
                        false
                    } else {
                        let eq = self.mkEqNode(&Node::from(&store[1]), &Node::from(&index));
                        if eq.getKind() != Kind::CONST_BOOLEAN {
                            return RewriteResponse::new(REWRITE_DONE, Node::from(node));
                        }
                        *eq.getConst::<bool>()
                    };
                    if val {
                        let result = nm.mkNode(Kind::STORE, (&store[0], &index, &value));
                        return RewriteResponse::new(REWRITE_AGAIN, result);
                    } else if index < store[1] {
                        let mut indices = vec![store[1].clone()];
                        let mut elements = vec![store[2].clone()];
                        store = store[0].clone();
                        let mut n: Node;
                        while store.getKind() == Kind::STORE {
                            let val = if index == store[1] {
                                true
                            } else if index.isConst() && store[1].isConst() {
                                false
                            } else {
                                n = self.mkEqNode(&Node::from(&store[1]), &Node::from(&index));
                                if n.getKind() != Kind::CONST_BOOLEAN {
                                    break;
                                }
                                *n.getConst::<bool>()
                            };
                            if val {
                                store = store[0].clone();
                                break;
                            } else if index >= store[1] {
                                break;
                            }
                            indices.push(store[1].clone());
                            elements.push(store[2].clone());
                            store = store[0].clone();
                        }
                        if value.getKind() == Kind::SELECT && value[0] == store && value[1] == index
                        {
                            n = Node::from(&store);
                        } else {
                            n = nm.mkNode(Kind::STORE, (&store, &index, &value));
                        }
                        while !indices.is_empty() {
                            n = nm.mkNode(
                                Kind::STORE,
                                (&n, indices.last().unwrap(), elements.last().unwrap()),
                            );
                            indices.pop();
                            elements.pop();
                        }
                        Assert!(n != *node);
                        return RewriteResponse::new(REWRITE_AGAIN_FULL, n);
                    }
                }
            }
            Kind::EQUAL => {
                if node[0] == node[1] {
                    return RewriteResponse::new(REWRITE_DONE, nm.mkConst(&true));
                } else if node[0].isConst() && node[1].isConst() {
                    return RewriteResponse::new(REWRITE_DONE, nm.mkConst(&false));
                }
                if node[0] > node[1] {
                    let n = nm.mkNode(node.getKind(), (&node[1], &node[0]));
                    return RewriteResponse::new(REWRITE_DONE, n);
                }
            }
            _ => {}
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(node))
    }

    fn preRewrite(&self, node: &TNode) -> RewriteResponse {
        let nm = self.nodeManager();
        match node.getKind() {
            Kind::SELECT => {
                let mut store = node[0].clone();
                let index = node[1].clone();
                while store.getKind() == Kind::STORE {
                    let val = if index == store[1] {
                        true
                    } else if index.isConst() && store[1].isConst() {
                        false
                    } else {
                        break;
                    };
                    if val {
                        return RewriteResponse::new(REWRITE_AGAIN, Node::from(&store[2]));
                    }
                    store = store[0].clone();
                }
                if store.getKind() == Kind::STORE_ALL {
                    let n = store.getConst::<ArrayStoreAll>().getValue().clone();
                    Assert!(n.isConst());
                    return RewriteResponse::new(REWRITE_DONE, n);
                } else if store != node[0] {
                    let n = nm.mkNode(Kind::SELECT, (&store, &index));
                    return RewriteResponse::new(REWRITE_DONE, n);
                }
            }
            Kind::STORE => {
                let store = node[0].clone();
                let value = node[2].clone();
                if value.getKind() == Kind::SELECT && value[0] == store && value[1] == node[1] {
                    return RewriteResponse::new(REWRITE_AGAIN, Node::from(&store));
                }
                if store.getKind() == Kind::STORE {
                    let index = node[1].clone();
                    let val = if index == store[1] {
                        true
                    } else if index.isConst() && store[1].isConst() {
                        false
                    } else {
                        return RewriteResponse::new(REWRITE_DONE, Node::from(node));
                    };
                    if val {
                        let n = nm.mkNode(Kind::STORE, (&store[0], &index, &value));
                        return RewriteResponse::new(REWRITE_AGAIN, n);
                    }
                }
            }
            Kind::EQUAL if node[0] == node[1] => {
                return RewriteResponse::new(REWRITE_DONE, nm.mkConst(&true));
            }
            _ => {}
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(node))
    }
}
