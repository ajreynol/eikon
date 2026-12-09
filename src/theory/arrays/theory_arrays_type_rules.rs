//! Port of src/theory/arrays/theory_arrays_type_rules.{h,cpp}.
//!
//! Typing and cardinality rules for the theory of arrays.
//!
//! Not ported: `ArrayLambdaTypeRule`, the type rule of `ARRAY_LAMBDA`, which
//! nothing in cvc5 builds; and `ArrayEqRangeTypeRule`, the type rule of
//! `EQ_RANGE` (`eqrange`), which safe mode means to exclude (`--arrays-exp` is
//! expert) although cvc5 lets some inputs with it through
//! (docs/cvc5-changes.md, "`eqrange` gets past safe mode"). Both kinds are
//! deleted (docs/porting.md, "Safe mode decides the scope").

use std::fmt;

use crate::Assert;
use crate::expr::array_store_all::ArrayStoreAll;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::theory::arrays::theory_arrays_rewriter::{
    getMostFrequentValue, getMostFrequentValueCount, setMostFrequentValue,
    setMostFrequentValueCount,
};
use crate::theory::builtin;
use crate::util::cardinality::{Cardinality, CardinalityComparison};
use crate::util::cardinality_class::CardinalityClass;

pub struct ArraySelectTypeRule;

impl ArraySelectTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Assert!(n.getKind() == Kind::SELECT);
        let arrayType = n[0].getTypeOrNull(None);
        if check {
            if !arrayType.isMaybeKind(Kind::ARRAY_TYPE) {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "array select operating on non-array");
                }
                return TypeNode::null();
            }
            let indexType = n[1].getTypeOrNull(None);
            if !indexType.isComparableTo(&arrayType.getArrayIndexType()) {
                if let Some(errOut) = errOut {
                    let _ = write!(
                        errOut,
                        "array select not indexed with correct type for array"
                    );
                }
                return TypeNode::null();
            }
        }
        if arrayType.isAbstract() {
            // if selecting from a (fully) abstract array, the return is unknown.
            return nodeManager.mkAbstractType(Kind::ABSTRACT_TYPE);
        }
        // otherwise
        arrayType.getArrayConstituentType()
    }
}

pub struct ArrayStoreTypeRule;

impl ArrayStoreTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        if n.getKind() == Kind::STORE {
            let arrayType = n[0].getTypeOrNull(None);
            if check && !arrayType.isMaybeKind(Kind::ARRAY_TYPE) {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "array store operating on non-array");
                }
                return TypeNode::null();
            }
            let indexType = n[1].getTypeOrNull(None);
            let aindexType = arrayType.getArrayIndexType();
            let indexjoin = indexType.leastUpperBound(&aindexType);
            if indexjoin.isNull() {
                if let Some(errOut) = errOut {
                    let _ = write!(
                        errOut,
                        "array store not indexed with correct type for array"
                    );
                }
                return TypeNode::null();
            }
            let valueType = n[2].getTypeOrNull(None);
            let avalueType = arrayType.getArrayConstituentType();
            let valuejoin = valueType.leastUpperBound(&avalueType);
            if valuejoin.isNull() {
                if let Some(errOut) = errOut {
                    let _ = write!(
                        errOut,
                        "array store not assigned with correct type for array"
                    );
                }
                return TypeNode::null();
            }
            NodeManager::mkArrayType(&indexjoin, &valuejoin)
        } else {
            Assert!(n.getKind() == Kind::STORE_ALL);
            let storeAll = n.getConst::<ArrayStoreAll>();
            storeAll.getType().clone()
        }
    }

    pub fn computeIsConst(_nodeManager: &NodeManager, n: &TNode) -> bool {
        Assert!(n.getKind() == Kind::STORE);

        let mut store: TNode = n[0].clone();
        let index: TNode = n[1].clone();
        let value: TNode = n[2].clone();

        // A constant must have only constant children and be in normal form
        // If any child is non-const, this is not a constant
        if !store.isConst() || !index.isConst() || !value.isConst() {
            return false;
        }

        // Normal form for nested stores is just ordering by index but also need to
        // check that we are not writing to default value
        if store.getKind() == Kind::STORE && !(store[1] < index) {
            return false;
        }

        let mut depth: u32 = 1;
        let mut valCount: u32 = 1;
        while store.getKind() == Kind::STORE {
            depth += 1;
            if store[2] == value {
                valCount += 1;
            }
            store = store[0].clone();
        }
        Assert!(store.getKind() == Kind::STORE_ALL);
        let storeAll: ArrayStoreAll = store.getConst::<ArrayStoreAll>().clone();
        let defaultValue: Node = storeAll.getValue().clone();
        if value == defaultValue {
            return false;
        }

        let itype: TypeNode = index.getType(None);
        let itcc: CardinalityClass = itype.getCardinalityClass();

        if itcc != CardinalityClass::FINITE && itcc != CardinalityClass::ONE {
            return true;
        }

        // Get the cardinality of the index type
        let indexCard: Cardinality = itype.getCardinality();

        if indexCard.isInfinite() {
            return true;
        }

        // When index sort is finite, we have to check whether there is any value
        // that is written to more than the default value.  If so, it is not in
        // normal form.

        // Get the most frequently written value for n[0]
        let mut mostFrequentValue: TNode = TNode::null();
        let mut mostFrequentValueCount: u32 = 0;
        store = n[0].clone();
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
        let compare: CardinalityComparison =
            indexCard.compare(&Cardinality::from((mostFrequentValueCount + depth) as i64));
        Assert!(compare != Cardinality::UNKNOWN);
        if compare == Cardinality::LESS
            || (compare == Cardinality::EQUAL && !(defaultValue < mostFrequentValue))
        {
            return false;
        }
        setMostFrequentValue(n, &mostFrequentValue);
        setMostFrequentValueCount(n, mostFrequentValueCount as u64);
        true
    }
}

pub struct ArraysProperties;

impl ArraysProperties {
    pub fn computeCardinality(r#type: &TypeNode) -> Cardinality {
        Assert!(r#type.getKind() == Kind::ARRAY_TYPE);

        let indexCard: Cardinality = r#type.index(0).getCardinality();
        let valueCard: Cardinality = r#type.index(1).getCardinality();

        valueCard ^ indexCard
    }

    pub fn isWellFounded(r#type: &TypeNode) -> bool {
        r#type.index(0).isWellFounded() && r#type.index(1).isWellFounded()
    }

    pub fn mkGroundTerm(r#type: &TypeNode) -> Node {
        Assert!(r#type.getKind() == Kind::ARRAY_TYPE);
        let elemType: TypeNode = r#type.getArrayConstituentType();
        let elem: Node = NodeManager::mkGroundTerm(&elemType);
        if elem.isConst() {
            return r#type
                .getNodeManager()
                .mkConst(&ArrayStoreAll::new(r#type, &elem));
        }
        // Note the distinction between mkGroundTerm and mkGroundValue. While
        // an arbitrary value can be obtained by calling the type enumerator here,
        // that is wrong for types that are not closed enumerable since it may
        // return a term containing values that should not appear in e.g. assertions.
        // For example, arrays whose element type is an uninterpreted sort will
        // incorrectly introduce uninterpreted sort values if this is done.
        // It is currently infeasible to construct an ArrayStoreAll with the element
        // type's mkGroundTerm as an argument when that term is not constant.
        // Thus, we must simply return a fresh Skolem here, using the same utility
        // as that of uninterpreted sorts.
        builtin::SortProperties::mkGroundTerm(r#type)
    }
}
