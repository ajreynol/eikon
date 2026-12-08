//! Port of src/theory/arrays/theory_arrays_type_rules.{h,cpp}.
//!
//! Typing and cardinality rules for the theory of arrays.
//!
//! Not yet ported, because they need the type properties
//! (expr/type_properties, with `TypeNode::getCardinalityClass` and
//! `TypeNode::getCardinality`): `ArrayStoreTypeRule::computeIsConst`, which
//! stops with `Unimplemented!` until then, and `ArraysProperties`.
//!
//! Not ported: `ArrayLambdaTypeRule`, the type rule of `ARRAY_LAMBDA`, which
//! nothing in cvc5 builds; and `ArrayEqRangeTypeRule`, the type rule of
//! `EQ_RANGE` (`eqrange`), which safe mode means to exclude (`--arrays-exp` is
//! expert) although cvc5 lets some inputs with it through
//! (docs/cvc5-changes.md, "`eqrange` gets past safe mode"). Both kinds are
//! deleted (docs/porting.md, "Safe mode decides the scope").

use std::fmt;

use crate::expr::array_store_all::ArrayStoreAll;
use crate::expr::kind::Kind;
use crate::expr::node::TNode;
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::{Assert, Unimplemented};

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

    pub fn computeIsConst(_nodeManager: &NodeManager, _n: &TNode) -> bool {
        Unimplemented!(
            "ArrayStoreTypeRule::computeIsConst waits for the type properties \
             (TypeNode::getCardinalityClass, TypeNode::getCardinality)"
        )
    }
}
