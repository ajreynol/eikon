//! Port of src/theory/arrays/theory_arrays_type_rules.{h,cpp}: not yet ported.
//!
//! eikon: the type rules the kinds file names are declared, so that the
//! generated type checker compiles, and stop with `Unimplemented!` until
//! this file is ported.

use std::fmt;

use crate::Unimplemented;
use crate::expr::node::TNode;
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;

pub struct ArrayEqRangeTypeRule;

impl ArrayEqRangeTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("ArrayEqRangeTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("ArrayEqRangeTypeRule is not yet ported")
    }
}

pub struct ArraySelectTypeRule;

impl ArraySelectTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("ArraySelectTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("ArraySelectTypeRule is not yet ported")
    }
}

pub struct ArrayStoreTypeRule;

impl ArrayStoreTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("ArrayStoreTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("ArrayStoreTypeRule is not yet ported")
    }

    pub fn computeIsConst(_nodeManager: &NodeManager, _n: &TNode) -> bool {
        Unimplemented!("ArrayStoreTypeRule is not yet ported")
    }
}
