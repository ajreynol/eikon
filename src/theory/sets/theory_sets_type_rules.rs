//! Port of src/theory/sets/theory_sets_type_rules.{h,cpp}: not yet ported.
//!
//! eikon: the type rules the kinds file names are declared, so that the
//! generated type checker compiles, and stop with `Unimplemented!` until
//! this file is ported.

use std::fmt;

use crate::Unimplemented;
use crate::expr::node::TNode;
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;

pub struct CardTypeRule;

impl CardTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("CardTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("CardTypeRule is not yet ported")
    }
}

pub struct ChooseTypeRule;

impl ChooseTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("ChooseTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("ChooseTypeRule is not yet ported")
    }
}

pub struct EmptySetTypeRule;

impl EmptySetTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("EmptySetTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("EmptySetTypeRule is not yet ported")
    }
}

pub struct InsertTypeRule;

impl InsertTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("InsertTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("InsertTypeRule is not yet ported")
    }
}

pub struct IsSetTypeRule;

impl IsSetTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("IsSetTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("IsSetTypeRule is not yet ported")
    }
}

pub struct MemberTypeRule;

impl MemberTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("MemberTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("MemberTypeRule is not yet ported")
    }
}

pub struct SetEmptyOfTypeTypeRule;

impl SetEmptyOfTypeTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("SetEmptyOfTypeTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("SetEmptyOfTypeTypeRule is not yet ported")
    }
}

pub struct SetsBinaryOperatorTypeRule;

impl SetsBinaryOperatorTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("SetsBinaryOperatorTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("SetsBinaryOperatorTypeRule is not yet ported")
    }

    pub fn computeIsConst(_nodeManager: &NodeManager, _n: &TNode) -> bool {
        Unimplemented!("SetsBinaryOperatorTypeRule is not yet ported")
    }
}

pub struct SingletonTypeRule;

impl SingletonTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("SingletonTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("SingletonTypeRule is not yet ported")
    }

    pub fn computeIsConst(_nodeManager: &NodeManager, _n: &TNode) -> bool {
        Unimplemented!("SingletonTypeRule is not yet ported")
    }
}

pub struct SubsetTypeRule;

impl SubsetTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("SubsetTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("SubsetTypeRule is not yet ported")
    }
}
