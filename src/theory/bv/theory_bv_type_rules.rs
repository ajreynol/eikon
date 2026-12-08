//! Port of src/theory/bv/theory_bv_type_rules.{h,cpp}: not yet ported.
//!
//! eikon: the type rules the kinds file names are declared, so that the
//! generated type checker compiles, and stop with `Unimplemented!` until
//! this file is ported.

use std::fmt;

use crate::Unimplemented;
use crate::expr::node::TNode;
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;

pub struct BitVectorBVPredTypeRule;

impl BitVectorBVPredTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("BitVectorBVPredTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("BitVectorBVPredTypeRule is not yet ported")
    }
}

pub struct BitVectorBitTypeRule;

impl BitVectorBitTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("BitVectorBitTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("BitVectorBitTypeRule is not yet ported")
    }
}

pub struct BitVectorConcatTypeRule;

impl BitVectorConcatTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("BitVectorConcatTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("BitVectorConcatTypeRule is not yet ported")
    }
}

pub struct BitVectorConstantSymbolicTypeRule;

impl BitVectorConstantSymbolicTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("BitVectorConstantSymbolicTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("BitVectorConstantSymbolicTypeRule is not yet ported")
    }
}

pub struct BitVectorConstantTypeRule;

impl BitVectorConstantTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("BitVectorConstantTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("BitVectorConstantTypeRule is not yet ported")
    }
}

pub struct BitVectorEagerAtomTypeRule;

impl BitVectorEagerAtomTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("BitVectorEagerAtomTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("BitVectorEagerAtomTypeRule is not yet ported")
    }
}

pub struct BitVectorExtendTypeRule;

impl BitVectorExtendTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("BitVectorExtendTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("BitVectorExtendTypeRule is not yet ported")
    }
}

pub struct BitVectorExtractTypeRule;

impl BitVectorExtractTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("BitVectorExtractTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("BitVectorExtractTypeRule is not yet ported")
    }
}

pub struct BitVectorFixedWidthTypeRule;

impl BitVectorFixedWidthTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("BitVectorFixedWidthTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("BitVectorFixedWidthTypeRule is not yet ported")
    }
}

pub struct BitVectorITETypeRule;

impl BitVectorITETypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("BitVectorITETypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("BitVectorITETypeRule is not yet ported")
    }
}

pub struct BitVectorPredicateTypeRule;

impl BitVectorPredicateTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("BitVectorPredicateTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("BitVectorPredicateTypeRule is not yet ported")
    }
}

pub struct BitVectorRedTypeRule;

impl BitVectorRedTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("BitVectorRedTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("BitVectorRedTypeRule is not yet ported")
    }
}

pub struct BitVectorRepeatTypeRule;

impl BitVectorRepeatTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("BitVectorRepeatTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("BitVectorRepeatTypeRule is not yet ported")
    }
}

pub struct BitVectorSizeTypeRule;

impl BitVectorSizeTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("BitVectorSizeTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("BitVectorSizeTypeRule is not yet ported")
    }
}

pub struct BitVectorToBVTypeRule;

impl BitVectorToBVTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("BitVectorToBVTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("BitVectorToBVTypeRule is not yet ported")
    }
}
