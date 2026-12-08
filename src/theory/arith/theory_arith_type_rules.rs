//! Port of src/theory/arith/theory_arith_type_rules.{h,cpp}: not yet ported.
//!
//! eikon: the type rules the kinds file names are declared, so that the
//! generated type checker compiles, and stop with `Unimplemented!` until
//! this file is ported.

use std::fmt;

use crate::Unimplemented;
use crate::expr::node::TNode;
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;

pub struct ArithConstantTypeRule;

impl ArithConstantTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("ArithConstantTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("ArithConstantTypeRule is not yet ported")
    }
}

pub struct ArithOperatorTypeRule;

impl ArithOperatorTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("ArithOperatorTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("ArithOperatorTypeRule is not yet ported")
    }
}

pub struct ArithRelationTypeRule;

impl ArithRelationTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("ArithRelationTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("ArithRelationTypeRule is not yet ported")
    }
}
