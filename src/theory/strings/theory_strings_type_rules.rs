//! Port of src/theory/strings/theory_strings_type_rules.{h,cpp}: not yet ported.
//!
//! eikon: the type rules the kinds file names are declared, so that the
//! generated type checker compiles, and stop with `Unimplemented!` until
//! this file is ported.

use std::fmt;

use crate::Unimplemented;
use crate::expr::node::TNode;
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;

pub struct ConstSequenceTypeRule;

impl ConstSequenceTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("ConstSequenceTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("ConstSequenceTypeRule is not yet ported")
    }
}

pub struct RegExpRangeTypeRule;

impl RegExpRangeTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("RegExpRangeTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("RegExpRangeTypeRule is not yet ported")
    }
}

pub struct SeqEmptyOfTypeTypeRule;

impl SeqEmptyOfTypeTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("SeqEmptyOfTypeTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("SeqEmptyOfTypeTypeRule is not yet ported")
    }
}

pub struct SeqNthTypeRule;

impl SeqNthTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("SeqNthTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("SeqNthTypeRule is not yet ported")
    }
}

pub struct SeqUnitTypeRule;

impl SeqUnitTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("SeqUnitTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("SeqUnitTypeRule is not yet ported")
    }
}

pub struct StringAtTypeRule;

impl StringAtTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("StringAtTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("StringAtTypeRule is not yet ported")
    }
}

pub struct StringConcatTypeRule;

impl StringConcatTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("StringConcatTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("StringConcatTypeRule is not yet ported")
    }
}

pub struct StringIndexOfTypeRule;

impl StringIndexOfTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("StringIndexOfTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("StringIndexOfTypeRule is not yet ported")
    }
}

pub struct StringRelationTypeRule;

impl StringRelationTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("StringRelationTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("StringRelationTypeRule is not yet ported")
    }
}

pub struct StringReplaceTypeRule;

impl StringReplaceTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("StringReplaceTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("StringReplaceTypeRule is not yet ported")
    }
}

pub struct StringStrToBoolTypeRule;

impl StringStrToBoolTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("StringStrToBoolTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("StringStrToBoolTypeRule is not yet ported")
    }
}

pub struct StringStrToIntTypeRule;

impl StringStrToIntTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("StringStrToIntTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("StringStrToIntTypeRule is not yet ported")
    }
}

pub struct StringStrToStrTypeRule;

impl StringStrToStrTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("StringStrToStrTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("StringStrToStrTypeRule is not yet ported")
    }
}

pub struct StringSubstrTypeRule;

impl StringSubstrTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("StringSubstrTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("StringSubstrTypeRule is not yet ported")
    }
}

pub struct StringToRegExpTypeRule;

impl StringToRegExpTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("StringToRegExpTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("StringToRegExpTypeRule is not yet ported")
    }

    pub fn computeIsConst(_nodeManager: &NodeManager, _n: &TNode) -> bool {
        Unimplemented!("StringToRegExpTypeRule is not yet ported")
    }
}

pub struct StringUpdateTypeRule;

impl StringUpdateTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        Unimplemented!("StringUpdateTypeRule is not yet ported")
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Unimplemented!("StringUpdateTypeRule is not yet ported")
    }
}
