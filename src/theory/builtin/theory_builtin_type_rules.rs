//! Port of src/theory/builtin/theory_builtin_type_rules.{h,cpp}.
//!
//! Type rules for the builtin theory.
//!
//! eikon: `CVC5_EQUAL(lhs, rhs)` forces C++ to evaluate `lhs` before `rhs`;
//! Rust's `==` evaluates its operands left to right, so it is `lhs == rhs`.
//!
//! Not yet ported: the body of `SortProperties::mkGroundTerm`, which makes a
//! skolem function (`SkolemManager::mkSkolemFunction`, with
//! `SkolemId::GROUND_TERM`); until it is, it stops with `Unimplemented!`.

use std::fmt;

use crate::Unimplemented;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::sort_to_term::SortToTerm;
use crate::expr::type_node::TypeNode;
use crate::theory::builtin::generic_op::GenericOp;
use crate::util::uninterpreted_sort_value::UninterpretedSortValue;

pub struct EqualityTypeRule;

impl EqualityTypeRule {
    pub fn preComputeType(nm: &NodeManager, _n: &TNode) -> TypeNode {
        nm.booleanType()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        if check {
            let lhsType = n[0].getTypeOrNull(None);
            let rhsType = n[1].getTypeOrNull(None);
            if !lhsType.isComparableTo(&rhsType) {
                if let Some(errOut) = errOut {
                    let _ = writeln!(errOut, "Subexpressions must have the same type:");
                    let _ = writeln!(errOut, "Equation: {}", n);
                    let _ = writeln!(errOut, "Type 1: {}", lhsType);
                    let _ = writeln!(errOut, "Type 2: {}", rhsType);
                }
                return TypeNode::null();
            }
        }
        nodeManager.booleanType()
    }
}

pub struct SExprTypeRule;

impl SExprTypeRule {
    pub fn preComputeType(nm: &NodeManager, _n: &TNode) -> TypeNode {
        nm.sExprType()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        nodeManager.sExprType()
    }
}

pub struct UninterpretedSortValueTypeRule;

impl UninterpretedSortValueTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        n.getConst::<UninterpretedSortValue>().getType().clone()
    }
}

pub struct WitnessTypeRule;

impl WitnessTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        if n[0].getTypeOrNull(None) != nodeManager.boundVarListType() {
            if let Some(errOut) = errOut {
                let _ = write!(
                    errOut,
                    "expected a bound var list for WITNESS expression, got `{}'",
                    n[0].getType(None)
                );
            }
            return TypeNode::null();
        }
        if n[0].getNumChildren() != 1 {
            if let Some(errOut) = errOut {
                let _ = write!(
                    errOut,
                    "expected a bound var list with one argument for WITNESS expression"
                );
            }
            return TypeNode::null();
        }
        if check {
            let rangeType = n[1].getTypeOrNull(None);
            if !rangeType.isBoolean() {
                if let Some(errOut) = errOut {
                    let _ = write!(
                        errOut,
                        "expected a body of a WITNESS expression to have Boolean type"
                    );
                }
                return TypeNode::null();
            }
            if n.getNumChildren() == 3
                && n[2].getTypeOrNull(None) != nodeManager.instPatternListType()
            {
                if let Some(errOut) = errOut {
                    let _ = write!(
                        errOut,
                        "third argument of witness is not instantiation pattern list"
                    );
                }
                return TypeNode::null();
            }
        }
        // The type of a witness function is the type of its bound variable.
        n[0][0].getType(None)
    }
}

pub struct ApplyIndexedSymbolicTypeRule;

impl ApplyIndexedSymbolicTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        // get the concrete application version of this, if possible
        let cn = GenericOp::getConcreteApp(&Node::from(n));
        if *cn == *n {
            // if it cannot be made concrete, it has abstract type
            return nodeManager.mkAbstractType(Kind::ABSTRACT_TYPE);
        }
        // if we can make concrete, return its type
        cn.getType(None)
    }
}

/// Type rule for the internally used typeof operator used by RARE proof
/// reconstruction.
pub struct TypeOfTypeRule;

impl TypeOfTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        nodeManager.builtinOperatorType()
    }
}

pub struct SortProperties;

impl SortProperties {
    pub fn isWellFounded(_type: &TypeNode) -> bool {
        true
    }

    pub fn mkGroundTerm(r#type: &TypeNode) -> Node {
        // we typically use this method for sorts, although there are other types
        // where it is used as well, e.g. arrays that are not closed enumerable.
        let nm = r#type.getNodeManager();
        let cacheVals: Vec<Node> = vec![nm.mkConst(&SortToTerm::new(r#type))];
        // eikon: `sm->mkSkolemFunction(SkolemId::GROUND_TERM, cacheVals)`
        // waits for the skolem functions of expr/skolem_manager.
        let _ = cacheVals;
        Unimplemented!("SortProperties::mkGroundTerm waits for SkolemManager::mkSkolemFunction")
    }
}
