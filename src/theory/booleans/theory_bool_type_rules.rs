//! Port of src/theory/booleans/theory_bool_type_rules.{h,cpp}.
//!
//! Type rules for the theory of booleans.

use crate::base::ostream::ostream;
use crate::expr::node::TNode;
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;

fn isMaybeBoolean(tn: &TypeNode) -> bool {
    tn.isBoolean() || tn.isFullyAbstract()
}

pub struct BooleanTypeRule;

impl BooleanTypeRule {
    pub fn preComputeType(nm: &NodeManager, _n: &TNode) -> TypeNode {
        nm.booleanType()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        let booleanType = nodeManager.booleanType();
        if check {
            for child in n {
                let tc = child.getTypeOrNull(None);
                if !isMaybeBoolean(&tc) {
                    if let Some(errOut) = errOut {
                        let _ = write!(errOut, "expecting a Boolean subexpression");
                    }
                    return TypeNode::null();
                }
            }
        }
        booleanType
    }
}

pub struct IteTypeRule;

impl IteTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        let thenType = n[1].getTypeOrNull(None);
        let elseType = n[2].getTypeOrNull(None);
        let resType = thenType.leastUpperBound(&elseType);
        if resType.isNull() {
            if let Some(errOut) = errOut {
                crate::stream!(
                    errOut,
                    "Branches of the ITE must have comparable type.\nthen branch: ",
                    n[1],
                    "\nits type   : ",
                    thenType,
                    "\nelse branch: ",
                    n[2],
                    "\nits type   : ",
                    elseType,
                    "\n"
                );
            }
            return TypeNode::null();
        }
        if check {
            let condType = n[0].getTypeOrNull(None);
            let _booleanType = nodeManager.booleanType();
            if !isMaybeBoolean(&condType) {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "condition of ITE is not Boolean");
                }
                return TypeNode::null();
            }
        }
        resType
    }
}
