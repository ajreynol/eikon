//! Port of src/expr/subtype_elim_node_converter.{h,cpp}.
//!
//! Eliminate internal arithmetic subtyping, including in skolem cache values.

use crate::expr::node::Node;
use crate::expr::node_converter::{NodeConverter, NodeConverter_data};
use crate::expr::node_manager::NodeManager;
use crate::expr::skolem_manager::SkolemManager;
use crate::expr::type_node::TypeNode;
use crate::{Kind, Rational, SkolemId};

pub struct SubtypeElimNodeConverter {
    pub base: NodeConverter_data,
}

impl SubtypeElimNodeConverter {
    pub fn new(nm: &NodeManager) -> Self {
        Self {
            base: NodeConverter_data::new(nm, None),
        }
    }
    fn isRealTypeStrict(tn: &TypeNode) -> bool {
        tn.isReal()
    }
}

impl NodeConverter for SubtypeElimNodeConverter {
    fn NodeConverter_data(&self) -> &NodeConverter_data {
        &self.base
    }
    fn postConvert(&self, n: &Node) -> Node {
        let k = n.getKind();
        let mut convertToRealChildren = false;
        if matches!(k, Kind::ADD | Kind::MULT | Kind::NONLINEAR_MULT | Kind::SUB) {
            convertToRealChildren = Self::isRealTypeStrict(&n.getType(None));
        } else if k == Kind::TO_INTEGER || k == Kind::IS_INTEGER {
            convertToRealChildren = true;
        } else if k == Kind::TO_REAL && Self::isRealTypeStrict(&n[0].getType(None)) {
            return Node::from(&n[0]);
        } else if matches!(
            k,
            Kind::DIVISION | Kind::DIVISION_TOTAL | Kind::GEQ | Kind::GT | Kind::LEQ | Kind::LT
        ) {
            convertToRealChildren = Self::isRealTypeStrict(&n[0].getType(None))
                || Self::isRealTypeStrict(&n[1].getType(None));
        }
        let nm = &self.base.d_nm;
        if convertToRealChildren {
            let mut children = Vec::new();
            let mut childChanged = false;
            for nc in n {
                if nc.getType(None).isInteger() {
                    childChanged = true;
                    children.push(if nc.isConst() {
                        nm.mkConstReal(&nc.getConst::<Rational>())
                    } else {
                        nm.mkNode(Kind::TO_REAL, nc)
                    });
                } else {
                    children.push(Node::from(nc));
                }
            }
            if !childChanged {
                return n.clone();
            }
            return nm.mkNode(k, children);
        }
        if n.isVar() {
            let skm = nm.getSkolemManager();
            let mut id = SkolemId::NONE;
            let mut cacheVal = Node::null();
            if SkolemManager::isSkolemFunction_id(n, &mut id, &mut cacheVal) {
                let cacheValc = self.convert(&cacheVal, None);
                if cacheValc != cacheVal {
                    return skm.mkSkolemFunction(id, Some(&cacheValc));
                }
            }
        }
        n.clone()
    }
}
