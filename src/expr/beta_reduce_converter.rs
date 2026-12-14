//! Port of src/expr/beta_reduce_converter.{h,cpp}.
//!
//! Implementation of beta reduction node conversion

use crate::Kind;
use crate::expr::node::Node;
use crate::expr::node_converter::{NodeConverter, NodeConverter_data};
use crate::expr::node_manager::NodeManager;

/// Applies beta-reduction to all subterms
pub struct BetaReduceNodeConverter {
    pub base: NodeConverter_data,
}

impl BetaReduceNodeConverter {
    pub fn new(nm: &NodeManager) -> Self {
        Self {
            base: NodeConverter_data::new(nm, None),
        }
    }
}

impl NodeConverter for BetaReduceNodeConverter {
    fn NodeConverter_data(&self) -> &NodeConverter_data {
        &self.base
    }

    /// convert node n as described above during post-order traversal
    fn postConvert(&self, n: &Node) -> Node {
        if n.getKind() == Kind::APPLY_UF && n.getOperator().getKind() == Kind::LAMBDA {
            let lam = n.getOperator();
            let vars: Vec<Node> = lam[0].begin().map(Node::from).collect();
            let subs: Vec<Node> = n.begin().map(Node::from).collect();
            // only reduce if arity is correct
            if vars.len() == subs.len() {
                return lam[1].substitute_iter(&vars, &subs, None);
            }
        }
        n.clone()
    }
}
