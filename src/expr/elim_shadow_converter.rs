//! Port of src/expr/elim_shadow_converter.{h,cpp}.
//!
//! Eliminate shadowing of closure variables, including duplicate binders.

use crate::expr::bound_var_id::BoundVarId;
use crate::expr::bound_var_manager::BoundVarManager;
use crate::expr::node::Node;
use crate::expr::node_converter::{NodeConverter, NodeConverter_data};
use crate::expr::node_manager::NodeManager;
use crate::expr::subtype_elim_node_converter::SubtypeElimNodeConverter;
use crate::util::hash::HashSet;
use crate::{Assert, Kind, Rational};

pub struct ElimShadowNodeConverter {
    pub base: NodeConverter_data,
    d_closure: Node,
    d_vars: Vec<Node>,
}

impl ElimShadowNodeConverter {
    pub fn new(nm: &NodeManager, q: &Node) -> Self {
        Assert!(q.isClosure());
        Self {
            base: NodeConverter_data::new(nm, None),
            d_closure: q.clone(),
            d_vars: q[0].begin().map(Node::from).collect(),
        }
    }
    pub fn new_vars(nm: &NodeManager, n: &Node, vars: &HashSet<Node>) -> Self {
        Self {
            base: NodeConverter_data::new(nm, None),
            d_closure: n.clone(),
            d_vars: vars.iter().cloned().collect(),
        }
    }
    pub fn getElimShadowVar(q: &Node, n: &Node, i: usize) -> Node {
        let nm = n.getNodeManager();
        let bvm = nm.getBoundVarManager();
        let ii = nm.mkConstInt(&Rational::from(i as u64));
        let cacheVal = BoundVarManager::getCacheValue_triple(q, n, &ii);
        let senc = SubtypeElimNodeConverter::new(&nm);
        let cacheVal = senc.convert(&cacheVal, None);
        bvm.mkBoundVar(BoundVarId::ELIM_SHADOW, &cacheVal, &n[0][i].getType(None))
    }
    pub fn eliminateShadow(q: &Node) -> Node {
        Assert!(q.isClosure());
        let nm = q.getNodeManager();
        let esnc = Self::new(&nm, q);
        let mut children = Vec::new();
        let mut vars = Vec::new();
        let mut childChanged = false;
        for (i, v) in q[0].begin().enumerate() {
            if !vars.iter().any(|n: &Node| **n == *v) {
                vars.push(Node::from(v));
            } else {
                vars.push(Self::getElimShadowVar(q, q, i));
                childChanged = true;
            }
        }
        if childChanged {
            children.push(nm.mkNode(Kind::BOUND_VAR_LIST, vars));
        } else {
            children.push(Node::from(&q[0]));
        }
        for i in 1..q.getNumChildren() {
            children.push(esnc.convert(&Node::from(&q[i]), None));
        }
        nm.mkNode(q.getKind(), children)
    }
}

impl NodeConverter for ElimShadowNodeConverter {
    fn NodeConverter_data(&self) -> &NodeConverter_data {
        &self.base
    }
    fn postConvert(&self, n: &Node) -> Node {
        if !n.isClosure() {
            return n.clone();
        }
        let mut oldVars = Vec::new();
        let mut newVars = Vec::new();
        for (i, v) in n[0].begin().enumerate() {
            if self.d_vars.iter().any(|n| **n == *v) {
                let nv = Self::getElimShadowVar(&self.d_closure, n, i);
                oldVars.push(Node::from(v));
                newVars.push(nv);
            }
        }
        if !newVars.is_empty() {
            return n.substitute_iter(&oldVars, &newVars, None);
        }
        n.clone()
    }
}

impl Drop for ElimShadowNodeConverter {
    fn drop(&mut self) {
        while self.d_vars.pop().is_some() {}
        drop(std::mem::take(&mut self.d_closure));
    }
}
