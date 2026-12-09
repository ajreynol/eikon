//! Port of src/expr/bound_var_manager.{h,cpp}.
//!
//! Bound variable manager utility.
//!
//! eikon: the cache is a `BTreeMap` in a `RefCell`, since the NodeManager
//! lends its manager as a shared reference. cvc5's `std::map` is destroyed in
//! the order of its tree, and the `BTreeMap` in the order of its keys, which
//! decides only the order in which the NodeManager's destructor frees the
//! variables (docs/porting.md, "Order of destruction").

use std::cell::RefCell;
use std::collections::BTreeMap;

use crate::expr::bound_var_id::BoundVarId;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::node_manager_attributes::VarNameAttr;
use crate::expr::type_node::TypeNode;
use crate::util::rational::Rational;

/// Bound variable manager.
///
/// This class is responsible for constructing BOUND_VARIABLE that are
/// canonical based on cache keys (Node). It does this using expression
/// attributes on these nodes.
#[derive(Default)]
pub struct BoundVarManager {
    /// The set of cache values we have used
    d_cache: RefCell<BTreeMap<(BoundVarId, TypeNode, Node), Node>>,
}

impl BoundVarManager {
    pub fn new() -> BoundVarManager {
        BoundVarManager::default()
    }

    /// Make a bound variable of type tn and name tn, cached based on (T, n),
    /// where T is an attribute class of the form:
    ///   expr::Attribute<id, Node>
    /// This variable is unique for (T, n) during the lifetime of n. If
    /// this bound variable manager is configured to keep cache values, then
    /// n is added to the d_cacheVals set and survives in the lifetime of the
    /// current node manager.
    ///
    /// Returns the bound variable.
    pub fn mkBoundVar(&self, id: BoundVarId, n: &Node, tn: &TypeNode) -> Node {
        let key = (id, tn.clone(), n.clone());
        if let Some(v) = self.d_cache.borrow().get(&key) {
            return v.clone();
        }
        let v = NodeManager::mkBoundVar_type(tn);
        self.d_cache.borrow_mut().insert(key, v.clone());
        v
    }

    /// Same as above, with a name for the bound variable.
    pub fn mkBoundVar_name(&self, id: BoundVarId, n: &Node, name: &str, tn: &TypeNode) -> Node {
        let v = self.mkBoundVar(id, n, tn);
        Self::setNameAttr(&v, name);
        v
    }

    //---------------------------------- utilities for computing Node hash
    /// get cache value from two nodes, returns SEXPR
    pub fn getCacheValue(cv1: &TNode, cv2: &TNode) -> Node {
        cv1.getNodeManager().mkNode(Kind::SEXPR, (cv1, cv2))
    }

    /// get cache value from three nodes, returns SEXPR
    pub fn getCacheValue_triple(cv1: &TNode, cv2: &TNode, cv3: &TNode) -> Node {
        cv1.getNodeManager().mkNode(Kind::SEXPR, (cv1, cv2, cv3))
    }

    /// get cache value from two nodes and a size_t, returns SEXPR
    pub fn getCacheValue_pair_index(cv1: &TNode, cv2: &TNode, i: usize) -> Node {
        let nm = cv1.getNodeManager();
        nm.mkNode(Kind::SEXPR, (cv1, cv2, &Self::getCacheValue_int(&nm, i)))
    }

    /// get cache value, returns a constant rational node
    pub fn getCacheValue_int(nm: &NodeManager, i: usize) -> Node {
        nm.mkConstInt(&Rational::from(i as u64))
    }

    /// get cache value, return SEXPR of cv and constant rational node
    pub fn getCacheValue_index(cv: &TNode, i: usize) -> Node {
        let nm = cv.getNodeManager();
        Self::getCacheValue(cv, &Self::getCacheValue_int(&nm, i))
    }
    //---------------------------------- end utilities for computing Node hash

    /// Set name of bound variable to name
    fn setNameAttr(v: &Node, name: &str) {
        v.setAttribute(VarNameAttr, name.to_string());
    }
}
