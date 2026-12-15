//! Port of src/expr/free_var_cache.{h,cpp}.
//!
//! Free variable cache.
//!
//! eikon: `std::map` is a `BTreeMap`, which orders types and nodes by id as
//! cvc5's `operator<` does. The `Trace` statement is not ported.

use std::collections::BTreeMap;

use crate::DebugUnhandled;
use crate::NodeManager;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm::hasSubterm_nodes;
use crate::expr::type_node::TypeNode;

/// Free variable cache.
///
/// This class caches a list of free variables for each type, which are used,
/// for instance, for constructing canonical forms of terms with free
/// variables.
#[derive(Default)]
pub struct FreeVarCache {
    /// a cache of fresh variables for each type
    d_fv: BTreeMap<TypeNode, Vec<Node>>,
    /// Maps free variables to a unique identifier for their type, which is
    /// their index in the vector d_fv for their type.
    d_fvId: BTreeMap<Node, usize>,
    /// All variables allocated by this class
    d_allVars: Vec<Node>,
}

impl FreeVarCache {
    /// get free variable
    ///
    /// This class caches a list of free variables for each type, which are
    /// used, for instance, for constructing canonical forms of terms with free
    /// variables. This function returns the i^th free variable for type tn.
    pub fn getFreeVar(&mut self, tn: &TypeNode, i: usize) -> TNode {
        while i >= self.d_fv.entry(tn.clone()).or_default().len() {
            let v = NodeManager::mkBoundVar_type(tn);
            self.d_allVars.push(v.clone());
            // store its id
            let fvs = self.d_fv.get_mut(tn).expect("inserted above");
            self.d_fvId.insert(v.clone(), fvs.len());
            fvs.push(v);
        }
        TNode::from(&self.d_fv[tn][i])
    }

    /// get free variable and increment
    ///
    /// This function returns the next free variable for type tn, and
    /// increments the counter in var_count for that type.
    pub fn getFreeVarInc(
        &mut self,
        tn: &TypeNode,
        var_count: &mut BTreeMap<TypeNode, usize>,
    ) -> TNode {
        let count = var_count.entry(tn.clone()).or_insert(0);
        let index = *count;
        *count += 1;
        self.getFreeVar(tn, index)
    }

    /// returns true if n is a cached free variable (in d_fv).
    pub fn isFreeVar(&self, n: &Node) -> bool {
        self.d_fvId.contains_key(n)
    }

    /// returns the identifier for a cached free variable.
    pub fn getFreeVarId(&self, n: &Node) -> usize {
        match self.d_fvId.get(n) {
            Some(id) => *id,
            None => {
                DebugUnhandled!(
                    "FreeVarCache::isFreeVar: {} is not a cached free variable.",
                    n.toString()
                );
                0
            }
        }
    }

    /// returns true if n has a cached free variable (in d_fv).
    pub fn hasFreeVar(&self, n: &Node) -> bool {
        hasSubterm_nodes(n, &self.d_allVars, None)
    }
}
