//! Port of src/smt/expand_definitions.{h,cpp}.
//!
//! Implementation of expand definitions for an SMT engine.
//!
//! eikon: cvc5's local `orig`, which nothing reads, is left out
//! (docs/cvc5-changes.md, "Code that nothing reaches"). The worklist and the
//! result stack are vectors. The cache that `expandDefinitions` uses is
//! borrowed for the whole expansion.

use std::cell::RefCell;
use std::rc::Rc;

use crate::expr::metakind::MetaKind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_builder::NodeBuilder;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::util::hash::HashMap;
use crate::util::resource_manager::Resource;
use crate::{AlwaysAssert, Assert};

/// Implements expand definitions, which returns the expanded form of a term.
///
/// This method is similar in nature to PropEngine::preprocess in that it
/// converts a (possibly user-provided) term into the form that we pass
/// internally. However, this method can be seen as a lightweight version
/// of that method which only does enough conversions to make, e.g., get-value
/// accurate on the resulting term. Moreover, this method does not impact
/// the state of lemmas known to the PropEngine.
///
/// This utility is not proof producing, since it should only be used for
/// getting model values.
pub struct ExpandDefs {
    base: EnvObj,
    /// The cache used by the method above that takes no cache argument
    d_cache: RefCell<HashMap<Node, Node>>,
}

impl ExpandDefs {
    pub fn new(env: &Rc<Env>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_cache: RefCell::new(HashMap::default()),
        }
    }

    /// Expand definitions in term n, using the cache owned by this class.
    ///
    /// Note that the expanded form of a term is a function of the term itself
    /// and the theory rewriters of this environment only. In particular, it
    /// does not depend on the current assertions, the top-level
    /// substitutions, or the user context. It is thus safe to maintain this
    /// cache for the lifetime of this object, e.g. across (incremental) calls
    /// to check-sat and across user-context push/pop.
    ///
    /// @param n The node to expand
    /// @return The expanded term.
    pub fn expandDefinitions(&self, n: &TNode) -> Node {
        self.expandDefinitions_cache(n, &mut self.d_cache.borrow_mut())
    }

    /// Same as above, where the caller provides the cache of previous results.
    ///
    /// @param n The node to expand
    /// @param cache Cache of previous results
    /// @return The expanded term.
    pub fn expandDefinitions_cache(&self, n: &TNode, cache: &mut HashMap<Node, Node>) -> Node {
        let mut worklist: Vec<(Node, Node, bool)> = Vec::new();
        let mut result: Vec<Node> = Vec::new();
        worklist.push((Node::from(n), Node::from(n), false));
        // The worklist is made of triples, each is input / original node then
        // the output / rewritten node and finally a flag tracking whether the
        // children have been explored (i.e. if this is a downward or upward
        // pass).

        let rm = self.base.env().getResourceManager();
        let rr = self.base.env().getRewriter();
        // n is the input / original
        // node is the output / result
        while let Some((n, mut node, childrenPushed)) = worklist.pop() {
            rm.spendResource(Resource::PreprocessStep);

            // Working downwards
            if !childrenPushed {
                // we can short circuit (variable) leaves and closures, whose
                // bodies are not preprocessed
                if n.isVar() || n.isClosure() {
                    // don't bother putting in the cache
                    result.push(n);
                    continue;
                }

                // maybe it's in the cache
                if let Some(ret) = cache.get(&n) {
                    result.push(if ret.isNull() { n } else { ret.clone() });
                    continue;
                }
                // ensure rewritten
                let nr = self.base.rewrite(&n);
                // now get the appropriate theory
                let tid = self.base.env().theoryOf_node(&nr);
                let tr = rr.getTheoryRewriter(tid);

                Assert!(tr.is_some());
                let nre = tr.expect("a theory rewriter").expandDefinition(&nr);
                node = if nre.isNull() { nr } else { nre };
                // the partial functions can fall through, in which case we
                // still consider their children
                worklist.push((n, node.clone(), true)); // Original and rewritten result

                for nc in node.begin() {
                    // Rewrite the children of the result only
                    worklist.push((Node::from(nc), Node::from(nc), false));
                }
            } else {
                // Working upwards
                // Reconstruct the node from it's (now rewritten) children on
                // the stack

                if node.getNumChildren() > 0 {
                    let mut nb = NodeBuilder::new(&self.base.nodeManager(), Some(node.getKind()));
                    if node.getMetaKind() == MetaKind::PARAMETERIZED {
                        nb.append(node.getOperator());
                    }
                    for _ in 0..node.getNumChildren() {
                        Assert!(!result.is_empty());
                        let expanded = result.pop().expect("an expanded child");
                        nb.append(expanded);
                    }
                    node = Node::from(nb);
                }
                // Only cache once all subterms are expanded
                let cached = if n == node {
                    Node::null()
                } else {
                    node.clone()
                };
                cache.insert(n, cached);
                result.push(node);
            }
        }

        AlwaysAssert!(result.len() == 1);

        result.pop().expect("the expanded term")
    }
}
