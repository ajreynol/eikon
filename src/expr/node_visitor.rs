//! Port of src/expr/node_visitor.h.
//!
//! NodeVisitor is a class template whose static `run` calls members of its
//! argument, so it is a generic struct holding a `PhantomData` of its
//! parameter, and what it calls is the trait `Visitor`, which the visitors
//! implement (docs/porting.md, "Where Rust forces a difference"). The visitors
//! of cvc5 change their state in `alreadyVisited`, `visit`, `start` and
//! `done`, and the theories they call may reach them again, so the methods
//! take `&self` and the visitors keep their state in `RefCell`s and
//! context-dependent maps, borrowed briefly.

use std::marker::PhantomData;

use crate::expr::node::TNode;

/// What NodeVisitor calls on its argument.
pub trait Visitor {
    /// required to instantiate template for NodeVisitor
    type return_type;
    fn alreadyVisited(&self, current: &TNode, parent: &TNode) -> bool;
    fn visit(&self, current: &TNode, parent: &TNode);
    fn start(&self, node: &TNode);
    fn done(&self, node: &TNode) -> Self::return_type;
}

/// Element of the stack.
pub struct stack_element {
    /// The node to be visited
    pub d_node: TNode,
    /// The parent of the node
    pub d_parent: TNode,
    /// Have the children been queued up for visitation
    pub d_childrenAdded: bool,
}

impl stack_element {
    pub fn new(node: &TNode, parent: &TNode) -> Self {
        Self {
            d_node: node.clone(),
            d_parent: parent.clone(),
            d_childrenAdded: false,
        }
    }
}

/// Traverses the nodes reverse-topologically (children before parents),
/// calling the visitor in order.
pub struct NodeVisitor<V>(PhantomData<V>);

impl<V: Visitor> NodeVisitor<V> {
    /// Performs the traversal.
    pub fn run(visitor: &V, node: &TNode) -> V::return_type {
        // Notify of a start
        visitor.start(node);

        // Do a reverse-topological sort of the subexpressions
        let mut toVisit: Vec<stack_element> = vec![stack_element::new(node, node)];
        while let Some(stackHead) = toVisit.last() {
            // The current node we are processing
            let current = stackHead.d_node.clone();
            let parent = stackHead.d_parent.clone();
            let childrenAdded = stackHead.d_childrenAdded;

            if visitor.alreadyVisited(&current, &parent) {
                // If already visited, we're done
                toVisit.pop();
            } else if childrenAdded {
                // Call the visitor
                visitor.visit(&current, &parent);
                // Done with this node, remove from the stack
                toVisit.pop();
            } else {
                // Mark that we have added the children
                if let Some(stackHead) = toVisit.last_mut() {
                    stackHead.d_childrenAdded = true;
                }
                // We need to add the children
                for childNode in current.begin() {
                    if !visitor.alreadyVisited(childNode, &current) {
                        toVisit.push(stack_element::new(childNode, &current));
                    }
                }
            }
        }

        // Notify that we're done
        visitor.done(node)
    }
}
