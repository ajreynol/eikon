//! Port of src/expr/node_traversal.{h,cpp}.
//!
//! Iterators for traversing a node in pre-/post-order.
//!
//! eikon:
//! - `std::function<bool(TNode)>` is `Rc<dyn Fn(&TNode) -> bool>`, shared
//!   as C++ copies it.
//! - `operator==` and `operator!=` initialize both iterators, so they take
//!   `&mut` and are the methods `eq` and `ne` rather than `PartialEq`.
//!   Preincrement is `inc`, postincrement `inc_post`, and `operator*` is
//!   `star`.
//! - A range-for over a `NodeDfsIterable` is a Rust `for` over `&iterable`:
//!   `NodeDfsRangeFor` makes the calls that C++'s range-for makes, in its
//!   order (`it != end`, `*it`, the loop body, `++it`, ...), so `skipIf` sees
//!   what the body did before it, as in cvc5.

use std::rc::Rc;

use crate::Assert;
use crate::expr::node::TNode;
use crate::util::hash::HashMap;

/// Enum that represents an order in which nodes are visited.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum VisitOrder {
    PREORDER,
    POSTORDER,
}

/// When to omit a node and its descendants from the traversal.
pub type SkipIf<'a> = Rc<dyn Fn(&TNode) -> bool + 'a>;

// Iterator for traversing a node in pre-/post-order
// It does DAG-traversal, so indentical sub-nodes will be visited once only.
#[derive(Clone)]
pub struct NodeDfsIterator<'a> {
    // Stack of nodes to visit.
    d_stack: Vec<TNode>,
    // Whether (and how) we've visited a node.
    // Absent if we haven't visited it.
    // Set to `false` if we've already pre-visited it (enqueued its children).
    // Set to `true` if we've also already post-visited it.
    d_visited: HashMap<TNode, bool>,
    // The visit order that this iterator is using
    d_order: VisitOrder,
    // Current referent node. A valid node to visit if non-null.
    // Null after construction (but before first access) and at the end.
    d_current: TNode,
    // When to omit a node and its descendants from the traversal
    d_skipIf: SkipIf<'a>,
}

impl<'a> NodeDfsIterator<'a> {
    // Construct a traversal iterator beginning at `n`
    pub fn new(n: &TNode, order: VisitOrder, skipIf: SkipIf<'a>) -> NodeDfsIterator<'a> {
        NodeDfsIterator {
            d_stack: vec![n.clone()],
            d_visited: HashMap::default(),
            d_order: order,
            d_current: TNode::null(),
            d_skipIf: skipIf,
        }
    }

    // Construct an end-of-traversal iterator
    //
    // eikon: `NodeDfsIterator(VisitOrder order)`.
    pub fn new_order(order: VisitOrder) -> NodeDfsIterator<'a> {
        NodeDfsIterator {
            d_stack: Vec::new(),
            d_visited: HashMap::default(),
            d_order: order,
            d_current: TNode::null(),
            d_skipIf: Rc::new(|_: &TNode| false),
        }
    }

    // Preincrement
    pub fn inc(&mut self) -> &mut NodeDfsIterator<'a> {
        // If we were just constructed, advance to first visit, **before**
        // advancing past it to the next visit (below).
        self.initializeIfUninitialized();

        // Advance to the next visit
        self.advanceToNextVisit();
        self
    }

    // Postincrement
    pub fn inc_post(&mut self) -> NodeDfsIterator<'a> {
        let copyOfOld = self.clone();
        self.inc();
        copyOfOld
    }

    // Dereference
    pub fn star(&mut self) -> &TNode {
        // If we were just constructed, advance to first visit
        self.initializeIfUninitialized();
        Assert!(!self.d_current.isNull());

        &self.d_current
    }

    // Equals
    // It is not constant, because an unitilized node must be initialized before
    // comparison
    #[allow(clippy::should_implement_trait)]
    pub fn eq(&mut self, other: &mut NodeDfsIterator<'a>) -> bool {
        // Unitialize this node, and the other, before comparing.
        self.initializeIfUninitialized();
        other.initializeIfUninitialized();
        // The stack and current node uniquely represent traversal state. We need not
        // use the scheduled node set.
        //
        // Users should not compare iterators for traversals of different nodes, or
        // traversals with different skipIfs.
        Assert!(self.d_order == other.d_order);
        self.d_stack == other.d_stack && self.d_current == other.d_current
    }

    // Not equals
    // It is not constant, because an unitilized node must be initialized before
    // comparison
    #[allow(clippy::should_implement_trait)]
    pub fn ne(&mut self, other: &mut NodeDfsIterator<'a>) -> bool {
        !self.eq(other)
    }

    // While we're not at an appropriate visit (see d_postorder), advance.
    // In each step:
    //   * enqueue children of a not-yet-pre-visited node (and mark it
    //     previsited)
    //   * pop a not-yet-post-visited node (and mark it post-visited)
    //   * pop an already post-visited node.
    // After calling this, `d_current` will be changed to the next node, if there
    // is another node in the traversal.
    fn advanceToNextVisit(&mut self) {
        // While a node is enqueued and we're not at the right visit type
        while let Some(back) = self.d_stack.last().cloned() {
            match self.d_visited.get(&back).copied() {
                None => {
                    // if we haven't pre-visited this node, pre-visit it
                    if (self.d_skipIf)(&back) {
                        // actually, skip it if the skip predicate says so...
                        self.d_stack.pop();
                        continue;
                    }
                    self.d_visited.insert(back.clone(), false);
                    self.d_current = back.clone();
                    // Use integer underflow to reverse-iterate
                    for i in (0..back.getNumChildren()).rev() {
                        self.d_stack.push(back[i].clone());
                    }
                    if self.d_order == VisitOrder::PREORDER {
                        return;
                    }
                }
                Some(postVisited) if self.d_order == VisitOrder::PREORDER || postVisited => {
                    // if we're previsiting or we've already post-visited this node: skip it
                    self.d_stack.pop();
                }
                Some(_) => {
                    // otherwise, this is a post-visit
                    self.d_visited.insert(back.clone(), true);
                    self.d_current = back;
                    self.d_stack.pop();
                    return;
                }
            }
        }
        // We're at the end of the traversal: nullify the current node to agree
        // with the "end" iterator.
        self.d_current = TNode::null();
    }

    // If this iterator hasn't been dereferenced or incremented yet, advance to
    // first visit.
    // Necessary because we are lazy and don't find our first visit node at
    // construction time.
    fn initializeIfUninitialized(&mut self) {
        if self.d_current.isNull() {
            self.advanceToNextVisit();
        }
    }
}

// Node wrapper that is iterable in DAG pre-/post-order
#[derive(Clone)]
pub struct NodeDfsIterable<'a> {
    d_node: TNode,
    d_order: VisitOrder,
    d_skipIf: SkipIf<'a>,
}

impl<'a> NodeDfsIterable<'a> {
    /// Creates a new node wrapper that can be used to iterate over the children
    /// of a node in pre-/post-order.
    ///
    /// @param n The node the iterate
    /// @param order The order in which the children are visited.
    /// @param skipIf Function that determines whether a given node and its
    ///               descendants should be skipped or not.
    pub fn new(
        n: &TNode,
        order: Option<VisitOrder>,
        skipIf: Option<SkipIf<'a>>,
    ) -> NodeDfsIterable<'a> {
        NodeDfsIterable {
            d_node: n.clone(),
            d_order: order.unwrap_or(VisitOrder::POSTORDER),
            d_skipIf: skipIf.unwrap_or_else(|| Rc::new(|_: &TNode| false)),
        }
    }

    pub fn begin(&self) -> NodeDfsIterator<'a> {
        NodeDfsIterator::new(&self.d_node, self.d_order, Rc::clone(&self.d_skipIf))
    }

    pub fn end(&self) -> NodeDfsIterator<'a> {
        NodeDfsIterator::new_order(self.d_order)
    }
}

/// eikon: what C++'s `for (TNode n : iterable)` does with `begin()` and
/// `end()`, as a Rust iterator.
pub struct NodeDfsRangeFor<'a> {
    d_it: NodeDfsIterator<'a>,
    d_end: NodeDfsIterator<'a>,
    d_started: bool,
}

impl Iterator for NodeDfsRangeFor<'_> {
    type Item = TNode;

    fn next(&mut self) -> Option<TNode> {
        if self.d_started {
            self.d_it.inc();
        }
        self.d_started = true;
        if !self.d_it.ne(&mut self.d_end) {
            return None;
        }
        Some(self.d_it.star().clone())
    }
}

impl<'a> IntoIterator for &NodeDfsIterable<'a> {
    type Item = TNode;
    type IntoIter = NodeDfsRangeFor<'a>;

    fn into_iter(self) -> NodeDfsRangeFor<'a> {
        NodeDfsRangeFor {
            d_it: self.begin(),
            d_end: self.end(),
            d_started: false,
        }
    }
}

impl<'a> IntoIterator for NodeDfsIterable<'a> {
    type Item = TNode;
    type IntoIter = NodeDfsRangeFor<'a>;

    fn into_iter(self) -> NodeDfsRangeFor<'a> {
        (&self).into_iter()
    }
}
