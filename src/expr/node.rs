//! Port of src/expr/node.{h,cpp}.
//!
//! cvc5's `NodeTemplate<ref_count>` is two types here: `TNode`
//! (`NodeTemplate<false>`), which does not count references, and `Node`
//! (`NodeTemplate<true>`), which does and dereferences to a `TNode`. The
//! methods of `NodeTemplate` are `TNode`'s, so a `Node` has them too, and a
//! `&Node` is a `&TNode` where a function takes one (docs/porting.md,
//! "Shared terms"). Rust's const generics could keep one type, but a
//! `NodeTemplate<true>` could not then be borrowed as a
//! `NodeTemplate<false>` without copying it.
//!
//! Not yet ported: `TypeCheckingExceptionPrivate` and `UnknownTypeException`,
//! `getType`, `getTypeOrNull` and `isConst` (they need expr/type_checker),
//! the skolem accessors (expr/skolem_manager), and printing: `toString`,
//! `toStream`, `printAst` and `operator<<`, which print through
//! printer/printer.

use std::borrow::Borrow;
use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::ops::{Deref, Index};
use std::rc::Rc;

use crate::Assert;
use crate::expr::attribute_internals::AttrKind;
use crate::expr::kind::{Kind, isClosureKind};
use crate::expr::metakind::metakind;
use crate::expr::metakind::{MetaKind, metaKindOf};
use crate::expr::node_builder::NodeBuilder;
use crate::expr::node_manager::NodeManager;
use crate::expr::node_manager_attributes::VarNameAttr;
use crate::expr::node_value::{self, NodeValue};
use crate::util::hash::HashMap;

/// `NodeTemplate<false>`: a reference to a NodeValue that does not count.
pub struct TNode {
    /// The NodeValue this Node is a reference to.
    pub(crate) d_nv: Rc<NodeValue>,
}

/// `NodeTemplate<true>`: a reference to a NodeValue that counts.
pub struct Node {
    /// eikon: the uncounted reference, which `Deref` lends.
    d_tn: TNode,
}

impl TNode {
    /// This constructor is reserved for use by the NodeTemplate package; one
    /// must construct a NodeTemplate using one of the build mechanisms of the
    /// NodeTemplate package.
    ///
    /// FIXME: there's a type-system escape here to cast away the const,
    /// since the refcount needs to be updated.  But conceptually Nodes
    /// don't change their arguments, and it's nice to have
    /// const_iterators over them.
    ///
    /// This really does needs to be explicit to avoid hard to track errors
    /// with Nodes implicitly wrapping NodeValues
    #[allow(dead_code)] // for NodeTemplate's friends, as they are ported
    pub(crate) fn new_nv(ev: &Rc<NodeValue>) -> TNode {
        Assert!(
            ev.d_rc.get() > 0 || NodeValue::isNullValue(ev),
            "TNode constructed from NodeValue with rc == 0"
        );
        TNode {
            d_nv: Rc::clone(ev),
        }
    }

    /// Assertion helper
    #[inline]
    fn assertTNodeNotExpired(&self) {
        Assert!(
            self.d_nv.d_rc.get() > 0,
            "TNode pointing to an expired NodeValue"
        );
    }

    /// Returns the null node.
    pub fn null() -> TNode {
        TNode {
            d_nv: NodeValue::null(),
        }
    }

    /// Returns true if this expression is a null expression.
    pub fn isNull(&self) -> bool {
        self.assertTNodeNotExpired();
        NodeValue::isNullValue(&self.d_nv)
    }

    // isConst: not yet ported (it needs expr/type_checker).

    /// Returns true if this node represents a variable
    pub fn isVar(&self) -> bool {
        self.assertTNodeNotExpired();
        self.getMetaKind() == metakind::VARIABLE
    }

    /// Returns true if this node represents a nullary operator
    pub fn isNullaryOp(&self) -> bool {
        self.assertTNodeNotExpired();
        self.getMetaKind() == metakind::NULLARY_OPERATOR
    }

    /// Returns true if this node represents a closure, that is an expression
    /// that binds variables.
    pub fn isClosure(&self) -> bool {
        self.assertTNodeNotExpired();
        isClosureKind(self.getKind())
    }

    /// Returns the unique id of this node
    /// @return the ud
    pub fn getId(&self) -> u64 {
        self.assertTNodeNotExpired();
        self.d_nv.getId()
    }

    /// Returns the associated node manager
    ///
    /// eikon: it panics on the null node, whose node manager is null in
    /// cvc5.
    pub fn getNodeManager(&self) -> Rc<NodeManager> {
        self.assertTNodeNotExpired();
        self.d_nv
            .getNodeManager()
            .expect("Node::getNodeManager: the node has no NodeManager")
    }

    /// Returns a node representing the operator of this expression.
    /// If this is an APPLY_UF, then the operator will be a functional term.
    /// Otherwise, it will be a node with kind BUILTIN.
    pub fn getOperator(&self) -> Node {
        self.assertTNodeNotExpired();

        let mk = self.getMetaKind();
        if mk == metakind::OPERATOR {
            /* Returns a BUILTIN node. */
            return Node::from(&self.getNodeManager().operatorOf(self.getKind()));
        }
        Assert!(mk == metakind::PARAMETERIZED);
        /* The operator is the first child. */
        Node::from(&self.d_nv.d_children[0])
    }

    /// Returns true if the node has an operator (i.e., it's not a variable or
    /// a constant).
    pub fn hasOperator(&self) -> bool {
        self.assertTNodeNotExpired();
        NodeManager::hasOperator(self.getKind())
    }

    /// Has name? Return true if this node has an associated variable
    /// name (via the attribute expr::VarNameAttr). This is true typically for
    /// user-created variables.
    pub fn hasName(&self) -> bool {
        self.getNodeManager().hasAttribute(self, VarNameAttr)
    }

    /// Get the name. Returns the string value of the expr::VarNameAttr
    /// attribute for this node.
    pub fn getName(&self) -> std::string::String {
        self.getNodeManager().getAttribute(self, VarNameAttr)
    }

    /// Substitution of Nodes.
    ///
    /// eikon: `substitute(node, replacement)` and `substitute(node,
    /// replacement, cache)`, one function with an optional cache.
    pub fn substitute(
        &self,
        node: &TNode,
        replacement: &TNode,
        cache: Option<&mut HashMap<TNode, TNode>>,
    ) -> Node {
        let Some(cache) = cache else {
            if node == self {
                return Node::from(replacement);
            }
            let mut cache = HashMap::default();
            return self.substitute(node, replacement, Some(&mut cache));
        };
        Assert!(node != self);

        if self.getNumChildren() == 0 || node == replacement {
            return Node::from(self);
        }

        // in cache?
        if let Some(i) = cache.get(self) {
            return Node::from(i);
        }

        // otherwise compute
        let mut nb = NodeBuilder::new(&self.getNodeManager(), Some(self.getKind()));
        if self.getMetaKind() == metakind::PARAMETERIZED {
            // push the operator
            if self.getOperator() == *node {
                nb <<= replacement;
            } else {
                nb <<= &self
                    .getOperator()
                    .substitute(node, replacement, Some(cache));
            }
        }
        for it in self.begin() {
            if it == node {
                nb <<= replacement;
            } else {
                nb <<= &it.substitute(node, replacement, Some(cache));
            }
        }

        // put in cache
        let n = nb.constructNode();
        cache.insert(self.clone(), TNode::from(&n));
        n
    }

    /// Simultaneous substitution of Nodes.  Elements in the Iterator domain
    /// will be replaced by their corresponding element in the Iterator2 range.
    /// Both ranges should have the same size.
    ///
    /// eikon: `substitute(nodesBegin, nodesEnd, replacementsBegin,
    /// replacementsEnd[, cache])`, with slices for the ranges.
    pub fn substitute_iter<N1: Borrow<TNode>, N2: Borrow<TNode>>(
        &self,
        nodes: &[N1],
        replacements: &[N2],
        cache: Option<&mut HashMap<TNode, TNode>>,
    ) -> Node {
        let Some(cache) = cache else {
            let mut cache = HashMap::default();
            return self.substitute_iter(nodes, replacements, Some(&mut cache));
        };
        // in cache?
        if let Some(i) = cache.get(self) {
            return Node::from(i);
        }

        // otherwise compute
        Assert!(
            nodes.len() == replacements.len(),
            "Substitution iterator ranges must be equal size"
        );
        if let Some(j) = nodes.iter().position(|n| n.borrow() == self) {
            let n = Node::from(replacements[j].borrow());
            cache.insert(self.clone(), TNode::from(&n));
            n
        } else if self.getNumChildren() == 0 {
            cache.insert(self.clone(), self.clone());
            Node::from(self)
        } else {
            let mut nb = NodeBuilder::new(&self.getNodeManager(), Some(self.getKind()));
            if self.getMetaKind() == metakind::PARAMETERIZED {
                // push the operator
                nb <<= &self
                    .getOperator()
                    .substitute_iter(nodes, replacements, Some(cache));
            }
            for it in self.begin() {
                nb <<= &it.substitute_iter(nodes, replacements, Some(cache));
            }
            let n = nb.constructNode();
            cache.insert(self.clone(), TNode::from(&n));
            n
        }
    }

    /// Simultaneous substitution of Nodes.  Elements in the Iterator domain
    /// will be replaced by their corresponding element in the Iterator2 range.
    /// Both ranges should have the same size.
    ///
    /// eikon: `substitute(substitutionsBegin, substitutionsEnd[, cache])`,
    /// over a slice of pairs.
    pub fn substitute_pairs<N1: Borrow<TNode>, N2: Borrow<TNode>>(
        &self,
        substitutions: &[(N1, N2)],
        cache: Option<&mut HashMap<TNode, TNode>>,
    ) -> Node {
        let Some(cache) = cache else {
            let mut cache = HashMap::default();
            return self.substitute_pairs(substitutions, Some(&mut cache));
        };
        // in cache?
        if let Some(i) = cache.get(self) {
            return Node::from(i);
        }

        // otherwise compute
        if let Some(j) = substitutions.iter().find(|subst| subst.0.borrow() == self) {
            let n = Node::from(j.1.borrow());
            cache.insert(self.clone(), TNode::from(&n));
            n
        } else if self.getNumChildren() == 0 {
            cache.insert(self.clone(), self.clone());
            Node::from(self)
        } else {
            let mut nb = NodeBuilder::new(&self.getNodeManager(), Some(self.getKind()));
            if self.getMetaKind() == metakind::PARAMETERIZED {
                // push the operator
                nb <<= &self
                    .getOperator()
                    .substitute_pairs(substitutions, Some(cache));
            }
            for it in self.begin() {
                nb <<= &it.substitute_pairs(substitutions, Some(cache));
            }
            let n = nb.constructNode();
            cache.insert(self.clone(), TNode::from(&n));
            n
        }
    }

    /// Apply the substitution of a cache, `substitute(cache)`.
    pub fn substitute_cache(&self, cache: &mut HashMap<TNode, TNode>) -> Node {
        let none: &[(TNode, TNode)] = &[];
        self.substitute_pairs(none, Some(cache))
    }

    /// Returns the kind of this node.
    /// @return the kind
    #[inline]
    pub fn getKind(&self) -> Kind {
        self.assertTNodeNotExpired();
        self.d_nv.d_kind
    }

    /// Returns the metakind of this node.
    /// @return the metakind
    #[inline]
    pub fn getMetaKind(&self) -> MetaKind {
        self.assertTNodeNotExpired();
        metaKindOf(self.getKind())
    }

    /// Returns the number of children this node has.
    /// @return the number of children
    #[inline]
    pub fn getNumChildren(&self) -> usize {
        self.assertTNodeNotExpired();
        self.d_nv.getNumChildren() as usize
    }

    /// If this is a CONST_* Node, extract the constant from it.
    pub fn getConst<T: 'static>(&self) -> std::cell::Ref<'_, T> {
        self.assertTNodeNotExpired();
        self.d_nv.getConst::<T>()
    }

    /// Returns true if this node is a skolem.
    pub fn isSkolem(&self) -> bool {
        self.getKind() == Kind::SKOLEM
    }

    /// Returns the reference count of this node.
    /// @return the refcount
    pub fn getRefCount(&self) -> u32 {
        self.d_nv.getRefCount()
    }

    /// Returns the value of the given attribute that this has been attached.
    /// @param attKind the kind of the attribute
    /// @return the value of the attribute
    pub fn getAttribute<A: AttrKind>(&self, attKind: A) -> A::value_type {
        self.assertTNodeNotExpired();
        self.getNodeManager().getAttribute(self, attKind)
    }

    /// Returns true if this node has been associated an attribute of given
    /// kind.  Additionally, if a pointer to the value_kind is give, and the
    /// attribute value has been set for this node, it will be returned.
    pub fn hasAttribute<A: AttrKind>(&self, attKind: A) -> bool {
        self.assertTNodeNotExpired();
        self.getNodeManager().hasAttribute(self, attKind)
    }

    /// Returns true if this node has been associated an attribute of given
    /// kind.  Additionally, if a pointer to the value_kind is give, and the
    /// attribute value has been set for this node, it will be returned.
    ///
    /// eikon: the overload of `getAttribute` that returns whether the
    /// attribute is set.
    pub fn getAttribute_ret<A: AttrKind>(&self, attKind: A, value: &mut A::value_type) -> bool {
        self.assertTNodeNotExpired();
        self.getNodeManager().getAttribute_ret(self, attKind, value)
    }

    /// Sets the given attribute of this node to the given value.
    /// @param attKind the kind of the atribute
    /// @param value the value to set the attribute to
    pub fn setAttribute<A: AttrKind>(&self, attKind: A, value: A::value_type) {
        self.assertTNodeNotExpired();
        self.getNodeManager().setAttribute(self, attKind, value);
    }

    /// Returns the iterator pointing to the first child.
    /// @return the iterator
    ///
    /// eikon: a Rust iterator, which is also the end, so `end()` is not
    /// ported: `i == n.end()` is `i.next().is_none()`.
    pub fn begin(&self) -> node_value::iterator<'_> {
        self.assertTNodeNotExpired();
        self.d_nv.begin()
    }

    /// Returns the const_reverse_iterator pointing to the last child.
    /// @return the const_reverse_iterator
    ///
    /// eikon: as with `begin()`, the iterator is also the end, so `rend()`
    /// and `end()` are not ported.
    pub fn rbegin(&self) -> std::iter::Rev<node_value::iterator<'_>> {
        self.assertTNodeNotExpired();
        self.d_nv.begin().rev()
    }

    /// Returns the iterator pointing to the first child, if the node's kind
    /// is the same as the parameter, otherwise returns the iterator pointing
    /// to the node itself.  This is useful if you want to pretend to iterate
    /// over a "unary" PLUS, for instance, since unary PLUSes don't exist---
    /// begin(PLUS) will give an iterator over the children if the node's a
    /// PLUS node, otherwise give an iterator over the node itself, as if it
    /// were a unary PLUS.
    /// @param kind the kind to match
    /// @return the kinded_iterator iterating over this Node (if its kind is
    /// not the passed kind) or its children
    ///
    /// eikon: `begin(Kind)`; the iterator is also the end.
    pub fn begin_kind(&self, kind: Kind) -> kinded_iterator<'_> {
        self.assertTNodeNotExpired();
        kinded_iterator::begin(self, kind)
    }

    // constToStream: not yet ported (metakind::nodeValueConstantToStream,
    // which prints through printer/printer).

    /// Construct a boolean equality node.
    pub fn eqNode(&self, right: &TNode) -> Node {
        self.assertTNodeNotExpired();
        self.getNodeManager().mkNode(Kind::EQUAL, (self, right))
    }

    pub fn notNode(&self) -> Node {
        self.assertTNodeNotExpired();
        self.getNodeManager().mkNode(Kind::NOT, self)
    }

    pub fn negate(&self) -> Node {
        self.assertTNodeNotExpired();
        if self.getKind() == Kind::NOT {
            Node::from(self.d_nv.getChild(0))
        } else {
            self.getNodeManager().mkNode(Kind::NOT, self)
        }
    }

    pub fn andNode(&self, right: &TNode) -> Node {
        self.assertTNodeNotExpired();
        self.getNodeManager().mkNode(Kind::AND, (self, right))
    }

    pub fn orNode(&self, right: &TNode) -> Node {
        self.assertTNodeNotExpired();
        self.getNodeManager().mkNode(Kind::OR, (self, right))
    }

    pub fn iteNode(&self, thenpart: &TNode, elsepart: &TNode) -> Node {
        self.assertTNodeNotExpired();
        self.getNodeManager()
            .mkNode(Kind::ITE, (self, thenpart, elsepart))
    }

    pub fn impNode(&self, right: &TNode) -> Node {
        self.assertTNodeNotExpired();
        self.getNodeManager().mkNode(Kind::IMPLIES, (self, right))
    }

    pub fn xorNode(&self, right: &TNode) -> Node {
        self.assertTNodeNotExpired();
        self.getNodeManager().mkNode(Kind::XOR, (self, right))
    }
}

/// `NodeTemplate<ref_count>::kinded_iterator`: iterates over the children of
/// a node of the given kind, or over the node itself if it is of another
/// kind.
pub struct kinded_iterator<'a> {
    d_node: &'a TNode,
    d_child: isize,
    d_end: isize,
}

impl<'a> kinded_iterator<'a> {
    fn begin(n: &'a TNode, k: Kind) -> kinded_iterator<'a> {
        kinded_iterator {
            d_node: n,
            d_child: if n.getKind() == k { 0 } else { -2 },
            d_end: if n.getKind() == k {
                n.getNumChildren() as isize
            } else {
                -1
            },
        }
    }
}

impl<'a> Iterator for kinded_iterator<'a> {
    type Item = &'a TNode;

    fn next(&mut self) -> Option<&'a TNode> {
        if self.d_child == self.d_end {
            return None;
        }
        let r = if self.d_child < 0 {
            self.d_node
        } else {
            &self.d_node[self.d_child as usize]
        };
        if self.d_child != -1 {
            self.d_child += 1;
        }
        Some(r)
    }
}

impl Node {
    /// Returns the null node.
    pub fn null() -> Node {
        Node {
            d_tn: TNode::null(),
        }
    }

    /// eikon: `Node(const expr::NodeValue*)`, which counts the reference.
    pub(crate) fn new_nv(ev: &Rc<NodeValue>) -> Node {
        ev.inc();
        Node {
            d_tn: TNode {
                d_nv: Rc::clone(ev),
            },
        }
    }
}

/* ------------------------------------------------------------------------ */
// Copying, conversion and destruction.
/* ------------------------------------------------------------------------ */

impl Clone for TNode {
    fn clone(&self) -> TNode {
        Assert!(
            self.d_nv.d_rc.get() > 0,
            "TNode constructed from TNode with rc == 0"
        );
        TNode {
            d_nv: Rc::clone(&self.d_nv),
        }
    }
}

impl Clone for Node {
    fn clone(&self) -> Node {
        Assert!(
            self.d_tn.d_nv.d_rc.get() > 0,
            "Node constructed from Node with rc == 0"
        );
        Node::new_nv(&self.d_tn.d_nv)
    }
}

impl From<&TNode> for Node {
    fn from(e: &TNode) -> Node {
        Assert!(
            e.d_nv.d_rc.get() > 0,
            "Node constructed from TNode with rc == 0"
        );
        Node::new_nv(&e.d_nv)
    }
}

impl From<TNode> for Node {
    fn from(e: TNode) -> Node {
        Node::from(&e)
    }
}

impl From<&Node> for TNode {
    fn from(e: &Node) -> TNode {
        Assert!(
            e.d_tn.d_nv.d_rc.get() > 0,
            "TNode constructed from Node with rc == 0"
        );
        e.d_tn.clone()
    }
}

impl Drop for Node {
    fn drop(&mut self) {
        Assert!(
            self.d_tn.d_nv.d_rc.get() > 0,
            "Node reference count would be negative"
        );
        self.d_tn.d_nv.dec();
    }
}

impl Default for TNode {
    fn default() -> TNode {
        TNode::null()
    }
}

impl Default for Node {
    fn default() -> Node {
        Node::null()
    }
}

impl Deref for Node {
    type Target = TNode;

    fn deref(&self) -> &TNode {
        &self.d_tn
    }
}

impl AsRef<TNode> for Node {
    fn as_ref(&self) -> &TNode {
        &self.d_tn
    }
}

impl AsRef<TNode> for TNode {
    fn as_ref(&self) -> &TNode {
        self
    }
}

impl Borrow<TNode> for Node {
    fn borrow(&self) -> &TNode {
        &self.d_tn
    }
}

/* ------------------------------------------------------------------------ */
// Comparison: by NodeValue for equality, by id for order.
/* ------------------------------------------------------------------------ */

impl PartialEq for TNode {
    fn eq(&self, node: &TNode) -> bool {
        self.assertTNodeNotExpired();
        node.assertTNodeNotExpired();
        Rc::ptr_eq(&self.d_nv, &node.d_nv)
    }
}

impl Eq for TNode {}

impl PartialEq for Node {
    fn eq(&self, node: &Node) -> bool {
        self.d_tn == node.d_tn
    }
}

impl Eq for Node {}

impl PartialEq<TNode> for Node {
    fn eq(&self, node: &TNode) -> bool {
        self.d_tn == *node
    }
}

impl PartialEq<Node> for TNode {
    fn eq(&self, node: &Node) -> bool {
        *self == node.d_tn
    }
}

/// We compare by expression ids so, keeping things deterministic and having
/// that subexpressions have to be smaller than the enclosing expressions.
impl Ord for TNode {
    fn cmp(&self, node: &TNode) -> Ordering {
        self.assertTNodeNotExpired();
        node.assertTNodeNotExpired();
        self.d_nv.d_id.cmp(&node.d_nv.d_id)
    }
}

impl PartialOrd for TNode {
    fn partial_cmp(&self, node: &TNode) -> Option<Ordering> {
        Some(self.cmp(node))
    }
}

impl Ord for Node {
    fn cmp(&self, node: &Node) -> Ordering {
        self.d_tn.cmp(&node.d_tn)
    }
}

impl PartialOrd for Node {
    fn partial_cmp(&self, node: &Node) -> Option<Ordering> {
        Some(self.cmp(node))
    }
}

impl PartialOrd<TNode> for Node {
    fn partial_cmp(&self, node: &TNode) -> Option<Ordering> {
        Some(self.d_tn.cmp(node))
    }
}

impl PartialOrd<Node> for TNode {
    fn partial_cmp(&self, node: &Node) -> Option<Ordering> {
        Some(self.cmp(&node.d_tn))
    }
}

/// `std::hash<TNode>`: the id.
impl Hash for TNode {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_usize(self.getId() as usize);
    }
}

/// `std::hash<Node>`: the id.
impl Hash for Node {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.d_tn.hash(state);
    }
}

/* ------------------------------------------------------------------------ */
// Children.
/* ------------------------------------------------------------------------ */

/// Returns the i-th child of this node.
/// @param i the index of the child
/// @return the node representing the i-th child
impl Index<usize> for TNode {
    type Output = TNode;

    fn index(&self, i: usize) -> &TNode {
        self.assertTNodeNotExpired();
        self.d_nv.getChild(i as i32)
    }
}

impl<'a> IntoIterator for &'a TNode {
    type Item = &'a TNode;
    type IntoIter = node_value::iterator<'a>;

    fn into_iter(self) -> node_value::iterator<'a> {
        self.begin()
    }
}

impl<'a> IntoIterator for &'a Node {
    type Item = &'a TNode;
    type IntoIter = node_value::iterator<'a>;

    fn into_iter(self) -> node_value::iterator<'a> {
        self.begin()
    }
}

/// eikon: a short form for debugging and test failures, since printing goes
/// through printer/printer.
impl fmt::Debug for TNode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&*self.d_nv, f)
    }
}

impl fmt::Debug for Node {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.d_tn, f)
    }
}

/// eikon: `std::hash<Node>` and `std::hash<TNode>`, as a hash function
/// object: the id.
pub struct NodeHashFunction;

impl NodeHashFunction {
    pub fn hash(n: &TNode) -> usize {
        n.getId() as usize
    }
}

/// `TNodePairHashFunction`
pub type TNodePairHashFunction = crate::util::hash::PairHashFunction;
