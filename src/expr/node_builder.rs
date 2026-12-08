//! Port of src/expr/node_builder.{h,cpp}.
//!
//! A NodeBuilder collects a kind and children, counting a reference to each
//! child, and makes a Node of them, through the NodeManager's pool, once.
//!
//! Differences forced by Rust:
//! - cvc5 keeps the children in a NodeValue inlined in the builder
//!   (`d_inlineNv`) and moves to a heap-allocated one beyond ten children
//!   (`realloc`, `crop`, `dealloc`); eikon keeps them in a `Vec`, so those
//!   functions have nothing to do and are not ported. The fields of
//!   `d_inlineNv` that carry meaning are fields of the builder: `d_kind`,
//!   and `d_id`, which is 1 if the builder had its kind from the start.
//! - The overloads of `operator<<` are `std::ops::Shl` on `&mut NodeBuilder`
//!   (`&mut nb << &a << &b`), and, for a statement `nb << n;`, whose result
//!   Rust requires to be used, `std::ops::ShlAssign` (`nb <<= &n;`); a
//!   statement `nb << a << b;` is `let _ = &mut nb << &a << &b;`. Those of
//!   `append` are one generic method, and `append(begin, end)` is
//!   `append_iter`.
//!
//! Not yet ported: `maybeCheckType`, which only `CVC5_DEBUG` builds call
//! and which needs the type checker, and `operator<<(std::ostream&, const
//! NodeBuilder&)`, which prints through printer/printer.

use std::ops::{Shl, ShlAssign};
use std::rc::Rc;

use crate::expr::kind::Kind;
use crate::expr::metakind::MetaKind;
use crate::expr::metakind::metakind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::node_value::NodeValue;
use crate::expr::type_node::TypeNode;
use crate::{AlwaysAssert, Assert, AssertArgument};

pub struct NodeBuilder {
    /// `d_inlineNv.d_kind`: the kind of the node under construction.
    d_kind: Kind,

    /// `d_inlineNv.d_id`, which a NodeBuilder uses as a flag: 1 if it had a
    /// kind from the start, 0 if not.
    d_id: u64,

    /// The children of the node under construction, whose references this
    /// builder counts.
    d_children: Vec<TNode>,

    /// The NodeManager this NodeBuilder is associated to.
    d_nm: Rc<NodeManager>,

    /// eikon: `d_nv == nullptr`: whether the builder made its node.
    d_used: bool,
}

impl NodeBuilder {
    /// Construct a NodeBuilder, optionally of the given kind.
    ///
    /// eikon: `NodeBuilder(NodeManager* nm)` and `NodeBuilder(NodeManager*
    /// nm, Kind k)`. The builder holds the NodeManager's `Rc`.
    pub fn new(nm: &NodeManager, k: Option<Kind>) -> NodeBuilder {
        let (d_kind, d_id) = match k {
            None => (Kind::UNDEFINED_KIND, 0),
            Some(k) => {
                Assert!(
                    k != Kind::NULL_EXPR && k != Kind::UNDEFINED_KIND,
                    "illegal Node-building kind"
                );
                // have a kind already
                (k, 1)
            }
        };
        NodeBuilder {
            d_kind,
            d_id,
            d_children: Vec::new(),
            d_nm: nm.this(),
            d_used: false,
        }
    }

    /// Get the kind of this Node-under-construction.
    pub fn getKind(&self) -> Kind {
        Assert!(
            !self.isUsed(),
            "NodeBuilder is one-shot only; attempt to access it after conversion"
        );
        self.d_kind
    }

    /// Get the kind of this Node-under-construction.
    pub fn getMetaKind(&self) -> MetaKind {
        Assert!(
            !self.isUsed(),
            "NodeBuilder is one-shot only; attempt to access it after conversion"
        );
        Assert!(
            self.getKind() != Kind::UNDEFINED_KIND,
            "The metakind of a NodeBuilder is undefined until a Kind is set"
        );
        crate::expr::metakind::metaKindOf(self.d_kind)
    }

    /// Get the current number of children of this Node-under-construction.
    pub fn getNumChildren(&self) -> u32 {
        Assert!(
            !self.isUsed(),
            "NodeBuilder is one-shot only; attempt to access it after conversion"
        );
        Assert!(
            self.getKind() != Kind::UNDEFINED_KIND,
            "The number of children of a NodeBuilder is undefined until a Kind is set"
        );
        let d_nchildren = self.d_children.len() as u32;
        if self.getMetaKind() == metakind::PARAMETERIZED {
            d_nchildren - 1
        } else {
            d_nchildren
        }
    }

    /// Access to the operator of this Node-under-construction.  Only
    /// allowed if this NodeBuilder is unused, and has a defined kind
    /// that is of PARAMETERIZED metakind.
    pub fn getOperator(&self) -> Node {
        Assert!(
            !self.isUsed(),
            "NodeBuilder is one-shot only; attempt to access it after conversion"
        );
        Assert!(
            self.getKind() != Kind::UNDEFINED_KIND,
            "NodeBuilder operator access is not permitted until a Kind is set"
        );
        Assert!(
            self.getMetaKind() == metakind::PARAMETERIZED,
            "NodeBuilder operator access is only permitted on parameterized kinds, not `{}'",
            self.getKind().toString()
        );
        Node::from(&self.d_children[0])
    }

    /// Access to children of this Node-under-construction.  Only allowed
    /// if this NodeBuilder is unused and has a defined kind.
    pub fn getChild(&self, i: i32) -> Node {
        Assert!(
            !self.isUsed(),
            "NodeBuilder is one-shot only; attempt to access it after conversion"
        );
        Assert!(
            self.getKind() != Kind::UNDEFINED_KIND,
            "NodeBuilder child access is not permitted until a Kind is set"
        );
        Assert!(
            i >= 0 && (i as u32) < self.getNumChildren(),
            "index out of range for NodeBuilder::getChild()"
        );
        let mut i = i as usize;
        if self.getMetaKind() == metakind::PARAMETERIZED {
            i += 1;
        }
        Node::from(&self.d_children[i])
    }

    /// "Reset" this node builder (optionally setting a new kind for it),
    /// using the same "inline" memory as at construction time.  This
    /// deallocates NodeBuilder-allocated heap memory, if it was
    /// allocated, and decrements the reference counts of any currently
    /// children in the NodeBuilder.
    ///
    /// This should leave the BuilderType in the state it was after
    /// initial construction, except for Kind, which is set to the
    /// argument, if provided, or UNDEFINED_KIND.  In particular, the
    /// associated NodeManager is not affected by clear().
    pub fn clear(&mut self, k: Option<Kind>) {
        let k = k.unwrap_or(Kind::UNDEFINED_KIND);
        Assert!(k != Kind::NULL_EXPR, "illegal Node-building clear kind");

        if !self.isUsed() {
            self.decrRefCounts();
        } else {
            self.setUnused();
        }

        self.d_kind = k;
        self.d_id = if k == Kind::UNDEFINED_KIND { 0 } else { 1 };
    }

    /// `operator<<(const Kind& k)`: set the Kind of this
    /// Node-under-construction.  It must not have one already.
    fn shlKind(&mut self, k: Kind) -> &mut NodeBuilder {
        Assert!(
            !self.isUsed(),
            "NodeBuilder is one-shot only; attempt to access it after conversion"
        );
        Assert!(
            self.getKind() == Kind::UNDEFINED_KIND || self.d_id == 0,
            "can't redefine the Kind of a NodeBuilder"
        );
        Assert!(
            self.d_id == 0,
            "internal inconsistency with NodeBuilder: d_id != 0"
        );
        AssertArgument!(
            k != Kind::UNDEFINED_KIND && k != Kind::NULL_EXPR && k < Kind::LAST_KIND,
            k,
            "illegal node-building kind"
        );
        // This test means: we didn't have a Kind at the beginning (on
        // NodeBuilder construction or at the last clear()), but we do
        // now.  That means we appended a Kind with operator<<(Kind),
        // which now (lazily) we'll collapse.
        if self.d_id == 0 && self.getKind() != Kind::UNDEFINED_KIND {
            let n2 = self.constructNode();
            self.clear(None);
            self.append(&n2);
        } else if self.d_children.is_empty() {
            self.d_id = 1; // remember that we had a kind from the start
        }
        self.d_kind = k;
        self
    }

    /// `operator<<(TNode n)`: if this Node-under-construction has a Kind
    /// set, collapse it and then append the given child.
    fn shlTNode(&mut self, n: &TNode) -> &mut NodeBuilder {
        Assert!(
            !self.isUsed(),
            "NodeBuilder is one-shot only; attempt to access it after conversion"
        );
        // This test means: we didn't have a Kind at the beginning (on
        // NodeBuilder construction or at the last clear()), but we do
        // now.  That means we appended a Kind with operator<<(Kind),
        // which now (lazily) we'll collapse.
        if self.d_id == 0 && self.getKind() != Kind::UNDEFINED_KIND {
            let n2 = self.constructNode();
            self.clear(None);
            self.append(&n2);
        }
        self.appendTNode(n)
    }

    /// `operator<<(TypeNode n)`: append the given child (a TypeNode).
    fn shlTypeNode(&mut self, n: &TypeNode) -> &mut NodeBuilder {
        Assert!(
            !self.isUsed(),
            "NodeBuilder is one-shot only; attempt to access it after conversion"
        );
        // This test means: we didn't have a Kind at the beginning (on
        // NodeBuilder construction or at the last clear()), but we do
        // now.  That means we appended a Kind with operator<<(Kind),
        // which now (lazily) we'll collapse.
        if self.d_id == 0 && self.getKind() != Kind::UNDEFINED_KIND {
            let n2 = self.constructNode();
            self.clear(None);
            self.append(&n2);
        }
        self.appendTypeNode(n)
    }

    /// Append children: a node or type node, a tuple of them, or a slice or
    /// vector of them.
    ///
    /// eikon: the overloads `append(TNode)`, `append(const TypeNode&)`,
    /// `append(const std::vector<...>&)`.
    pub fn append<A: NodeBuilderArgs>(&mut self, a: A) -> &mut NodeBuilder {
        Assert!(
            !self.isUsed(),
            "NodeBuilder is one-shot only; attempt to access it after conversion"
        );
        a.appendAllTo(self);
        self
    }

    /// `append(const Iterator& begin, const Iterator& end)`.
    pub fn append_iter<I>(&mut self, it: I) -> &mut NodeBuilder
    where
        I: IntoIterator,
        I::Item: NodeBuilderArg,
    {
        Assert!(
            !self.isUsed(),
            "NodeBuilder is one-shot only; attempt to access it after conversion"
        );
        for i in it {
            i.appendTo(self);
        }
        self
    }

    /// Append a child to this Node-under-construction.
    ///
    /// eikon: `append(TNode n)`.
    fn appendTNode(&mut self, n: &TNode) -> &mut NodeBuilder {
        Assert!(
            !self.isUsed(),
            "NodeBuilder is one-shot only; attempt to access it after conversion"
        );
        Assert!(!n.isNull(), "Cannot use NULL Node as a child of a Node");
        Assert!(Rc::ptr_eq(&n.getNodeManager(), &self.d_nm));
        if n.getKind() == Kind::BUILTIN {
            return self.shlKind(NodeManager::operatorToKind(n));
        }
        n.d_nv.inc();
        self.d_children.push(n.clone());
        self
    }

    /// Append a child to this Node-under-construction.
    ///
    /// eikon: `append(const TypeNode& typeNode)`.
    fn appendTypeNode(&mut self, typeNode: &TypeNode) -> &mut NodeBuilder {
        Assert!(
            !self.isUsed(),
            "NodeBuilder is one-shot only; attempt to access it after conversion"
        );
        Assert!(
            !typeNode.isNull(),
            "Cannot use NULL Node as a child of a Node"
        );
        Assert!(Rc::ptr_eq(&typeNode.getNodeManager(), &self.d_nm));
        typeNode.d_nv.inc();
        self.d_children.push(TNode {
            d_nv: Rc::clone(&typeNode.d_nv),
        });
        self
    }

    /// Construct and return a node from this NodeBuilder.
    pub fn constructNode(&mut self) -> Node {
        let nv = self.constructNV();
        let n = Node::new_nv(&nv);
        // eikon: maybeCheckType(n) is not ported (see the top of this file).
        n
    }

    /// Construct and return a TypeNode from this NodeBuilder.
    pub fn constructTypeNode(&mut self) -> TypeNode {
        let nv = self.constructNV();
        TypeNode::new_nv(&nv)
    }

    /* ---------------------------------------------------------------------- */
    // private:
    /* ---------------------------------------------------------------------- */

    /// Returns whether or not this NodeBuilder has been "used"---i.e.,
    /// whether a Node has been extracted with operator Node().
    /// Internally, this state is represented by d_nv pointing to NULL.
    #[inline]
    fn isUsed(&self) -> bool {
        self.d_used
    }

    /// Set this NodeBuilder to the `used' state.
    #[inline]
    fn setUsed(&mut self) {
        Assert!(
            !self.isUsed(),
            "Internal error: bad `used' state in NodeBuilder!"
        );
        Assert!(
            self.d_children.is_empty(),
            "Internal error: bad `inline' state in NodeBuilder!"
        );
        self.d_used = true;
    }

    /// Set this NodeBuilder to the `unused' state.  Should only be done
    /// from clear().
    #[inline]
    fn setUnused(&mut self) {
        Assert!(
            self.isUsed(),
            "Internal error: bad `used' state in NodeBuilder!"
        );
        Assert!(
            self.d_children.is_empty(),
            "Internal error: bad `inline' state in NodeBuilder!"
        );
        self.d_used = false;
    }

    /// Decrement child reference counts and clear the children.
    fn decrRefCounts(&mut self) {
        // eikon: the children are taken out of the builder before they are
        // released, since releasing one can reclaim zombies.
        let children = std::mem::take(&mut self.d_children);
        for i in &children {
            i.d_nv.dec();
        }
    }

    /// Construct the node value out of the node builder.
    fn constructNV(&mut self) -> Rc<NodeValue> {
        Assert!(
            !self.isUsed(),
            "NodeBuilder is one-shot only; attempt to access it after conversion"
        );
        Assert!(
            self.getKind() != Kind::UNDEFINED_KIND,
            "Can't make an expression of an undefined kind!"
        );

        // NOTE: The comments in this function refer to the cases in the
        // file comments at the top of this file.

        // Case 0: If a VARIABLE
        if self.getMetaKind() == metakind::VARIABLE
            || self.getMetaKind() == metakind::NULLARY_OPERATOR
        {
            // 0. If a VARIABLE, treat similarly to 1(b), except that we know
            // there are no children (no reference counts to reason about),
            // and we don't keep VARIABLE-kinded Nodes in the NodeManager
            // pool.

            Assert!(
                self.d_children.is_empty(),
                "improperly-formed VARIABLE-kinded NodeBuilder: no children permitted"
            );

            // we have to copy the inline NodeValue out
            let mut nv = NodeValue::new(self.d_kind, Rc::downgrade(&self.d_nm), Box::new([]));
            // there are no children, so we don't have to worry about
            // reference counts in this case.
            nv.d_id = self.d_nm.nextId();
            self.setUsed();
            return Rc::new(nv);
        }

        // check that there are the right # of children for this kind
        Assert!(
            self.getMetaKind() != metakind::CONSTANT,
            "Cannot make Nodes with NodeBuilder that have CONSTANT-kinded kinds"
        );
        Assert!(
            self.getNumChildren() >= metakind::getMinArityForKind(self.getKind()),
            "Nodes with kind `{}` must have at least {} children (the one under construction has {})",
            self.getKind().toString(),
            metakind::getMinArityForKind(self.getKind()),
            self.getNumChildren()
        );
        Assert!(
            self.getNumChildren() <= metakind::getMaxArityForKind(self.getKind()),
            "Nodes with kind `{}` must have at most {} children (the one under construction has {})",
            self.getKind().toString(),
            metakind::getMaxArityForKind(self.getKind()),
            self.getNumChildren()
        );
        AlwaysAssert!(
            self.d_children.len() < (1usize << NodeValue::NBITS_NCHILDREN),
            "attempt to realloc() a NodeBuilder to size {} (beyond hard limit of {})",
            self.d_children.len(),
            NodeValue::MAX_CHILDREN
        );

        // Implementation differs depending on whether the NodeValue was
        // malloc'ed or not and whether or not it's in the already-been-seen
        // NodeManager pool of Nodes.  See implementation notes at the top
        // of this file.

        // eikon: cases 1 and 2 of cvc5 differ only in where the children
        // are; here they are in a NodeValue made to look up the pool.
        let children = std::mem::take(&mut self.d_children).into_boxed_slice();
        let mut nv = NodeValue::new(self.d_kind, Rc::downgrade(&self.d_nm), children);
        if let Some(poolNv) = self.d_nm.poolLookup(&nv) {
            /* Subcase (a): The Node under construction already exists in
             * the NodeManager's pool. */

            /* 1(a). Reference-counts for all children in d_inlineNv must be
             * decremented, and the NodeBuilder must be marked as "used" and
             * the number of children set to zero so that we don't decrement
             * them again on destruction.  The existing NodeManager pool
             * entry is returned.
             */
            nv.decrRefCounts();
            drop(nv);
            self.setUsed();
            poolNv
        } else {
            /* Subcase (b): The Node under construction is NOT already in
             * the NodeManager's pool. */

            /* 1(b). A new heap-allocated NodeValue must be constructed and
             * all settings and children from d_inlineNv copied into it.
             * This new NodeValue is put into the NodeManager's pool.  The
             * NodeBuilder is marked as "used" and the number of children in
             * d_inlineNv set to zero so that we don't decrement child
             * reference counts on destruction (the child reference counts
             * have been "taken over" by the new NodeValue).  We return a
             * Node wrapper for this new NodeValue, which increments its
             * reference count. */
            nv.d_id = self.d_nm.nextId();
            self.setUsed();
            let nv = Rc::new(nv);
            self.d_nm.poolInsert(&nv);
            nv
        }
    }
}

impl Clone for NodeBuilder {
    /// Copy constructor.
    fn clone(&self) -> NodeBuilder {
        let mut nb = NodeBuilder {
            d_kind: self.d_kind,
            d_id: self.d_id,
            d_children: Vec::new(),
            d_nm: Rc::clone(&self.d_nm),
            d_used: false,
        };
        // internalCopy(nb)
        if self.isUsed() {
            nb.setUsed();
            return nb;
        }
        nb.d_children = self.d_children.clone();
        for i in &nb.d_children {
            i.d_nv.inc();
        }
        nb
    }
}

impl Drop for NodeBuilder {
    /// Destructor.
    fn drop(&mut self) {
        if !self.isUsed() {
            self.decrRefCounts();
        }
    }
}

/// `operator[](int i)`, which is `getChild(i)`.
///
/// eikon: Rust's `Index` returns a reference, so this makes the checks
/// `getChild` makes and returns the child itself rather than a new Node.
impl std::ops::Index<usize> for NodeBuilder {
    type Output = TNode;

    fn index(&self, i: usize) -> &TNode {
        Assert!(
            !self.isUsed(),
            "NodeBuilder is one-shot only; attempt to access it after conversion"
        );
        Assert!(
            self.getKind() != Kind::UNDEFINED_KIND,
            "NodeBuilder child access is not permitted until a Kind is set"
        );
        Assert!(
            (i as u32) < self.getNumChildren(),
            "index out of range for NodeBuilder::getChild()"
        );
        let mut i = i;
        if self.getMetaKind() == metakind::PARAMETERIZED {
            i += 1;
        }
        &self.d_children[i]
    }
}

/// eikon: `operator Node()`.
impl From<NodeBuilder> for Node {
    fn from(mut nb: NodeBuilder) -> Node {
        nb.constructNode()
    }
}

/// eikon: `operator TypeNode()`.
impl From<NodeBuilder> for TypeNode {
    fn from(mut nb: NodeBuilder) -> TypeNode {
        nb.constructTypeNode()
    }
}

impl<'a> Shl<Kind> for &'a mut NodeBuilder {
    type Output = &'a mut NodeBuilder;

    fn shl(self, k: Kind) -> &'a mut NodeBuilder {
        self.shlKind(k)
    }
}

impl<'a> Shl<&TNode> for &'a mut NodeBuilder {
    type Output = &'a mut NodeBuilder;

    fn shl(self, n: &TNode) -> &'a mut NodeBuilder {
        self.shlTNode(n)
    }
}

impl<'a> Shl<&Node> for &'a mut NodeBuilder {
    type Output = &'a mut NodeBuilder;

    fn shl(self, n: &Node) -> &'a mut NodeBuilder {
        self.shlTNode(n)
    }
}

impl<'a> Shl<&TypeNode> for &'a mut NodeBuilder {
    type Output = &'a mut NodeBuilder;

    fn shl(self, n: &TypeNode) -> &'a mut NodeBuilder {
        self.shlTypeNode(n)
    }
}

impl ShlAssign<Kind> for NodeBuilder {
    fn shl_assign(&mut self, k: Kind) {
        self.shlKind(k);
    }
}

impl ShlAssign<&TNode> for NodeBuilder {
    fn shl_assign(&mut self, n: &TNode) {
        self.shlTNode(n);
    }
}

impl ShlAssign<&Node> for NodeBuilder {
    fn shl_assign(&mut self, n: &Node) {
        self.shlTNode(n);
    }
}

impl ShlAssign<&TypeNode> for NodeBuilder {
    fn shl_assign(&mut self, n: &TypeNode) {
        self.shlTypeNode(n);
    }
}

/// eikon: one child of a node, as `NodeBuilder::append` and
/// `NodeManager::mkNode` take it: a node (counted or not) or a type node.
pub trait NodeBuilderArg {
    fn appendTo(self, nb: &mut NodeBuilder);
}

impl NodeBuilderArg for &TNode {
    fn appendTo(self, nb: &mut NodeBuilder) {
        nb.appendTNode(self);
    }
}

impl NodeBuilderArg for &Node {
    fn appendTo(self, nb: &mut NodeBuilder) {
        nb.appendTNode(self);
    }
}

impl NodeBuilderArg for TNode {
    fn appendTo(self, nb: &mut NodeBuilder) {
        nb.appendTNode(&self);
    }
}

impl NodeBuilderArg for Node {
    fn appendTo(self, nb: &mut NodeBuilder) {
        nb.appendTNode(&self);
    }
}

impl NodeBuilderArg for &TypeNode {
    fn appendTo(self, nb: &mut NodeBuilder) {
        nb.appendTypeNode(self);
    }
}

impl NodeBuilderArg for TypeNode {
    fn appendTo(self, nb: &mut NodeBuilder) {
        nb.appendTypeNode(&self);
    }
}

/// eikon: the children of a node, as `NodeBuilder::append` and
/// `NodeManager::mkNode` take them: none (`()`), one, a tuple of up to
/// five, or a slice, array or vector.
pub trait NodeBuilderArgs {
    fn appendAllTo(self, nb: &mut NodeBuilder);
}

impl NodeBuilderArgs for () {
    fn appendAllTo(self, _nb: &mut NodeBuilder) {}
}

impl<A: NodeBuilderArg> NodeBuilderArgs for A {
    fn appendAllTo(self, nb: &mut NodeBuilder) {
        self.appendTo(nb);
    }
}

impl<A: NodeBuilderArg> NodeBuilderArgs for (A,) {
    fn appendAllTo(self, nb: &mut NodeBuilder) {
        self.0.appendTo(nb);
    }
}

impl<A: NodeBuilderArg, B: NodeBuilderArg> NodeBuilderArgs for (A, B) {
    fn appendAllTo(self, nb: &mut NodeBuilder) {
        self.0.appendTo(nb);
        self.1.appendTo(nb);
    }
}

impl<A: NodeBuilderArg, B: NodeBuilderArg, C: NodeBuilderArg> NodeBuilderArgs for (A, B, C) {
    fn appendAllTo(self, nb: &mut NodeBuilder) {
        self.0.appendTo(nb);
        self.1.appendTo(nb);
        self.2.appendTo(nb);
    }
}

impl<A: NodeBuilderArg, B: NodeBuilderArg, C: NodeBuilderArg, D: NodeBuilderArg> NodeBuilderArgs
    for (A, B, C, D)
{
    fn appendAllTo(self, nb: &mut NodeBuilder) {
        self.0.appendTo(nb);
        self.1.appendTo(nb);
        self.2.appendTo(nb);
        self.3.appendTo(nb);
    }
}

impl<A: NodeBuilderArg, B: NodeBuilderArg, C: NodeBuilderArg, D: NodeBuilderArg, E: NodeBuilderArg>
    NodeBuilderArgs for (A, B, C, D, E)
{
    fn appendAllTo(self, nb: &mut NodeBuilder) {
        self.0.appendTo(nb);
        self.1.appendTo(nb);
        self.2.appendTo(nb);
        self.3.appendTo(nb);
        self.4.appendTo(nb);
    }
}

impl<'a, T> NodeBuilderArgs for &'a [T]
where
    &'a T: NodeBuilderArg,
{
    fn appendAllTo(self, nb: &mut NodeBuilder) {
        for i in self {
            i.appendTo(nb);
        }
    }
}

impl<'a, T> NodeBuilderArgs for &'a Vec<T>
where
    &'a T: NodeBuilderArg,
{
    fn appendAllTo(self, nb: &mut NodeBuilder) {
        for i in self {
            i.appendTo(nb);
        }
    }
}

impl<'a, T, const N: usize> NodeBuilderArgs for &'a [T; N]
where
    &'a T: NodeBuilderArg,
{
    fn appendAllTo(self, nb: &mut NodeBuilder) {
        for i in self {
            i.appendTo(nb);
        }
    }
}

impl<T: NodeBuilderArg> NodeBuilderArgs for Vec<T> {
    fn appendAllTo(self, nb: &mut NodeBuilder) {
        for i in self {
            i.appendTo(nb);
        }
    }
}
