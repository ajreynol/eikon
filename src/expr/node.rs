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
//! A thrown exception must be `Send` (docs/porting.md, "Exceptions") and a
//! `Node` is not, so `TypeCheckingExceptionPrivate` holds the key of its node
//! in a table of the thread that threw it. The table holds the node, counted,
//! until the exception is dropped, as cvc5's `new Node(node)` does until the
//! exception's destructor, so the node is freed when cvc5 frees it.
//!
//! A node prints with the stream's settings, through `StreamOut`
//! (`operator<<`), not `Display` (docs/porting.md, "Streams"); `Debug`
//! writes a short form for test failures.

use std::borrow::Borrow;
use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::ops::{Deref, Index};
use std::rc::Rc;

use crate::Assert;
use crate::attribute;
use crate::base::exception::{Exception, ExceptionClass};
use crate::base::ostream::{StreamOut, ostream, stringstream};
use crate::expr::attribute_internals::AttrKind;
use crate::expr::internal_skolem_id::InternalSkolemId;
use crate::expr::kind::{Kind, isClosureKind};
use crate::expr::metakind::metakind;
use crate::expr::metakind::{MetaKind, metaKindOf};
use crate::expr::node_builder::NodeBuilder;
use crate::expr::node_manager::NodeManager;
use crate::expr::node_manager_attributes::VarNameAttr;
use crate::expr::node_value::{self, NodeValue};
use crate::expr::type_checker::TypeChecker;
use crate::expr::type_node::TypeNode;
use crate::include::cvc5::cvc5_skolem_id::SkolemId;
use crate::throw;
use crate::util::hash::HashMap;

/// Exception thrown during the type-checking phase, it can be
/// thrown by node.getType().
pub struct TypeCheckingExceptionPrivate {
    pub(crate) base: Exception,
    /// The node responsible for the failure
    ///
    /// eikon: its key in `TYPE_CHECKING_EXCEPTION_NODES` (above).
    d_node: u64,
}

thread_local! {
    /// eikon: the nodes of the `TypeCheckingExceptionPrivate`s of this
    /// thread that are not yet dropped, by key, and the next key.
    static TYPE_CHECKING_EXCEPTION_NODES: std::cell::RefCell<(u64, HashMap<u64, Node>)> =
        std::cell::RefCell::new((0, HashMap::default()));
}

impl TypeCheckingExceptionPrivate {
    /// Construct the exception with the problematic node and the message
    /// @param node the problematic node
    /// @param message the message explaining the failure
    pub fn new(node: &TNode, message: impl Into<std::string::String>) -> Self {
        let d_node = TYPE_CHECKING_EXCEPTION_NODES.with(|t| {
            let mut t = t.borrow_mut();
            let key = t.0;
            t.0 += 1;
            t.1.insert(key, Node::from(node));
            key
        });
        TypeCheckingExceptionPrivate {
            base: Exception::new(message),
            d_node,
        }
    }

    /// Get the Node that caused the type-checking to fail.
    /// @return the node
    pub fn getNode(&self) -> Node {
        TYPE_CHECKING_EXCEPTION_NODES.with(|t| t.borrow().1[&self.d_node].clone())
    }
}

impl Drop for TypeCheckingExceptionPrivate {
    /// Destructor
    fn drop(&mut self) {
        // eikon: the node is dropped after the table is released, since
        // dropping it may reclaim zombies.
        let n = TYPE_CHECKING_EXCEPTION_NODES.with(|t| t.borrow_mut().1.remove(&self.d_node));
        drop(n);
    }
}

impl fmt::Debug for TypeCheckingExceptionPrivate {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TypeCheckingExceptionPrivate")
            .field("d_msg", &self.base.d_msg)
            .finish()
    }
}

impl ExceptionClass for TypeCheckingExceptionPrivate {
    fn what(&self) -> &str {
        ExceptionClass::what(&self.base)
    }
    fn upcast(&self, t: std::any::TypeId) -> Option<&dyn std::any::Any> {
        if t == std::any::TypeId::of::<TypeCheckingExceptionPrivate>() {
            Some(self)
        } else {
            ExceptionClass::upcast(&self.base, t)
        }
    }
    /// Returns the message corresponding to the type-checking failure.
    /// We prefer toStream() to toString() because that keeps the expr-depth
    /// and expr-language settings present in the stream.
    fn toStream(&self, os: &mut dyn ostream) -> fmt::Result {
        let n = self.getNode();
        crate::stream!(
            os,
            "Error during type checking: ",
            self.base.d_msg,
            "\n",
            n,
            "\n",
            "The ill-typed expression: ",
            n
        );
        Ok(())
    }
}

pub struct UnknownTypeException {
    pub(crate) base: TypeCheckingExceptionPrivate,
}

impl fmt::Debug for UnknownTypeException {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnknownTypeException")
            .field("base", &self.base)
            .finish()
    }
}

crate::exception_class!(UnknownTypeException: TypeCheckingExceptionPrivate, base);

impl UnknownTypeException {
    pub fn new(n: &TNode) -> Self {
        UnknownTypeException {
            base: TypeCheckingExceptionPrivate::new(
                n,
                "this expression contains an element of unknown type (such as an \
                 abstract value); its type cannot be computed until it is substituted away",
            ),
        }
    }
}

/// Is this node constant? (and has that been computed yet?)
pub struct IsConstTag;
pub struct IsConstComputedTag;
attribute!(pub IsConstAttr = Attribute<IsConstTag, bool>);
attribute!(pub IsConstComputedAttr = Attribute<IsConstComputedTag, bool>);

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

    /// Returns true if this node represents a constant
    /// @return true if const
    pub fn isConst(&self) -> bool {
        self.assertTNodeNotExpired();
        if self.isNull() {
            return false;
        }
        let mk = self.getMetaKind();
        if mk == metakind::CONSTANT {
            true
        } else if mk == metakind::VARIABLE {
            false
        } else if self.getAttribute(IsConstComputedAttr) {
            self.getAttribute(IsConstAttr)
        } else {
            let bval = TypeChecker::computeIsConst(&self.getNodeManager(), self);
            self.setAttribute(IsConstAttr, bval);
            self.setAttribute(IsConstComputedAttr, true);
            bval
        }
    }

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

    /// Returns the type of this node.
    /// @param check whether we should check the type as we compute it
    /// (default: false)
    /// @return the type
    ///
    /// Note that type computation is constant-time if `check` is false, as
    /// the result is cached. Once computed (with or without checking), a
    /// node's type is constant and will be cached: subsequent calls to
    /// getType() without type checking will be constant-time; and if
    /// checking was requested, subsequent calls to getType(), with or
    /// without type checking, will be constant time.
    ///
    /// NOTE: A TypeCheckingException can be thrown even when type checking is
    /// not requested. getType() will always return a valid and correct type
    /// and, thus, an exception will be thrown when no valid or correct type
    /// can be computed (e.g., if the arguments to a bit-vector operation
    /// aren't bit-vectors). When type checking is not requested, getType()
    /// will do the minimum amount of checking required to return a valid
    /// result.
    pub fn getType(&self, check: Option<bool>) -> TypeNode {
        self.assertTNodeNotExpired();
        let check = check.unwrap_or(false);
        let tn = NodeManager::getType(self, Some(check), None);
        if tn.isNull() {
            // recompute with an error stream and throw a type exception
            let mut errOutTmp = stringstream::new();
            let _ = NodeManager::getType(self, Some(check), Some(&mut errOutTmp));
            throw!(TypeCheckingExceptionPrivate::new(self, errOutTmp.str()));
        }
        tn
    }

    /// Same as getType, but does not throw a type exception if this term is
    /// not well-typed. Instead, this method will return the null type.
    pub fn getTypeOrNull(&self, check: Option<bool>) -> TypeNode {
        self.assertTNodeNotExpired();
        NodeManager::getType(self, check, None)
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

    /// @return the skolem identifier of this node.
    pub fn getSkolemId(&self) -> SkolemId {
        self.getNodeManager().getSkolemManager().getId(self)
    }

    /// @return the skolem indices of this node.
    pub fn getSkolemIndices(&self) -> Vec<Node> {
        self.getNodeManager().getSkolemManager().getIndices(self)
    }

    /// @return the internal skolem function id, for skolems whose id is
    /// SkolemId::INTERNAL.
    pub fn getInternalSkolemId(&self) -> InternalSkolemId {
        self.getNodeManager().getSkolemManager().getInternalId(self)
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

    /// Converts this node into a string representation.
    /// @return the string representation of this node.
    pub fn toString(&self) -> String {
        self.assertTNodeNotExpired();
        self.d_nv.toString()
    }

    /// Converts this node into a string representation and sends it to the
    /// given stream
    ///
    /// @param out the stream to serialize this node to
    pub fn toStream(&self, out: &mut dyn ostream) {
        self.assertTNodeNotExpired();
        self.d_nv.toStream(out);
    }

    /// Converts this node into a string representation and sends it to the
    /// given stream
    ///
    /// @param out the stream to serialize this node to
    pub fn constToStream(&self, out: &mut dyn ostream) {
        self.assertTNodeNotExpired();
        metakind::nodeValueConstantToStream(out, &self.d_nv);
    }

    /// Very basic pretty printer for Node.
    /// @param out output stream to print to.
    /// @param indent number of spaces to indent the formula by.
    pub fn printAst(&self, out: &mut dyn ostream, indent: Option<i32>) {
        self.assertTNodeNotExpired();
        self.d_nv.printAst(out, indent);
    }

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

/// `std::ostream& operator<<(std::ostream& out, TNode n)`: printed with the
/// stream's settings, so a node has no `Display` (docs/porting.md,
/// "Streams").
impl StreamOut for TNode {
    fn stream_out(&self, out: &mut dyn ostream) {
        self.toStream(out);
    }
}

impl fmt::Debug for Node {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.d_tn, f)
    }
}

impl StreamOut for Node {
    fn stream_out(&self, out: &mut dyn ostream) {
        self.toStream(out);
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
