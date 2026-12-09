//! Port of src/expr/node_value.{h,cpp}.
//!
//! A NodeValue is the shared, immutable representation of a term, behind an
//! `Rc` (docs/porting.md, "Shared terms"). `d_rc` is cvc5's reference count:
//! `Node`s and `TypeNode`s count, `TNode`s do not, and a value whose count
//! drops to zero becomes a zombie of its NodeManager, which frees it as cvc5
//! does. The `Rc`'s own count only keeps the memory alive, so that a `TNode`
//! used after its value was freed reads a dead value where cvc5's behaviour
//! is undefined.
//!
//! Differences forced by Rust:
//! - The children are a boxed slice of `TNode`s, not an array inlined after
//!   the header, and a constant's payload is a separate `Box<dyn Any>`
//!   (`d_const`), so `d_nchildren` is the length of the slice and a constant
//!   has none. The payload is behind a `RefCell` because reclaiming a
//!   constant destroys it while the value may still be referenced.
//! - `d_kind` is a `Kind`; cvc5 packs it into 10 bits.
//! - `d_nm` is a `Weak` reference: a NodeValue must not keep its
//!   NodeManager alive.
//! - Dropping a value drops its children's `Rc`s iteratively, so that a deep
//!   term does not overflow the stack.
//!
//! Left out: `operator<<(std::ostream&, const NodeValue&)`, which only
//! traces use (trace output is not ported).

use std::any::Any;
use std::cell::{Cell, Ref, RefCell};
use std::collections::HashSet;
use std::fmt;
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::base::ostream::{ostream, stringstream};
use crate::expr::kind::Kind;
use crate::expr::metakind::metakind::{self, NodeValueCompare};
use crate::expr::metakind::{MetaKind, metaKindOf};
use crate::expr::node::TNode;
use crate::expr::node_manager::NodeManager;
use crate::printer::printer::Printer;

thread_local! {
  /// `static NodeValue* s_null` of `NodeValue::null()`.
  static s_null: Rc<NodeValue> = Rc::new(NodeValue::new_null(0));
}

/// This is a NodeValue.
pub struct NodeValue {
    /* ------------------------------------------------------------------------ */
    // eikon: the fields are private to the term layer, as cvc5's are to its
    // friends (NodeTemplate, TypeNode, NodeBuilder, NodeManager, metakind).
    /* ------------------------------------------------------------------------ */
    /// The ID (0 is reserved for the null value)
    pub(crate) d_id: u64,

    /// The expression's reference count.
    pub(crate) d_rc: Cell<u32>,

    /// Kind of the expression
    pub(crate) d_kind: Kind,

    /// The NodeManager instance that owns this node value.
    pub(crate) d_nm: Weak<NodeManager>,

    /// Variable number of child nodes
    pub(crate) d_children: Box<[TNode]>,

    /// eikon: the payload of a constant (in cvc5, stored in place of the
    /// children).
    pub(crate) d_const: RefCell<Option<Box<dyn Any>>>,
}

/// `NodeValue::iterator<T>`: an iterator over the children of a NodeValue,
/// the operator of a parameterized kind excepted.
pub struct iterator<'a> {
    d_i: std::slice::Iter<'a, TNode>,
}

impl<'a> Iterator for iterator<'a> {
    type Item = &'a TNode;

    fn next(&mut self) -> Option<&'a TNode> {
        self.d_i.next()
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.d_i.size_hint()
    }
}

impl DoubleEndedIterator for iterator<'_> {
    fn next_back(&mut self) -> Option<Self::Item> {
        self.d_i.next_back()
    }
}

impl ExactSizeIterator for iterator<'_> {}

impl NodeValue {
    /* ------------------------------------------------------------------------ */
    // public:
    /* ------------------------------------------------------------------------ */

    pub fn getId(&self) -> u64 {
        self.d_id
    }

    pub fn getKind(&self) -> Kind {
        Self::dKindToKind(self.d_kind)
    }

    pub fn getMetaKind(&self) -> MetaKind {
        metaKindOf(self.getKind())
    }

    /// eikon: `None` for the null value, whose `d_nm` is null in cvc5, and
    /// while the NodeManager is being destroyed.
    pub fn getNodeManager(&self) -> Option<Rc<NodeManager>> {
        self.d_nm.upgrade()
    }

    pub fn getNumChildren(&self) -> u32 {
        let d_nchildren = self.d_children.len() as u32;
        if self.getMetaKind() == metakind::PARAMETERIZED {
            d_nchildren - 1
        } else {
            d_nchildren
        }
    }

    /* ------------------------------ Header ---------------------------------- */
    /// Number of bits reserved for reference counting.
    pub const NBITS_REFCOUNT: u32 = 20;
    /// Number of bits reserved for node kind.
    pub const NBITS_KIND: u32 = 10;
    /// Number of bits reserved for node id.
    pub const NBITS_ID: u32 = 40;
    /// Number of bits reserved for number of children.
    pub const NBITS_NCHILDREN: u32 = 26;
    /* ------------------- This header fits into 96 bits ---------------------- */

    /// Maximum number of children possible.
    pub const MAX_CHILDREN: u32 = (1u32 << Self::NBITS_NCHILDREN) - 1;

    pub fn getRefCount(&self) -> u32 {
        self.d_rc.get()
    }

    pub fn getOperator(&self) -> &TNode {
        Assert!(self.getMetaKind() == metakind::PARAMETERIZED);
        &self.d_children[0]
    }

    pub fn getChild(&self, i: i32) -> &TNode {
        let mut i = i;
        if self.getMetaKind() == metakind::PARAMETERIZED {
            i += 1;
        }

        Assert!(i >= 0 && (i as usize) < self.d_children.len());
        &self.d_children[i as usize]
    }

    /// If this is a CONSTANT_* Node, extract the constant from it.
    ///
    /// eikon: the payload is borrowed from its `RefCell`; it panics if the
    /// payload is not a `T`, or was destroyed with its value.
    pub fn getConst<T: 'static>(&self) -> Ref<'_, T> {
        Ref::map(self.d_const.borrow(), |c| {
            c.as_deref()
                .and_then(|p| p.downcast_ref::<T>())
                .expect("NodeValue::getConst: not a constant of this type")
        })
    }

    /// eikon: the null value is one per thread, as Rc is.
    pub fn null() -> Rc<NodeValue> {
        s_null.with(Rc::clone)
    }

    /// eikon: whether `nv` is the null value.
    pub(crate) fn isNullValue(nv: &Rc<NodeValue>) -> bool {
        s_null.with(|n| Rc::ptr_eq(n, nv))
    }

    /// Hash this NodeValue.  For hash_maps, hash_sets, etc.. but this is
    /// for expr package internal use only at present!  This is likely to
    /// be POORLY PERFORMING for other uses!  For example, this gives
    /// collisions for all VARIABLEs.
    /// @return the hash value of this expression.
    pub fn poolHash(&self) -> usize {
        if self.getMetaKind() == metakind::CONSTANT {
            return NodeValueCompare::constHash(self);
        }

        let mut hash: usize = Self::kindToDKind(self.d_kind) as usize;
        for i in self.d_children.iter() {
            hash ^= (i.d_nv.d_id as usize)
                .wrapping_add(0x9e3779b9)
                .wrapping_add(hash << 6)
                .wrapping_add(hash >> 2);
        }
        hash
    }

    /// eikon: cvc5 packs the kind into `NBITS_KIND` bits; eikon stores the
    /// `Kind`, so this and `dKindToKind` are the identity.
    #[inline]
    pub fn kindToDKind(k: Kind) -> u32 {
        (k as i32 as u32) & Self::kindMask
    }

    #[inline]
    pub fn dKindToKind(d: Kind) -> Kind {
        d
    }

    /// eikon: of the `Rc` that holds the node value, since printing makes a
    /// TNode of it.
    pub fn toString(self: &Rc<Self>) -> String {
        let mut ss = stringstream::new();
        self.toStream(&mut ss);
        ss.str()
    }

    /// eikon: of the `Rc` that holds the node value, since printing makes a
    /// TNode of it.
    pub fn toStream(self: &Rc<Self>, out: &mut dyn ostream) {
        // Ensure that this node value is live for the length of this call.
        // It really breaks things badly if we don't have a nonzero ref
        // count, even just for printing.
        let _guard = RefCountGuard::new(self);

        <dyn Printer>::getPrinter(out).toStream(out, &TNode::new_nv(self));
    }

    pub fn printAst(&self, out: &mut dyn ostream, ind: Option<i32>) {
        let ind = ind.unwrap_or(0);
        let _guard = RefCountGuard::new(self);

        Self::indent(out, ind);
        let _ = write!(out, "(");
        crate::stream!(out, self.getKind());
        if self.getMetaKind() == metakind::VARIABLE
            || self.getMetaKind() == metakind::NULLARY_OPERATOR
        {
            let _ = write!(out, " {}", self.getId());
        } else if self.getMetaKind() == metakind::CONSTANT {
            let _ = write!(out, " ");
            metakind::nodeValueConstantToStream(out, self);
        } else if !self.d_children.is_empty() {
            for child in self.d_children.iter() {
                let _ = writeln!(out);
                child.d_nv.printAst(out, Some(ind + 1));
            }
            let _ = writeln!(out);
            Self::indent(out, ind);
        }
        let _ = write!(out, ")");
    }

    /// `begin<T>()`: the children, the operator of a parameterized kind
    /// excepted.
    pub fn begin(&self) -> iterator<'_> {
        let mut firstChild = 0;
        if self.getMetaKind() == metakind::PARAMETERIZED {
            firstChild += 1;
        }
        iterator {
            d_i: self.d_children[firstChild..].iter(),
        }
    }

    /* ------------------------------------------------------------------------ */
    // private:
    /* ------------------------------------------------------------------------ */

    /// Maximum reference count possible.  Used for sticky
    /// reference-counting.  Should be (1 << num_bits(d_rc)) - 1
    pub(crate) const MAX_RC: u32 = (1u32 << Self::NBITS_REFCOUNT) - 1;

    /// A mask for d_kind field.  Should be (1 << num_bits(d_kind)) - 1
    pub(crate) const kindMask: u32 = (1u32 << Self::NBITS_KIND) - 1;

    /// Uninitializing constructor for NodeBuilder's use.
    ///
    /// eikon: a value with the given header and children, for NodeBuilder and
    /// NodeManager, which set its id when it goes into the pool.
    pub(crate) fn new(kind: Kind, nm: Weak<NodeManager>, children: Box<[TNode]>) -> NodeValue {
        NodeValue {
            d_id: 0,
            d_rc: Cell::new(0),
            d_kind: kind,
            d_nm: nm,
            d_children: children,
            d_const: RefCell::new(None),
        }
    }

    /// Private constructor for the null value.
    fn new_null(_: i32) -> NodeValue {
        NodeValue {
            d_id: 0,
            d_rc: Cell::new(Self::MAX_RC),
            d_kind: Kind::NULL_EXPR,
            d_nm: Weak::new(),
            d_children: Box::new([]),
            d_const: RefCell::new(None),
        }
    }

    pub(crate) fn inc(self: &Rc<Self>) {
        let d_rc = self.d_rc.get();
        if d_rc < Self::MAX_RC - 1 {
            self.d_rc.set(d_rc + 1);
        } else if d_rc == Self::MAX_RC - 1 {
            self.d_rc.set(d_rc + 1);
            self.markRefCountMaxedOut();
        }
    }

    pub(crate) fn dec(self: &Rc<Self>) {
        let d_rc = self.d_rc.get();
        // Check if the refcount is maxed out
        if d_rc < Self::MAX_RC {
            // eikon: the bit field wraps from 0 to MAX_RC.
            let d_rc = d_rc.wrapping_sub(1) & Self::MAX_RC;
            self.d_rc.set(d_rc);
            if d_rc == 0 {
                // if d_rc is 0 after decrementing, mark it for deletion
                self.markForDeletion();
            }
        }
    }

    /// Uses the NodeManager owning this NodeValue to mark it as maxed out.
    fn markRefCountMaxedOut(self: &Rc<Self>) {
        let nm = self.d_nm.upgrade();
        Assert!(
            nm.is_some(),
            "No current NodeManager on incrementing of NodeValue: maybe a public cvc5 \
       interface function is missing a NodeManagerScope ?"
        );
        if let Some(nm) = nm {
            nm.markRefCountMaxedOut(self);
        }
    }

    /// Uses the NodeManager owning this NodeValue to mark it for deletion.
    ///
    /// eikon: while the NodeManager is being destroyed, it is gone, and the
    /// value is freed with its pool.
    fn markForDeletion(self: &Rc<Self>) {
        if let Some(nm) = self.d_nm.upgrade() {
            nm.markForDeletion(self);
        }
    }

    /// Decrement ref counts of children
    pub(crate) fn decrRefCounts(&self) {
        for i in self.d_children.iter() {
            i.d_nv.dec();
        }
    }

    /// Returns true if the reference count is maximized.
    pub(crate) fn HasMaximizedReferenceCount(&self) -> bool {
        self.d_rc.get() == Self::MAX_RC
    }

    /// Indents the given stream a given amount of spaces.
    /// @param out the stream to indent
    /// @param indent the numer of spaces
    fn indent(out: &mut dyn ostream, indent: i32) {
        for _ in 0..indent {
            let _ = write!(out, " ");
        }
    }
}

/// RAII guard that increases the reference count if the reference count to
/// be > 0.  Otherwise, this does nothing. This does not just increment the
/// reference count to avoid maxing out the d_rc field. This is only for low
/// level functions.
pub struct RefCountGuard<'a> {
    d_nv: &'a NodeValue,
    d_increased: bool,
}

impl<'a> RefCountGuard<'a> {
    pub fn new(nv: &'a NodeValue) -> RefCountGuard<'a> {
        // inc() is not used because it will not be reentrant:
        // inc() invokes markRefCountMaxedOut(), which is not set up for this.
        let d_increased = nv.d_rc.get() == 0;
        if d_increased {
            nv.d_rc.set(1);
        }
        RefCountGuard {
            d_nv: nv,
            d_increased,
        }
    }
}

impl Drop for RefCountGuard<'_> {
    fn drop(&mut self) {
        // dec() is not used because it will not be reentrant:
        // dec() invokes markForDeletion(), which is not set up for this.
        if self.d_increased {
            self.d_nv.d_rc.set(self.d_nv.d_rc.get() - 1);
        }
    }
}

/// For hash_maps, hash_sets, etc.
pub struct NodeValuePoolHashFunction;

impl NodeValuePoolHashFunction {
    pub fn hash(nv: &NodeValue) -> usize {
        nv.poolHash()
    }
}

/// For hash_maps, hash_sets, etc.
pub struct NodeValueIDHashFunction;

impl NodeValueIDHashFunction {
    pub fn hash(nv: &NodeValue) -> usize {
        nv.getId() as usize
    }
}

/// An equality predicate that is applicable between pointers to fully
/// constructed NodeValues.
pub struct NodeValueIDEquality;

impl NodeValueIDEquality {
    pub fn eq(a: &NodeValue, b: &NodeValue) -> bool {
        a.getId() == b.getId()
    }
}

/// eikon: drops the children's `Rc`s without recursion. A child whose last
/// `Rc` is here would otherwise drop its own children recursively.
impl Drop for NodeValue {
    fn drop(&mut self) {
        let mut stack: Vec<Rc<NodeValue>> = Vec::new();
        for c in std::mem::take(&mut self.d_children).into_vec() {
            if Rc::strong_count(&c.d_nv) == 1 {
                stack.push(c.d_nv);
            }
        }
        while let Some(nv) = stack.pop() {
            if let Ok(mut nv) = Rc::try_unwrap(nv) {
                for c in std::mem::take(&mut nv.d_children).into_vec() {
                    if Rc::strong_count(&c.d_nv) == 1 {
                        stack.push(c.d_nv);
                    }
                }
            }
        }
    }
}

/// eikon: a short form for debugging, since printing goes through
/// printer/printer.
///
/// A node is written as its kind and id, followed by its children in
/// parentheses the first time it occurs; where it occurs again, only its
/// kind and id are written. The output so grows with the number of distinct
/// subterms, not with the size of the term as a tree, which is exponential
/// in its depth when subterms are shared. The traversal keeps its own stack,
/// so that a deep term does not overflow the call stack.
impl fmt::Debug for NodeValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut seen: HashSet<u64> = HashSet::new();
        // the nodes whose children are being written, each with the index
        // of the next child to write
        let mut stack: Vec<(&NodeValue, usize)> = Vec::new();
        let mut next: &NodeValue = self;
        loop {
            write!(f, "{}#{}", next.getKind().toString(), next.d_id)?;
            if !next.d_children.is_empty() && seen.insert(next.d_id) {
                f.write_str("(")?;
                stack.push((next, 0));
            }
            // find the next child to write, closing the nodes that are done
            loop {
                let Some((nv, i)) = stack.last_mut() else {
                    return Ok(());
                };
                let nv: &NodeValue = nv;
                if *i == nv.d_children.len() {
                    f.write_str(")")?;
                    stack.pop();
                    continue;
                }
                if *i > 0 {
                    f.write_str(" ")?;
                }
                next = &nv.d_children[*i].d_nv;
                *i += 1;
                break;
            }
        }
    }
}
