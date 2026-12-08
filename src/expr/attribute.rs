//! Port of src/expr/attribute.{h,cpp}.
//!
//! Node attributes: the AttributeManager, which holds the tables of
//! attribute values, and the NodeManager's functions that get and set them.
//!
//! eikon: the tables are behind `RefCell`s, since the NodeManager that owns
//! them is shared. A value an operation removes from a table (an attribute
//! that is overwritten or deleted) is dropped only after the table is no
//! longer borrowed: dropping a `Node` can free zombies, which deletes their
//! attributes from the same tables.

use std::cell::{Cell, RefCell};
use std::rc::Rc;
use std::sync::atomic::AtomicU64;

use crate::expr::attribute_internals::{AttrHash, AttrHashBool, AttrKind, AttrValue};
use crate::expr::attribute_unique_id::*;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::node_value::NodeValue;
use crate::expr::type_node::TypeNode;
use crate::{AlwaysAssert, Assert, Unimplemented, Unreachable};

/// A container for the main attribute tables of the system.  There's a
/// one-to-one NodeManager : AttributeManager correspondence.
pub struct AttributeManager {
    /// Whether the AttributeManager is in the middle of garbage collection
    d_inGarbageCollection: Cell<bool>,

    /// Underlying hash table for boolean-valued attributes
    pub d_bools: RefCell<AttrHashBool>,
    /// Underlying hash table for integral-valued attributes
    pub d_ints: RefCell<AttrHash<u64>>,
    /// Underlying hash table for node-valued attributes
    pub d_tnodes: RefCell<AttrHash<TNode>>,
    /// Underlying hash table for node-valued attributes
    pub d_nodes: RefCell<AttrHash<Node>>,
    /// Underlying hash table for types attributes
    pub d_types: RefCell<AttrHash<TypeNode>>,
    /// Underlying hash table for string-valued attributes
    pub d_strings: RefCell<AttrHash<std::string::String>>,
}

pub type AttrIdVec = Vec<AttributeUniqueId>;

impl Default for AttributeManager {
    fn default() -> Self {
        AttributeManager::new()
    }
}

impl AttributeManager {
    /// Constructs an initially empty attribute manager.
    pub fn new() -> AttributeManager {
        AttributeManager {
            d_inGarbageCollection: Cell::new(false),
            d_bools: RefCell::default(),
            d_ints: RefCell::default(),
            d_tnodes: RefCell::default(),
            d_nodes: RefCell::default(),
            d_types: RefCell::default(),
            d_strings: RefCell::default(),
        }
    }

    /// Get a particular attribute on a particular node.
    ///
    /// @param nv the node about which to inquire
    /// @param attr the attribute kind to get
    ///
    /// @return the attribute value, if set, or a default-constructed
    /// AttrKind::value_type if not.
    pub fn getAttribute<A: AttrKind>(&self, nv: &NodeValue, _attr: A) -> A::value_type {
        A::value_type::find(self, (A::getId(), nv.getId())).unwrap_or_default()
    }

    /// Determine if a particular attribute exists for a particular node.
    ///
    /// @param nv the node about which to inquire
    /// @param attr the attribute kind to inquire about
    ///
    /// @return true if the given node has the given attribute
    pub fn hasAttribute<A: AttrKind>(&self, nv: &NodeValue, _attr: A) -> bool {
        // HasAttribute<AttrKind::has_default_value, AttrKind>::hasAttribute
        if A::value_type::has_default_value {
            return true;
        }
        A::value_type::find(self, (A::getId(), nv.getId())).is_some()
    }

    /// Determine if a particular attribute exists for a particular node,
    /// and get it if it does.
    ///
    /// @param nv the node about which to inquire
    /// @param attr the attribute kind to inquire about
    /// @param ret a pointer to a return value to retrieve the
    /// attribute value
    ///
    /// @return true if the given node has the given attribute
    pub fn getAttribute_ret<A: AttrKind>(
        &self,
        nv: &NodeValue,
        _attr: A,
        ret: &mut A::value_type,
    ) -> bool {
        // HasAttribute<AttrKind::has_default_value, AttrKind>::getAttribute
        match A::value_type::find(self, (A::getId(), nv.getId())) {
            None => {
                if A::value_type::has_default_value {
                    // AttrKind::default_value
                    *ret = A::value_type::default();
                    return true;
                }
                false
            }
            Some(v) => {
                *ret = v;
                true
            }
        }
    }

    /// Set a particular attribute on a particular node.
    ///
    /// @param nv the node for which to set the attribute
    /// @param attr the attribute kind to set
    /// @param value a pointer to a return value to retrieve the
    /// attribute value
    pub fn setAttribute<A: AttrKind>(&self, nv: &NodeValue, _attr: A, value: A::value_type) {
        A::value_type::set(self, (A::getId(), nv.getId()), value);
    }

    /// Remove all attributes associated to the given node.
    ///
    /// @param nv the node from which to delete attributes
    pub fn deleteAllAttributes(&self, nv: &NodeValue) {
        Assert!(!self.inGarbageCollection());
        let id = nv.getId();
        self.d_bools.borrow_mut().erase(id);
        let ints = self.d_ints.borrow_mut().eraseBy(id);
        let tnodes = self.d_tnodes.borrow_mut().eraseBy(id);
        let nodes = self.d_nodes.borrow_mut().eraseBy(id);
        let types = self.d_types.borrow_mut().eraseBy(id);
        let strings = self.d_strings.borrow_mut().eraseBy(id);
        // eikon: the values are dropped once the tables are no longer
        // borrowed, in the order cvc5 deletes them.
        drop(ints);
        drop(tnodes);
        drop(nodes);
        drop(types);
        drop(strings);
    }

    /// Remove all attributes from the tables.
    ///
    /// eikon: `deleteAllAttributes()`, the overload without a node.
    pub fn deleteAllAttributes_all(&self) {
        self.d_bools.borrow_mut().clear();
        self.deleteAllFromTable(&self.d_ints);
        self.deleteAllFromTable(&self.d_tnodes);
        self.deleteAllFromTable(&self.d_nodes);
        self.deleteAllFromTable(&self.d_types);
        self.deleteAllFromTable(&self.d_strings);
    }

    /// Returns true if a table is currently being deleted.
    pub fn inGarbageCollection(&self) -> bool {
        self.d_inGarbageCollection.get()
    }

    /// Determines the AttrTableId of an attribute.
    ///
    /// @param attr the attribute
    /// @return the id of the attribute table.
    pub fn getAttributeId<A: AttrKind>(_attr: A) -> AttributeUniqueId {
        let tableId = A::value_type::tableId;
        AttributeUniqueId::new(tableId, A::getId())
    }

    /// Remove all attributes from the table calling the cleanup function
    /// if one is defined.
    fn deleteAllFromTable<T>(&self, table: &RefCell<AttrHash<T>>) {
        Assert!(!self.d_inGarbageCollection.get());
        self.d_inGarbageCollection.set(true);
        let old = table.borrow_mut().clear();
        drop(old);
        self.d_inGarbageCollection.set(false);
        Assert!(!self.d_inGarbageCollection.get());
    }

    /// Remove the attributes of the given ids from the table.
    fn deleteAttributesFromTable<T>(&self, table: &RefCell<AttrHash<T>>, ids: &[u64]) {
        self.d_inGarbageCollection.set(true);
        let erased = table.borrow_mut().eraseIds(ids);
        drop(erased);
        self.d_inGarbageCollection.set(false);
        // eikon: cvc5 then rebuilds a table that shrank by a factor of 8
        // (reconstructTable), to free its memory; a HashMap needs no help.
    }

    /// Deletes all of the attributes in the given list.
    pub fn deleteAttributes(&self, atids: &AttrIdVec) {
        let mut perTableIds: std::collections::BTreeMap<u32, Vec<u64>> =
            std::collections::BTreeMap::new();

        for pair in atids {
            let inTable = perTableIds.entry(pair.getTableId().0).or_default();
            inTable.push(pair.getWithinTypeId());
        }
        for (first, ids) in perTableIds.iter_mut() {
            Assert!(*first <= LastAttrTable.0);
            let tableId = AttrTableId(*first);
            ids.sort();
            match tableId {
                AttrTableBool => {
                    Unimplemented!("delete attributes is unimplemented for bools")
                }
                AttrTableUInt64 => self.deleteAttributesFromTable(&self.d_ints, ids),
                AttrTableTNode => self.deleteAttributesFromTable(&self.d_tnodes, ids),
                AttrTableNode => self.deleteAttributesFromTable(&self.d_nodes, ids),
                AttrTableTypeNode => self.deleteAttributesFromTable(&self.d_types, ids),
                AttrTableString => self.deleteAttributesFromTable(&self.d_strings, ids),
                AttrTableCDBool | AttrTableCDUInt64 | AttrTableCDTNode | AttrTableCDNode
                | AttrTableCDString | AttrTableCDPointer => Unimplemented!(
                    "CDAttributes cannot be deleted. Contact Tim/Morgan if this behavior is \
                     desired."
                ),
                _ => Unreachable!(),
            }
        }
    }

    /// `debugHook()`: an empty function for the purpose of debugging the
    /// AttributeManager without recompiling all of cvc5.
    pub fn debugHook(&self, _debugFlag: i32) {}
}

// The tables of each value type (getTable<T> and
// KindValueToTableValueMapping<T> in cvc5).

static s_lastBoolId: AtomicU64 = AtomicU64::new(0);
static s_lastUInt64Id: AtomicU64 = AtomicU64::new(0);
static s_lastTNodeId: AtomicU64 = AtomicU64::new(0);
static s_lastNodeId: AtomicU64 = AtomicU64::new(0);
static s_lastTypeNodeId: AtomicU64 = AtomicU64::new(0);
static s_lastStringId: AtomicU64 = AtomicU64::new(0);

impl AttrValue for bool {
    const tableId: AttrTableId = AttrTableBool;
    const has_default_value: bool = true;

    fn lastAttributeId() -> &'static AtomicU64 {
        &s_lastBoolId
    }

    fn registerAttribute() -> u64 {
        let id = crate::expr::attribute_internals::LastAttributeId::getNextId(&s_lastBoolId);
        AlwaysAssert!(
            id <= 63,
            "Too many boolean node attributes registered during initialization !"
        );
        id
    }

    fn find(am: &AttributeManager, k: (u64, u64)) -> Option<bool> {
        am.d_bools.borrow().find(k)
    }

    fn set(am: &AttributeManager, k: (u64, u64), value: bool) {
        am.d_bools.borrow_mut().set(k, value);
    }
}

/// The unsigned integer types, which share one table of `uint64_t`.
macro_rules! unsigned_attr_value {
    ($($t:ty),*) => {$(
        impl AttrValue for $t {
            const tableId: AttrTableId = AttrTableUInt64;

            fn lastAttributeId() -> &'static AtomicU64 {
                &s_lastUInt64Id
            }

            fn find(am: &AttributeManager, k: (u64, u64)) -> Option<$t> {
                am.d_ints.borrow().find(k).map(|v| *v as $t)
            }

            fn set(am: &AttributeManager, k: (u64, u64), value: $t) {
                am.d_ints.borrow_mut().set(k, value as u64);
            }
        }
    )*};
}

unsigned_attr_value!(u64, u32, usize);

/// The node-like types, whose old values are dropped after the table is
/// released.
macro_rules! node_attr_value {
    ($t:ty, $table:ident, $last:ident, $id:ident) => {
        impl AttrValue for $t {
            const tableId: AttrTableId = $id;

            fn lastAttributeId() -> &'static AtomicU64 {
                &$last
            }

            fn find(am: &AttributeManager, k: (u64, u64)) -> Option<$t> {
                am.$table.borrow().find(k).cloned()
            }

            fn set(am: &AttributeManager, k: (u64, u64), value: $t) {
                let old = am.$table.borrow_mut().set(k, value);
                drop(old);
            }
        }
    };
}

node_attr_value!(TNode, d_tnodes, s_lastTNodeId, AttrTableTNode);
node_attr_value!(Node, d_nodes, s_lastNodeId, AttrTableNode);
node_attr_value!(TypeNode, d_types, s_lastTypeNodeId, AttrTableTypeNode);
node_attr_value!(
    std::string::String,
    d_strings,
    s_lastStringId,
    AttrTableString
);

/// eikon: what NodeManager's attribute functions take, as cvc5 overloads
/// them on `NodeValue*`, `TNode` and `TypeNode`.
pub trait AttrNodeArg {
    fn attrNodeValue(&self) -> &NodeValue;
}

impl AttrNodeArg for NodeValue {
    fn attrNodeValue(&self) -> &NodeValue {
        self
    }
}

impl AttrNodeArg for Rc<NodeValue> {
    fn attrNodeValue(&self) -> &NodeValue {
        self
    }
}

impl AttrNodeArg for TNode {
    fn attrNodeValue(&self) -> &NodeValue {
        &self.d_nv
    }
}

impl AttrNodeArg for Node {
    fn attrNodeValue(&self) -> &NodeValue {
        &self.d_nv
    }
}

impl AttrNodeArg for TypeNode {
    fn attrNodeValue(&self) -> &NodeValue {
        &self.d_nv
    }
}

impl NodeManager {
    /// Retrieve an attribute for a node.
    ///
    /// @param nv the node value
    /// @param attr an instance of the attribute kind to retrieve.
    /// @returns the attribute, if set, or a default-constructed
    /// <code>AttrKind::value_type</code> if not.
    pub fn getAttribute<N: AttrNodeArg + ?Sized, A: AttrKind>(
        &self,
        n: &N,
        attr: A,
    ) -> A::value_type {
        self.d_attrManager.getAttribute(n.attrNodeValue(), attr)
    }

    /// Check whether an attribute is set for a node.
    ///
    /// @param nv the node value
    /// @param attr an instance of the attribute kind to check
    /// @returns <code>true</code> iff <code>attr</code> is set for
    /// <code>nv</code>.
    pub fn hasAttribute<N: AttrNodeArg + ?Sized, A: AttrKind>(&self, n: &N, attr: A) -> bool {
        self.d_attrManager.hasAttribute(n.attrNodeValue(), attr)
    }

    /// Check whether an attribute is set for a node, and, if so,
    /// retrieve it.
    ///
    /// @param nv the node value
    /// @param attr an instance of the attribute kind to check
    /// @param value a reference to an object of the attribute's value type.
    /// <code>value</code> will be set to the value of the attribute, if it is
    /// set for <code>nv</code>; otherwise, it will be set to the default
    /// value of the attribute.
    /// @returns <code>true</code> iff <code>attr</code> is set for
    /// <code>nv</code>.
    pub fn getAttribute_ret<N: AttrNodeArg + ?Sized, A: AttrKind>(
        &self,
        n: &N,
        attr: A,
        value: &mut A::value_type,
    ) -> bool {
        self.d_attrManager
            .getAttribute_ret(n.attrNodeValue(), attr, value)
    }

    /// Set an attribute for a node.  If the node doesn't have the
    /// attribute, this function assigns one.  If the node has one, this
    /// overwrites it.
    ///
    /// @param nv the node value
    /// @param attr an instance of the attribute kind to set
    /// @param value the value of <code>attr</code> for <code>nv</code>
    pub fn setAttribute<N: AttrNodeArg + ?Sized, A: AttrKind>(
        &self,
        n: &N,
        attr: A,
        value: A::value_type,
    ) {
        self.d_attrManager
            .setAttribute(n.attrNodeValue(), attr, value);
    }
}
