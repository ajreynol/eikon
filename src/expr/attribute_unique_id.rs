//! Port of src/expr/attribute_unique_id.h.

// ATTRIBUTE IDs ============================================================

/// A unique id for each attribute table.
///
/// eikon: a plain C++ enum that cvc5 also uses as an integer, so a newtype
/// over it (docs/porting.md, "Conventions").
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct AttrTableId(pub u32);

pub const AttrTableBool: AttrTableId = AttrTableId(0);
pub const AttrTableUInt64: AttrTableId = AttrTableId(1);
pub const AttrTableTNode: AttrTableId = AttrTableId(2);
pub const AttrTableNode: AttrTableId = AttrTableId(3);
pub const AttrTableTypeNode: AttrTableId = AttrTableId(4);
pub const AttrTableString: AttrTableId = AttrTableId(5);
pub const AttrTableCDBool: AttrTableId = AttrTableId(6);
pub const AttrTableCDUInt64: AttrTableId = AttrTableId(7);
pub const AttrTableCDTNode: AttrTableId = AttrTableId(8);
pub const AttrTableCDNode: AttrTableId = AttrTableId(9);
pub const AttrTableCDString: AttrTableId = AttrTableId(10);
pub const AttrTableCDPointer: AttrTableId = AttrTableId(11);
/// not a table; for sizing table arrays, etc.
pub const LastAttrTable: AttrTableId = AttrTableId(12);

/// This uniquely identifies attributes across tables.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct AttributeUniqueId {
    d_tableId: AttrTableId,
    d_withinTypeId: u64,
}

impl Default for AttributeUniqueId {
    fn default() -> AttributeUniqueId {
        AttributeUniqueId {
            d_tableId: LastAttrTable,
            d_withinTypeId: 0,
        }
    }
}

impl AttributeUniqueId {
    pub fn new(tableId: AttrTableId, within: u64) -> AttributeUniqueId {
        AttributeUniqueId {
            d_tableId: tableId,
            d_withinTypeId: within,
        }
    }

    pub fn getTableId(&self) -> AttrTableId {
        self.d_tableId
    }

    pub fn getWithinTypeId(&self) -> u64 {
        self.d_withinTypeId
    }
} /* cvc5::internal::expr::attr::AttributeUniqueId */
