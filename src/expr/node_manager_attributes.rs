//! Port of src/expr/node_manager_attributes.h.
//!
//! Attributes the NodeManager uses.

use crate::attribute;
use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;

pub mod attr {
    // Attribute IDs ============================================================

    /// The tag of the attribute for a node's name.
    pub struct VarNameTag;
    /// The tag of the attribute for the arity of a sort constructor.
    pub struct SortArityTag;
    /// The tag of the attribute for a node's type.
    pub struct TypeTag;
    /// The tag of the attribute for whether a node's type was checked.
    pub struct TypeCheckedTag;
    /// The tag of the attribute for unresolved datatypes.
    pub struct UnresolvedDatatypeTag;
    /// The tag of the attribute for the datatype of a tuple type.
    pub struct TupleDatatypeTag;
    /// The tag of the attribute for the datatype of a nullable type.
    pub struct NullableDatatypeTag;
    /// The tag of the attribute for the index of a datatype.
    pub struct DatatypeIndexTag;
    /// The tag of the attribute for the index of an oracle.
    pub struct OracleIndexTag;
}

attribute!(pub VarNameAttr = Attribute<attr::VarNameTag, std::string::String>);
attribute!(pub SortArityAttr = Attribute<attr::SortArityTag, u64>);

attribute!(
    /// Attribute for the type of a node.
    pub TypeAttr = Attribute<attr::TypeTag, TypeNode>
);
attribute!(
    /// Attribute for whether the type of a node has been checked.
    pub TypeCheckedAttr = Attribute<attr::TypeCheckedTag, bool>
);

attribute!(
    /// Attribute true for datatype types that are replaced by
    /// datatype types.
    pub UnresolvedDatatypeAttr = Attribute<attr::UnresolvedDatatypeTag, bool>
);

attribute!(
    /// The datatype of a tuple type.
    pub TupleDatatypeAttr = Attribute<attr::TupleDatatypeTag, TypeNode>
);

attribute!(
    /// The datatype of a nullable type.
    pub NullableDatatypeAttr = Attribute<attr::NullableDatatypeTag, TypeNode>
);

attribute!(
    /// Attribute for the index of a datatype.
    pub DatatypeIndexAttr = Attribute<attr::DatatypeIndexTag, u64>
);

attribute!(
    /// Attribute for the index of an oracle.
    pub OracleIndexAttr = Attribute<attr::OracleIndexTag, u64>
);

#[allow(unused_imports)]
use Node as _;
