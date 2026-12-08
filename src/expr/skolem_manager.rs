//! Port of src/expr/skolem_manager.{h,cpp}.
//!
//! Utility for constructing and maintaining skolems.
//!
//! Not yet ported: everything but the constructor, `mkDummySkolem` and
//! `mkSkolemNode` (skolem functions, purification, original forms, ...),
//! which wait for expr/skolem_id and the type checker.

use std::cell::Cell;
use std::rc::Weak;

use crate::expr::internal_skolem_id::SkolemFlags;
use crate::expr::kind::Kind;
use crate::expr::node::Node;
use crate::expr::node_builder::NodeBuilder;
use crate::expr::node_manager::NodeManager;
use crate::expr::node_manager_attributes::{TypeAttr, TypeCheckedAttr, VarNameAttr};
use crate::expr::type_node::TypeNode;

/// A manager for skolems that can be used in proofs.
pub struct SkolemManager {
    /// Pointer to the node manager
    ///
    /// eikon: a `Weak`, since the NodeManager owns this SkolemManager.
    d_nm: Weak<NodeManager>,
    /// Count of the number of skolems created.
    d_skolemCounter: Cell<usize>,
}

impl SkolemManager {
    pub fn new(nm: Weak<NodeManager>) -> SkolemManager {
        SkolemManager {
            d_nm: nm,
            d_skolemCounter: Cell::new(0),
        }
    }

    /// Create a skolem constant with the given name, type, and comment. This
    /// should only be used if the definition of the skolem does not matter.
    /// The definition of a skolem matters e.g. when the skolem is used in a
    /// proof.
    ///
    /// @param prefix the name of the new skolem variable is the prefix
    /// appended with a unique ID.  This way a family of skolem variables
    /// can be made with unique identifiers, used in dump, tracing, and
    /// debugging output.  Use SKOLEM_EXACT_NAME flag if you don't want
    /// a unique ID appended and use prefix as the name.
    /// @param type the type of the skolem variable to create
    /// @param flags an optional mask of bits from SkolemFlags to control
    /// skolem behavior
    pub fn mkDummySkolem(
        &self,
        prefix: &str,
        r#type: &TypeNode,
        flags: Option<SkolemFlags>,
    ) -> Node {
        let flags = flags.unwrap_or(SkolemFlags::SKOLEM_DEFAULT);
        self.mkSkolemNode(Kind::DUMMY_SKOLEM, prefix, r#type, flags)
    }

    /// Create a skolem constant with the given name, type, and comment.
    ///
    /// This method is intentionally private. To create skolems, one should
    /// call a public method from SkolemManager for allocating a skolem in a
    /// proper way, or otherwise use SkolemManager::mkDummySkolem.
    fn mkSkolemNode(&self, k: Kind, prefix: &str, r#type: &TypeNode, flags: SkolemFlags) -> Node {
        let nm = self
            .d_nm
            .upgrade()
            .expect("the NodeManager is being destroyed");
        let n: Node = NodeBuilder::new(&nm, Some(k)).into();
        if (flags & SkolemFlags::SKOLEM_EXACT_NAME) == SkolemFlags::SKOLEM_EXACT_NAME {
            n.setAttribute(VarNameAttr, prefix.to_string());
        } else {
            let counter = self.d_skolemCounter.get() + 1;
            self.d_skolemCounter.set(counter);
            let name = format!("{}_{}", prefix, counter);
            n.setAttribute(VarNameAttr, name);
        }
        n.setAttribute(TypeAttr, r#type.clone());
        n.setAttribute(TypeCheckedAttr, true);
        n
    }
}
