//! Port of src/proof/annotation_id.{h,cpp}: annotation identifiers as nodes.
//!
//! eikon: `getAnnotationId` returns the identifier or `None`, and declines
//! an integer that names no identifier, as `getMethodId` does
//! (docs/porting.md).

use crate::proof::proof_rule_checker::ProofRuleChecker;
use crate::{AnnotationId, Node, NodeManager, Rational, TNode};

/// Make a node from an annotation identifier.
pub fn mkAnnotationId(nm: &NodeManager, id: AnnotationId) -> Node {
    nm.mkConstInt(&Rational::from(id as u32))
}

/// Get an annotation identifier from a node, return `None` if we fail.
pub fn getAnnotationId(n: &TNode) -> Option<AnnotationId> {
    let mut index = 0;
    if !<dyn ProofRuleChecker>::getUInt32(n, &mut index) {
        return None;
    }
    [AnnotationId::NONE, AnnotationId::THEORY_LEMMA]
        .get(index as usize)
        .copied()
}
