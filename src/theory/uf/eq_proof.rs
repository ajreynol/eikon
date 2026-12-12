//! Port of src/theory/uf/eq_proof.h, through the equality proof representation.
//!
//! Curried applications can have intermediate steps with null conclusions.
//! The conversion to CDProof and its expansion helpers wait for their port.

use std::rc::Rc;

use super::equality_engine_types::MergeReasonType;
use crate::Node;

/// Equality-engine reasoning in the rule vocabulary of MergeReasonType.
#[derive(Clone, Debug)]
pub struct EqProof {
    pub d_id: MergeReasonType,
    pub d_node: Node,
    pub d_children: Vec<Rc<EqProof>>,
}
