//! Port of src/theory/datatypes/tuple_utils.{h,cpp}: the function that the
//! datatypes type rules use.
//!
//! Utility functions for data types.
//!
//! eikon: `getTupleProjectionType` takes its arguments by reference and the
//! `Rc`s of the tuple's DType and constructor where cvc5 copies them
//! (`DType dType = tupleType.getDType();`); the copies only count references
//! to nodes that the originals keep, so no node is made or freed
//! differently.
//!
//! Not yet ported: `checkTypeIndices`, `concatTupleTypes`,
//! `nthElementOfTuple`, `getTupleProjection`, `getTupleElements` (both),
//! `sameProjection`, `constructTupleFromElements`, `concatTuples` and
//! `reverseTuple`, which the datatypes rewriter, the sets theory and the
//! parser use.

use crate::expr::type_node::TypeNode;

pub struct TupleUtils;

impl TupleUtils {
    /// @param indices a list of indices for projected elements
    /// @param tupleType the type of the original tuple
    /// @return the type of the projected tuple
    pub fn getTupleProjectionType(indices: &[u32], tupleType: &TypeNode) -> TypeNode {
        let mut types: Vec<TypeNode> = Vec::new();
        let dType = tupleType.getDType();
        let constructor = dType.index(0);
        for &index in indices {
            types.push(constructor.getArgType(index as usize));
        }
        let nm = tupleType.getNodeManager();
        nm.mkTupleType(&types)
    }
}
