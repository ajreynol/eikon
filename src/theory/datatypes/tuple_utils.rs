//! Port of src/theory/datatypes/tuple_utils.{h,cpp}: the functions that the
//! datatypes type rules and rewriter use.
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
//! `nthElementOfTuple`, `getTupleElements` (both),
//! `sameProjection`, `constructTupleFromElements`, `concatTuples` and
//! `reverseTuple`, which the sets theory and the
//! parser use.

use crate::Kind;
use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;

pub struct TupleUtils;

impl TupleUtils {
    /// Construct the tuple whose fields select the given indices, in order.
    pub fn getTupleProjection(indices: &[u32], tuple: &Node) -> Node {
        let tupleTypes = tuple.getType(None).getTupleTypes();
        let mut types = Vec::new();
        let mut elements = Vec::new();
        for &index in indices {
            types.push(tupleTypes[index as usize].clone());
        }
        let nm = tuple.getNodeManager();
        let projectType = nm.mkTupleType(&types);
        let dt = projectType.getDType();
        elements.push(dt.index(0).getConstructor());
        let tupleDType = tuple.getType(None).getDType();
        let constructor = tupleDType.index(0);
        for &index in indices {
            let selector = constructor.index(index as usize).getSelector();
            let element = nm.mkNode(Kind::APPLY_SELECTOR, (&selector, tuple));
            elements.push(element);
        }
        nm.mkNode(Kind::APPLY_CONSTRUCTOR, &elements)
    }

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
