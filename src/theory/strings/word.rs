//! Port of src/theory/strings/word.{h,cpp}.
//!
//! Utility functions for words.
//!
//! Not yet ported: all but `mkEmptyWord`, which `utils::mkConcat` uses. The
//! rest serves the rewriter and the solver.

use crate::Unimplemented;
use crate::expr::node::Node;
use crate::expr::sequence::Sequence;
use crate::expr::type_node::TypeNode;
use crate::util::string::String;

// ------------------------------ for words (string or sequence constants)
pub struct Word;

impl Word {
    /// make empty constant of type tn
    pub fn mkEmptyWord(tn: &TypeNode) -> Node {
        if tn.isString() {
            let vec: Vec<u32> = Vec::new();
            return tn.getNodeManager().mkConst(&String::new(vec));
        } else if tn.isSequence() {
            let seq: Vec<Node> = Vec::new();
            return tn
                .getNodeManager()
                .mkConst(&Sequence::new(&tn.getSequenceElementType(), &seq));
        }
        Unimplemented!();
    }
}
