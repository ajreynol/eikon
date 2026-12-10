//! Port of src/theory/strings/word.{h,cpp}.
//!
//! Utility functions for words.
//!
//! Ported: mkEmptyWord and getLength. The other word utilities wait for
//! their users in the rewriter and solver.

use crate::Kind;
use crate::Unimplemented;
use crate::expr::node::{Node, TNode};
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

    pub fn getLength(x: &TNode) -> usize {
        match x.getKind() {
            Kind::CONST_STRING => x.getConst::<String>().size(),
            Kind::CONST_SEQUENCE => x.getConst::<Sequence>().size(),
            _ => Unimplemented!("Word::getLength on {:?}", x),
        }
    }
}
