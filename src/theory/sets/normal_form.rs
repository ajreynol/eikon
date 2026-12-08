//! Port of src/theory/sets/normal_form.h.
//!
//! Normal form for set constants.
//!
//! eikon: Trace output (`Trace("sets-checknormal")`, `Trace("sets-isconst")`)
//! is not ported, nor `checkNormalConstant`'s `orig`, which only the trace
//! prints.
//!
//! Not yet ported: `elementsToSet`, `getElementsFromNormalConstant`, `mkBop`
//! and `getCharacteristicSet`, which the sets rewriter, solver and type
//! enumerator use.

use crate::expr::kind::Kind;
use crate::expr::node::TNode;

pub struct NormalForm;

impl NormalForm {
    /// Returns true if n is considered to be a (canonical) constant set value.
    /// A canonical set value is one whose AST is:
    ///   (union (singleton c1) ... (union (singleton c_{n-1}) (singleton c_n))))
    /// where c1 ... cn are constants and the node identifier of these constants
    /// are such that:
    ///   c1 > ... > cn.
    /// Also handles the corner cases of empty set and singleton set.
    pub fn checkNormalConstant(n: &TNode) -> bool {
        let mut n = n.clone();
        if n.getKind() == Kind::SET_EMPTY {
            return true;
        } else if n.getKind() == Kind::SET_SINGLETON {
            return n[0].isConst();
        } else if n.getKind() == Kind::SET_UNION {
            // assuming (union {SmallestNodeID} ... (union {BiggerNodeId} ...

            let mut prvs = TNode::null();
            // check intermediate nodes
            while n.getKind() == Kind::SET_UNION {
                if n[0].getKind() != Kind::SET_SINGLETON || !n[0][0].isConst() {
                    // not a constant
                    return false;
                }
                if !prvs.isNull() && n[0][0] >= prvs {
                    return false;
                }
                prvs = n[0][0].clone();
                n = n[1].clone();
            }

            // check SmallestNodeID is smallest
            if n.getKind() != Kind::SET_SINGLETON || !n[0].isConst() {
                return false;
            }
            // compare last ID
            if n[0] < prvs {
                return true;
            }
        }
        false
    }
}
