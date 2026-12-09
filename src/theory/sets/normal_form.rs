//! Port of src/theory/sets/normal_form.h.
//!
//! Normal form for set constants.
//!
//! eikon: Trace output (`Trace("sets-checknormal")`, `Trace("sets-isconst")`)
//! is not ported, nor `checkNormalConstant`'s `orig`, which only the trace
//! prints.
//!
//! `elementsToSet`, a template over `NodeTemplate<ref_count>`, is generic
//! over the element, a `Node` or a `TNode`; `std::set` is a `BTreeSet`,
//! which orders nodes as `std::set` does, by `operator<`.
//!
//! Not yet ported: `getElementsFromNormalConstant`, `mkBop` and
//! `getCharacteristicSet`, which the sets rewriter and solver use.

use std::collections::BTreeSet;

use crate::expr::emptyset::EmptySet;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_builder::NodeBuilderArg;
use crate::expr::type_node::TypeNode;

pub struct NormalForm;

impl NormalForm {
    /// Constructs a set of the form:
    ///   (union (singleton c1) ... (union (singleton c_{n-1}) (singleton c_n))))
    /// from the set { c1 ... cn }, also handles empty set case, which is why
    /// setType is passed to this method.
    pub fn elementsToSet<N>(elements: &BTreeSet<N>, setType: &TypeNode) -> Node
    where
        for<'a> &'a N: NodeBuilderArg,
    {
        let nm = setType.getNodeManager();
        if elements.is_empty() {
            nm.mkConst(&EmptySet::new(setType))
        } else {
            let mut it = elements.iter();
            let mut cur: Node = nm.mkNode(Kind::SET_SINGLETON, it.next().unwrap());
            for e in it {
                let singleton: Node = nm.mkNode(Kind::SET_SINGLETON, e);
                cur = nm.mkNode(Kind::SET_UNION, (&singleton, &cur));
            }
            cur
        }
    }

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
