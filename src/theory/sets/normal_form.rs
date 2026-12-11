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

use std::collections::BTreeSet;

use crate::Assert;
use crate::expr::emptyset::EmptySet;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_builder::NodeBuilderArg;
use crate::expr::node_manager::NodeManager;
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

    /// Extract the elements of an empty set, singleton, or canonical union.
    pub fn getElementsFromNormalConstant(n: &TNode) -> BTreeSet<Node> {
        Assert!(n.isConst());
        let mut n = n.clone();
        let mut ret = BTreeSet::new();
        if n.getKind() == Kind::SET_EMPTY {
            return ret;
        }
        while n.getKind() == Kind::SET_UNION {
            Assert!(n[0].getKind() == Kind::SET_SINGLETON);
            ret.insert(Node::from(&n[0][0]));
            n = n[1].clone();
        }
        Assert!(n.getKind() == Kind::SET_SINGLETON);
        ret.insert(Node::from(&n[0]));
        ret
    }

    pub fn mkBop(k: Kind, els: &[Node], tn: &TypeNode, index: Option<u32>) -> Node {
        let index = index.unwrap_or(0);
        if index as usize >= els.len() {
            tn.getNodeManager().mkConst(&EmptySet::new(tn))
        } else if index as usize == els.len() - 1 {
            els[index as usize].clone()
        } else {
            let rest = Self::mkBop(k, els, tn, Some(index + 1));
            tn.getNodeManager().mkNode(k, (&els[index as usize], &rest))
        }
    }

    /// Build the characteristic set of size card using successive choices
    /// from n with the elements chosen so far removed.
    pub fn getCharacteristicSet(nm: &NodeManager, n: &Node, card: usize) -> Node {
        if card == 0 {
            return nm.mkConst(&EmptySet::new(&n.getType(None)));
        }
        let mut nsr = Node::null();
        for _ in 0..card {
            let stgt = if nsr.isNull() {
                n.clone()
            } else {
                nm.mkNode(Kind::SET_MINUS, (n, &nsr))
            };
            let choice_i = nm.mkNode(Kind::SET_CHOOSE, &stgt);
            let sChoiceI = nm.mkNode(Kind::SET_SINGLETON, &choice_i);
            if nsr.isNull() {
                nsr = sChoiceI;
            } else {
                nsr = nm.mkNode(Kind::SET_UNION, (&nsr, &sChoiceI));
            }
        }
        nsr
    }
}
