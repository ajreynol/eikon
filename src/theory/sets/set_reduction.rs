//! Port of src/theory/sets/set_reduction.{h,cpp}.
//!
//! Only `mkChooseMemberAxiom` is ported: the other methods reduce the
//! operators that safe mode excludes (`set.fold`, `rel.aggr` and
//! `rel.project`), which TheorySets::ppRewrite reduces only when they are
//! there (docs/porting.md, "Safe mode decides the scope"). cvc5's class has
//! only static methods, so eikon's is a unit struct.

use crate::expr::emptyset::EmptySet;
use crate::expr::node::Node;
use crate::{Assert, Kind};

pub struct SetReduction;

impl SetReduction {
    /// @param n a term of the form (set.choose A) where A has type (Set E)
    /// @return the axiom for n:
    ///   (or (= A (as set.empty (Set E))) (set.member (set.choose A) A))
    pub fn mkChooseMemberAxiom(n: &Node) -> Node {
        Assert!(n.getKind() == Kind::SET_CHOOSE);
        let nm = n.getNodeManager();
        let a = Node::from(&n[0]);
        let isEmpty = a.eqNode(&nm.mkConst(&EmptySet::new(&a.getType(None))));
        let member = nm.mkNode(Kind::SET_MEMBER, (n, &a));
        nm.mkNode(Kind::OR, (&isEmpty, &member))
    }
}
