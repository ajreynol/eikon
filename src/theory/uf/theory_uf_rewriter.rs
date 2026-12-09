//! Port of src/theory/uf/theory_uf_rewriter.{h,cpp}.
//!
//! Theory UF rewriter
//!
//! Ported: the static conversions between `HO_APPLY` and `APPLY_UF`, which
//! the printer uses (`getHoApplyForApplyUf`).
//!
//! Not yet ported: the rest of `TheoryUfRewriter`, a `TheoryRewriter`, which
//! waits for the rewriter; until then the class has no members but these
//! conversions.

use crate::Assert;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};

pub struct TheoryUfRewriter;

impl TheoryUfRewriter {
    // conversion between HO_APPLY AND APPLY_UF
    /// converts an APPLY_UF to a curried HO_APPLY e.g.
    /// (f a b) becomes (@ (@ f a) b).
    pub fn getHoApplyForApplyUf(n: &TNode) -> Node {
        Assert!(n.getKind() == Kind::APPLY_UF);
        let mut curr = n.getOperator();
        for i in 0..n.getNumChildren() {
            curr = n.getNodeManager().mkNode(Kind::HO_APPLY, (&curr, &n[i]));
        }
        curr
    }

    /// Converts a curried HO_APPLY into an APPLY_UF e.g.
    /// (@ (@ f a) b) becomes (f a b).
    /// Returns null if f cannot be used as an operator for APPLY_UF (see
    /// canUseAsApplyUfOperator).
    pub fn getApplyUfForHoApply(n: &TNode) -> Node {
        let mut children: Vec<TNode> = Vec::new();
        let curr = Self::decomposeHoApply(n, &mut children, Some(true));
        // if operator is standard
        if Self::canUseAsApplyUfOperator(&curr) {
            return n.getNodeManager().mkNode(Kind::APPLY_UF, &children);
        }
        // cannot construct APPLY_UF if operator is partially applied or is
        // not standard
        Node::null()
    }

    /// Given a curried HO_APPLY term n, this method adds its arguments into
    /// args and returns its operator. If the argument opInArgs is true, then
    /// we add its operator to args.
    pub fn decomposeHoApply(n: &TNode, args: &mut Vec<TNode>, opInArgs: Option<bool>) -> Node {
        let opInArgs = opInArgs.unwrap_or(false);
        let mut curr = n.clone();
        while curr.getKind() == Kind::HO_APPLY {
            args.push(curr[1].clone());
            curr = curr[0].clone();
        }
        if opInArgs {
            args.push(curr.clone());
        }
        args.reverse();
        Node::from(curr)
    }

    /// returns true if this node can be used as an operator of an APPLY_UF
    /// node. In higher-order logic, terms can have function types and not
    /// just variables. Currently, we want only free variables to be used as
    /// operators of APPLY_UF nodes. This is motivated by E-matching,
    /// ite-lifting among other things.  For example: f: Int -> Int, g : Int
    /// -> Int forall x : ( Int -> Int ), y : Int. (x y) = (f 0) Then, f and g
    /// can be used as APPLY_UF operators, but (ite C f g), (lambda x1. (f
    /// x1)) as well as the variable x above are not.
    pub fn canUseAsApplyUfOperator(n: &TNode) -> bool {
        n.isVar()
    }
}
