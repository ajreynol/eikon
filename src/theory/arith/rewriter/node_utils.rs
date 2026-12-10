//! Port of src/theory/arith/rewriter/node_utils.{h,cpp}.
//!
//! Arithmetic node construction. STAR_CONTAINS and irrational algebraic
//! nodes (isRAN/getRAN and their branches) are excluded in the safe build.
//! Algebraic-number payloads remain rational wrappers; their intermediate
//! constant construction is retained. Tracing is omitted.

use super::ordering::LeafNodeComparator;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::{Assert, Integer, Kind, Rational, RealAlgebraicNumber, Unreachable};
use std::borrow::Borrow;
use std::cmp::Ordering;

pub fn isAtom(n: &TNode) -> bool {
    match n.getKind() {
        Kind::LT
        | Kind::LEQ
        | Kind::EQUAL
        | Kind::GEQ
        | Kind::GT
        | Kind::IS_INTEGER
        | Kind::DIVISIBLE => true,
        Kind::DISTINCT => Unreachable!(),
        _ => false,
    }
}

/// The iterable template; the returned TNode does not own a node reference.
pub fn getZeroChild<'a, N: Borrow<TNode> + 'a>(
    parent: impl IntoIterator<Item = &'a N>,
) -> Option<TNode> {
    for node in parent {
        let node = node.borrow();
        if node.isConst() && node.getConst::<Rational>().isZero() {
            return Some(node.clone());
        }
    }
    None
}

/// Static dispatch for cvc5's constant-construction overloads.
pub trait MkConst {
    fn mkConst(nm: &NodeManager, value: &Self) -> Node;
}

pub fn mkConst<T: MkConst>(nm: &NodeManager, value: &T) -> Node {
    T::mkConst(nm, value)
}

impl MkConst for bool {
    fn mkConst(nm: &NodeManager, value: &Self) -> Node {
        nm.mkConst(value)
    }
}
impl MkConst for Integer {
    fn mkConst(nm: &NodeManager, value: &Self) -> Node {
        nm.mkConstInt(&Rational::from(value))
    }
}
impl MkConst for RealAlgebraicNumber {
    fn mkConst(nm: &NodeManager, value: &Self) -> Node {
        nm.mkRealAlgebraicNumber(value)
    }
}
// C++ converts Rational implicitly to the RealAlgebraicNumber overload.
impl MkConst for Rational {
    fn mkConst(nm: &NodeManager, value: &Self) -> Node {
        mkConst(nm, &RealAlgebraicNumber::from(value))
    }
}

pub fn mkNonlinearMult(nm: &NodeManager, factors: &[Node]) -> Node {
    match factors.len() {
        0 => nm.mkConstInt(&Rational::from(1)),
        1 => factors[0].clone(),
        _ => nm.mkNode(Kind::NONLINEAR_MULT, factors),
    }
}

// Overloads on the first parameter's type are methods, as in docs/porting.md.
impl Rational {
    pub fn mkMultTerm(&self, monomial: &TNode) -> Node {
        let nm = monomial.getNodeManager();
        if monomial.isConst() {
            return mkConst(&nm, &(self * &*monomial.getConst::<Rational>()));
        }
        if self.isOne() {
            return Node::from(monomial);
        }
        nm.mkNode(Kind::MULT, (mkConst(&nm, self), monomial))
    }
}

impl RealAlgebraicNumber {
    pub fn mkMultTerm(&self, monomial: &TNode) -> Node {
        let nm = monomial.getNodeManager();
        let mterm = mkConst(&nm, self);
        // Always constant without libpoly, but it must still be constructed.
        mterm.getConst::<Rational>().mkMultTerm(monomial)
    }
}

impl NodeManager {
    pub fn mkMultTerm(&self, multiplicity: &RealAlgebraicNumber, mut monomial: Vec<Node>) -> Node {
        if monomial.is_empty() {
            return mkConst(self, multiplicity);
        }
        let mterm = mkConst(self, multiplicity);
        monomial.sort_by(|a, b| {
            if a == b {
                Ordering::Equal
            } else if LeafNodeComparator.call(a, b) {
                Ordering::Less
            } else {
                Ordering::Greater
            }
        });
        mterm
            .getConst::<Rational>()
            .mkMultTerm(&mkNonlinearMult(self, &monomial))
    }
}

pub fn removeToReal(t: &TNode) -> TNode {
    if t.getKind() == Kind::TO_REAL {
        t[0].clone()
    } else {
        t.clone()
    }
}

pub fn maybeEnsureReal(tn: &TypeNode, t: &TNode) -> Node {
    if tn.isReal() {
        ensureReal(t)
    } else {
        Node::from(t)
    }
}

pub fn ensureReal(t: &TNode) -> Node {
    if t.getType(None).isInteger() {
        if t.isConst() {
            let ret = t.getNodeManager().mkConstReal(&t.getConst::<Rational>());
            Assert!(ret.getType(None).isReal());
            return ret;
        }
        return t.getNodeManager().mkNode(Kind::TO_REAL, t);
    }
    Node::from(t)
}
