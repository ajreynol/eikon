//! Port of src/theory/arith/arith_utilities.{h,cpp}: mkBoolNode,
//! isRelationOperator, reverseRelationKind, evaluateConstantPredicate,
//! deltaCoeff, oldSimplifiedKind, negateKind, flattenAnd, mkZero, isZero,
//! mkOne, getIdentityType, mkAndFromBuilder, safeConstructNaryType,
//! castToReal, mkSameType and
//! the BV/integer conversion eliminations, joinKinds, transKinds, the safe
//! isExtendedNonLinearKind predicate, mkInRange, leastIntGreaterThan,
//! greatestIntLessThan, negateProofLiteral, multConstants, mkEquality and
//! ubvToIntRange.
//! Other utilities wait.

use crate::expr::node::{Node, TNode};
use crate::expr::node_builder::NodeBuilder;
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::theory::bv::utils;
use crate::{
    Assert, BitVectorExtract, IntToBitVector, Integer, Kind, Rational, Unhandled, Unreachable,
};

pub fn mkBoolNode(nm: &NodeManager, b: bool) -> Node {
    nm.mkConst(&b)
}

/// k in {LT, LEQ, EQ, GEQ, GT}
pub fn isRelationOperator(k: Kind) -> bool {
    matches!(k, Kind::LT | Kind::LEQ | Kind::EQUAL | Kind::GEQ | Kind::GT)
}

/// Given a relational kind, k, return the kind k' s.t.
/// swapping the lefthand and righthand side is equivalent.
///
/// The following equivalence should hold,
///   (k l r) <=> (k' r l)
pub fn reverseRelationKind(k: Kind) -> Kind {
    match k {
        Kind::LT => Kind::GT,
        Kind::LEQ => Kind::GEQ,
        Kind::EQUAL => Kind::EQUAL,
        Kind::GEQ => Kind::LEQ,
        Kind::GT => Kind::LT,

        _ => Unreachable!(),
    }
}

pub fn evaluateConstantPredicate(k: Kind, left: &Rational, right: &Rational) -> bool {
    match k {
        Kind::LT => left < right,
        Kind::LEQ => left <= right,
        Kind::EQUAL => left == right,
        Kind::GEQ => left >= right,
        Kind::GT => left > right,
        _ => Unreachable!(),
    }
}

/// Returns the appropriate coefficient for the infinitesimal given the kind
/// for an arithmetic atom inorder to represent strict inequalities as
/// inequalities. x < c  becomes  x <= c + (-1) * delta x > c  becomes
/// x >= x + ( 1) * delta Non-strict inequalities have a coefficient of
/// zero.
pub fn deltaCoeff(k: Kind) -> i32 {
    match k {
        Kind::LT => -1,
        Kind::GT => 1,
        _ => 0,
    }
}

/// Given a literal to TheoryArith return a single kind to
/// to indicate its underlying structure.
/// The function returns the following in each case:
/// - (K left right) -> K where is a wildcard for EQUAL, LT, GT, LEQ, or GEQ:
/// - (NOT (EQUAL left right)) -> DISTINCT
/// - (NOT (LEQ left right))   -> GT
/// - (NOT (GEQ left right))   -> LT
/// - (NOT (LT left right))    -> GEQ
/// - (NOT (GT left right))    -> LEQ
///
/// If none of these match, it returns UNDEFINED_KIND.
pub fn oldSimplifiedKind(literal: &TNode) -> Kind {
    match literal.getKind() {
        Kind::LT | Kind::GT | Kind::LEQ | Kind::GEQ | Kind::EQUAL => literal.getKind(),
        Kind::NOT => {
            let atom = &literal[0];
            match atom.getKind() {
                //(not (LEQ x c)) <=> (GT x c)
                Kind::LEQ => Kind::GT,
                //(not (GEQ x c)) <=> (LT x c)
                Kind::GEQ => Kind::LT,
                //(not (LT x c)) <=> (GEQ x c)
                Kind::LT => Kind::GEQ,
                //(not (GT x c) <=> (LEQ x c)
                Kind::GT => Kind::LEQ,
                Kind::EQUAL => Kind::DISTINCT,
                _ => Unreachable!(),
            }
        }
        _ => Unreachable!(),
    }
}

pub fn negateKind(k: Kind) -> Kind {
    match k {
        Kind::LT => Kind::GEQ,
        Kind::GT => Kind::LEQ,
        Kind::LEQ => Kind::GT,
        Kind::GEQ => Kind::LT,
        Kind::EQUAL => Kind::DISTINCT,
        Kind::DISTINCT => Kind::EQUAL,
        _ => Kind::UNDEFINED_KIND,
    }
}

pub fn flattenAnd(n: &Node, out: &mut Vec<TNode>) {
    Assert!(n.getKind() == Kind::AND);
    for curr in n.begin() {
        if curr.getKind() == Kind::AND {
            flattenAnd(&Node::from(curr), out);
        } else {
            out.push(curr.clone());
        }
    }
}

/// The overload `flattenAnd(Node n)`.
pub fn flattenAnd_node(n: &Node) -> Node {
    let mut out: Vec<TNode> = Vec::new();
    flattenAnd(n, &mut out);
    n.getNodeManager().mkNode(Kind::AND, &out[..])
}

/// Make zero of the given type.
pub fn mkZero(tn: &TypeNode) -> Node {
    NodeManager::mkConstRealOrInt_type(tn, &Rational::from(0))
}

/// Is n (integer or real) zero?
pub fn isZero(n: &Node) -> bool {
    Assert!(n.getType(None).isRealOrInt());
    n.isConst() && n.getConst::<Rational>().sgn() == 0
}

/// Make one of the given type, maybe negated.
pub fn mkOne(tn: &TypeNode, isNeg: Option<bool>) -> Node {
    let isNeg = isNeg.unwrap_or(false);
    NodeManager::mkConstRealOrInt_type(tn, &Rational::from(if isNeg { -1 } else { 1 }))
}

// Returns an node that is the identity of a select few kinds.
pub fn getIdentityType(tn: &TypeNode, k: Kind) -> Node {
    match k {
        Kind::ADD => mkZero(tn),
        Kind::MULT | Kind::NONLINEAR_MULT => {
            NodeManager::mkConstRealOrInt_type(tn, &Rational::from(1))
        }
        _ => Unreachable!(),
    }
}

pub fn mkAndFromBuilder(nm: &NodeManager, nb: &mut NodeBuilder) -> Node {
    Assert!(nb.getKind() == Kind::AND);
    match nb.getNumChildren() {
        0 => mkBoolNode(nm, true),
        1 => nb.getChild(0),
        _ => nb.constructNode(),
    }
}

pub fn safeConstructNaryType(tn: &TypeNode, k: Kind, children: &[Node]) -> Node {
    match children.len() {
        0 => getIdentityType(tn, k),
        1 => children[0].clone(),
        _ => tn.getNodeManager().mkNode(k, children),
    }
}

pub fn castToReal(nm: &NodeManager, n: &Node) -> Node {
    if n.isConst() {
        nm.mkConstReal(&n.getConst::<Rational>())
    } else {
        nm.mkNode(Kind::TO_REAL, n)
    }
}

/// Make two nodes of the same type, casting the integer one to real if
/// they differ.
pub fn mkSameType(a: &Node, b: &Node) -> (Node, Node) {
    let at = a.getType(None);
    let bt = b.getType(None);
    if at == bt {
        return (a.clone(), b.clone());
    }
    if at.isInteger() && bt.isReal() {
        return (a.getNodeManager().mkNode(Kind::TO_REAL, a), b.clone());
    }
    Assert!(at.isReal() && bt.isInteger());
    (a.clone(), b.getNodeManager().mkNode(Kind::TO_REAL, b))
}

/// Return a constraint for membership in [start, end).
pub fn mkInRange(term: &Node, start: &Node, end: &Node) -> Node {
    let nm = term.getNodeManager();
    let above_start = nm.mkNode(Kind::LEQ, (start, term));
    let below_end = nm.mkNode(Kind::LT, (term, end));
    nm.mkNode(Kind::AND, (&above_start, &below_end))
}

/// Join two kinds of relations, returning the kind of the relation that
/// both imply, or UNDEFINED_KIND if there is none.
pub fn joinKinds(k1: Kind, k2: Kind) -> Kind {
    if k2 < k1 {
        return joinKinds(k2, k1);
    } else if k1 == k2 {
        return k1;
    }
    Assert!(isRelationOperator(k1));
    Assert!(isRelationOperator(k2));
    if k1 == Kind::EQUAL {
        if k2 == Kind::LEQ || k2 == Kind::GEQ {
            return k1;
        }
    } else if k1 == Kind::LT {
        if k2 == Kind::LEQ {
            return k1;
        }
    } else if k1 == Kind::LEQ {
        if k2 == Kind::GEQ {
            return Kind::EQUAL;
        }
    } else if k1 == Kind::GT && k2 == Kind::GEQ {
        return k1;
    }
    Kind::UNDEFINED_KIND
}

/// Transitivity of kinds: the kind of the relation implied by a chain of a
/// relation of kind k1 and one of kind k2, or UNDEFINED_KIND if there is
/// none.
pub fn transKinds(k1: Kind, k2: Kind) -> Kind {
    if k2 < k1 {
        return transKinds(k2, k1);
    } else if k1 == k2 {
        return k1;
    }
    Assert!(isRelationOperator(k1));
    Assert!(isRelationOperator(k2));
    if k1 == Kind::EQUAL {
        return k2;
    } else if k1 == Kind::LT {
        if k2 == Kind::LEQ {
            return k1;
        }
    } else if k1 == Kind::GT && k2 == Kind::GEQ {
        return k1;
    }
    Kind::UNDEFINED_KIND
}

/// POW and IAND are excluded; POW2 remains for internally generated terms.
pub fn isExtendedNonLinearKind(k: Kind) -> bool {
    k == Kind::POW2
}

/// Return the least integer strictly greater than q.
pub fn leastIntGreaterThan(q: &Rational) -> Rational {
    Rational::from(q.floor() + Integer::from(1))
}

/// Return the greatest integer strictly less than q.
pub fn greatestIntLessThan(q: &Rational) -> Rational {
    Rational::from(q.ceiling() - Integer::from(1))
}

/// Negates a node in arithmetic proof normal form.
pub fn negateProofLiteral(n: &TNode) -> Node {
    let nm = n.getNodeManager();
    match n.getKind() {
        Kind::GT => nm.mkNode(Kind::LEQ, (&n[0], &n[1])),
        Kind::LT => nm.mkNode(Kind::GEQ, (&n[0], &n[1])),
        Kind::LEQ => nm.mkNode(Kind::GT, (&n[0], &n[1])),
        Kind::GEQ => nm.mkNode(Kind::LT, (&n[0], &n[1])),
        Kind::EQUAL | Kind::NOT => n.negate(),
        _ => Unhandled!("{:?}", n),
    }
}

/// Multiply two constants, which are of type Int or Real; the result is of
/// type Real if either is.
pub fn multConstants(c1: &Node, c2: &Node) -> Node {
    Assert!(!c1.isNull() && c1.isConst());
    Assert!(!c2.isNull() && c2.isConst());
    // real type if either has type real
    let mut tn = c1.getType(None);
    if tn.isInteger() {
        tn = c2.getType(None);
    }
    Assert!(tn.isRealOrInt());
    NodeManager::mkConstRealOrInt_type(
        &tn,
        &(&*c1.getConst::<Rational>() * &*c2.getConst::<Rational>()),
    )
}

/// Make an equality between a and b, which are of type Int or Real. If
/// they have the same type, this is a plain equality; otherwise it is their
/// difference equal to zero.
pub fn mkEquality(a: &Node, b: &Node) -> Node {
    Assert!(a.getType(None).isRealOrInt());
    Assert!(b.getType(None).isRealOrInt());
    let nm = a.getNodeManager();
    // if they have the same type, just make them equal
    if a.getType(None) == b.getType(None) {
        return nm.mkNode(Kind::EQUAL, (a, b));
    }
    // otherwise subtract and set equal to zero
    let diff = nm.mkNode(Kind::SUB, (a, b));
    nm.mkNode(Kind::EQUAL, (&diff, &mkZero(&diff.getType(None))))
}

pub fn eliminateBv2Nat(node: &TNode) -> Node {
    let size = utils::getSize(&node[0]);
    let nm = node.getNodeManager();
    let z = nm.mkConstInt(&Rational::from(0));
    let bvone = utils::mkOne(&nm, 1);
    let mut i = Integer::from(1);
    let mut children = Vec::new();
    for bit in 0..size {
        let extract = nm.mkNode(&nm.mkConst(&BitVectorExtract::new(bit, bit)), &node[0]);
        let cond = nm.mkNode(Kind::EQUAL, (&extract, &bvone));
        children.push(nm.mkNode(Kind::ITE, (&cond, &nm.mkConstInt(&Rational::from(&i)), &z)));
        i *= Integer::from(2);
    }
    if children.len() == 1 {
        children[0].clone()
    } else {
        nm.mkNode(Kind::ADD, children)
    }
}

pub fn eliminateInt2Bv(node: &TNode) -> Node {
    let size = node.getOperator().getConst::<IntToBitVector>().d_size;
    let nm = node.getNodeManager();
    let bvzero = utils::mkZero(&nm, 1);
    let bvone = utils::mkOne(&nm, 1);
    let mut v = Vec::new();
    let mut i = Integer::from(2);
    while v.len() < size as usize {
        let modu = nm.mkNode(
            Kind::INTS_MODULUS_TOTAL,
            (&node[0], &nm.mkConstInt(&Rational::from(&i))),
        );
        let half = nm.mkConstInt(&Rational::new_frac(i.clone(), Integer::from(2)));
        let cond = nm.mkNode(Kind::GEQ, (&modu, &half));
        v.push(nm.mkNode(Kind::ITE, (&cond, &bvone, &bvzero)));
        i *= Integer::from(2);
    }
    if v.len() == 1 {
        return v[0].clone();
    }
    let mut result = NodeBuilder::new(&nm, Some(Kind::BITVECTOR_CONCAT));
    for child in v.iter().rev() {
        let _ = &mut result << child;
    }
    result.constructNode()
}

pub fn ubvToIntRange(node: &TNode) -> Node {
    crate::Assert!(node.getKind() == Kind::BITVECTOR_UBV_TO_INT);
    let size = utils::getSize(&node[0]);
    let nm = node.getNodeManager();
    let zero = nm.mkConstInt(&Rational::from(0));
    let ub = nm.mkConstInt(&Rational::from(Integer::from(2).pow(size)));
    mkInRange(&Node::from(node), &zero, &ub)
}
