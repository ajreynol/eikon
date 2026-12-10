//! Port of src/theory/arith/rewriter/rewrite_atom.{h,cpp}.
//!
//! Arithmetic relation construction and normalization. Irrational algebraic
//! node branches are excluded without libpoly. Tracing is omitted.

use super::addition::{Sum, SumKey, addToSum, addToSumNoMixed, collectSum, isIntegral};
use super::node_utils::{ensureReal, mkConst, removeToReal};
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::{Assert, Integer, Kind, Rational, RealAlgebraicNumber, Unreachable};

fn evaluateRelation<L: Ord>(rel: Kind, l: &L, r: &L) -> bool {
    match rel {
        Kind::LT => l < r,
        Kind::LEQ => l <= r,
        Kind::EQUAL => l == r,
        Kind::DISTINCT => l != r,
        Kind::GEQ => l >= r,
        Kind::GT => l > r,
        _ => Unreachable!(),
    }
}

// A map position is an optional cloned key; no references into the map are
// retained across mutations. The source calls this only on nonempty sums.
fn getLTermIt(sum: &Sum) -> Option<SumKey> {
    let (front, _) = sum.first_key_value().expect("nonempty sum");
    sum.keys().nth(usize::from(front.isConst())).cloned()
}

fn getLTerm(sum: &Sum) -> (SumKey, RealAlgebraicNumber) {
    let key = getLTermIt(sum).expect("nonconstant leading term");
    let coeff = sum[&key].clone();
    (key, coeff)
}

fn normalizeLCoeffAbsOne(sum: &mut Sum) {
    if sum.is_empty() {
        return;
    }
    if sum.len() == 1 {
        let c = sum.first_entry().unwrap().into_mut();
        *c = RealAlgebraicNumber::from(Integer::from(if c.sgn() > 0 { 1 } else { -1 }));
        return;
    }
    let mut lcoeff = getLTerm(sum).1;
    if lcoeff.sgn() < 0 {
        lcoeff = -lcoeff;
    }
    if lcoeff.isOne() {
        return;
    }
    for c in sum.values_mut() {
        *c = &*c / &lcoeff;
    }
}

fn normalizeGCDLCM(sum: &mut Sum, followLCoeffSign: Option<bool>) -> bool {
    if sum.is_empty() {
        return false;
    }
    let mut denLCM = Integer::from(1);
    let mut numGCD = Integer::from(0);
    let mut it = sum.iter();
    let (n, c) = it.next().unwrap();
    if !n.isConst() {
        let r = c.toRational();
        denLCM = r.getDenominator();
        numGCD = r.getNumerator().abs();
    }
    for (n, c) in it {
        if n.isConst() {
            continue;
        }
        Assert!(c.isRational());
        let r = c.toRational();
        denLCM = denLCM.lcm(&r.getDenominator());
        if numGCD.isZero() {
            numGCD = r.getNumerator().abs();
        } else {
            numGCD = numGCD.gcd(&r.getNumerator().abs());
        }
    }
    if numGCD.isZero() {
        return false;
    }
    let mut mult = Rational::new_frac(denLCM, numGCD);
    let mut negate = false;
    if followLCoeffSign.unwrap_or(false) && getLTerm(sum).1.sgn() < 0 {
        negate = true;
        mult = -mult;
    }
    for c in sum.values_mut() {
        *c *= RealAlgebraicNumber::from(&mult);
    }
    negate
}

fn removeMinAbsCoeff(nm: &NodeManager, sum: &mut Sum) -> (Node, RealAlgebraicNumber) {
    let mut minit = getLTermIt(sum);
    if let Some(key) = &minit {
        let mut mincoeff = sum[key].toRational();
        for (n, c) in sum.range(key.clone()..) {
            if n.isConst() {
                continue;
            }
            if c.toRational().absCmp(&mincoeff) < 0 {
                minit = Some(n.clone());
                mincoeff = c.toRational();
            }
        }
    }
    let Some(key) = minit else {
        return (
            mkConst(nm, &Integer::from(1)),
            RealAlgebraicNumber::from(Integer::from(0)),
        );
    };
    let (n, c) = sum.remove_entry(&key).unwrap();
    (n.0, c)
}

fn removeConstant(sum: &mut Sum) -> RealAlgebraicNumber {
    if sum.first_key_value().is_some_and(|(n, _)| n.isConst()) {
        let (n, c) = sum.pop_first().unwrap();
        Assert!(n.getConst::<Rational>().isOne());
        c
    } else {
        RealAlgebraicNumber::default()
    }
}

fn removeLTerm(nm: &NodeManager, sum: &mut Sum) -> (Node, RealAlgebraicNumber) {
    let Some(key) = getLTermIt(sum) else {
        return (
            mkConst(nm, &Integer::from(1)),
            RealAlgebraicNumber::from(Integer::from(0)),
        );
    };
    let (n, c) = sum.remove_entry(&key).unwrap();
    (n.0, c)
}

pub fn tryEvaluateRelation(rel: Kind, left: &TNode, right: &TNode) -> Option<bool> {
    if left.isConst() {
        let l = left.getConst::<Rational>();
        if right.isConst() {
            let r = right.getConst::<Rational>();
            return Some(evaluateRelation(rel, &*l, &*r));
        }
    }
    None
}

pub fn tryEvaluateRelationReflexive(rel: Kind, left: &TNode, right: &TNode) -> Option<bool> {
    if left == right {
        match rel {
            Kind::LT | Kind::DISTINCT | Kind::GT => return Some(false),
            Kind::LEQ | Kind::EQUAL | Kind::GEQ => return Some(true),
            _ => (),
        }
    }
    None
}

pub fn buildRelation(kind: Kind, left: Node, right: Node, negate: Option<bool>) -> Node {
    let negate = negate.unwrap_or(false);
    if let Some(response) = tryEvaluateRelation(kind, &left, &right) {
        return mkConst(&left.getNodeManager(), &(response != negate));
    }
    if negate {
        return left
            .getNodeManager()
            .mkNode(kind, (&left, &right))
            .notNode();
    }
    left.getNodeManager().mkNode(kind, (&left, &right))
}

fn buildIntegerEquality(
    nm: &NodeManager,
    mut sum: Sum,
    isReal: bool,
    negated: Option<&mut bool>,
) -> Node {
    if sum.is_empty() {
        return mkConst(nm, &true);
    }
    normalizeGCDLCM(&mut sum, None);
    let (n, c) = sum.first_key_value().unwrap();
    if n.isConst() {
        Assert!(c.isRational());
        if !c.toRational().isIntegral() {
            return mkConst(nm, &false);
        }
    }
    let (n, mut c) = removeMinAbsCoeff(nm, &mut sum);
    if let Some(negated) = negated {
        *negated = c.sgn() < 0;
    }
    if c.sgn() < 0 {
        c = -c;
    } else {
        for c in sum.values_mut() {
            *c = -&*c;
        }
    }
    let left = c.mkMultTerm(&n);
    let rhs = collectSum(nm, &sum);
    Assert!(left.getType(None).isInteger());
    Assert!(rhs.getType(None).isInteger());
    if isReal {
        let lhsr = ensureReal(&left);
        let rhsr = ensureReal(&rhs);
        return buildRelation(Kind::EQUAL, lhsr, rhsr, None);
    }
    buildRelation(Kind::EQUAL, left, rhs, None)
}

fn buildRealEquality(nm: &NodeManager, mut sum: Sum, negated: Option<&mut bool>) -> Node {
    let (n, c) = removeLTerm(nm, &mut sum);
    if let Some(negated) = negated {
        Assert!(!c.isZero());
        *negated = c.sgn() < 0;
    }
    if c.isZero() {
        let zero = mkConst(nm, &Integer::from(0));
        return buildRelation(Kind::EQUAL, zero, collectSum(nm, &sum), None);
    }
    let lcoeff = -c;
    for c in sum.values_mut() {
        *c = &*c / &lcoeff;
    }
    let rhs = collectSum(nm, &sum);
    let lhsr = ensureReal(&n);
    let rhsr = ensureReal(&rhs);
    Assert!(lhsr.getType(None).isReal() || lhsr.getType(None).isFullyAbstract());
    Assert!(rhsr.getType(None).isReal() || rhsr.getType(None).isFullyAbstract());
    buildRelation(Kind::EQUAL, lhsr, rhsr, None)
}

pub fn buildIntegerInequality(nm: &NodeManager, mut sum: Sum, mut k: Kind) -> Node {
    let negate = normalizeGCDLCM(&mut sum, Some(true));
    if negate {
        k = if k == Kind::GEQ { Kind::GT } else { Kind::GEQ };
    }
    let constant = removeConstant(&mut sum);
    Assert!(constant.isRational());
    let mut rhs = -constant.toRational();
    if rhs.isIntegral() && k == Kind::GT {
        rhs += Rational::from(1);
    } else {
        rhs = Rational::from(rhs.ceiling());
    }
    let rhsNode = nm.mkConstInt(&rhs);
    buildRelation(Kind::GEQ, collectSum(nm, &sum), rhsNode, Some(negate))
}

pub fn buildRealInequality(nm: &NodeManager, mut sum: Sum, k: Kind) -> Node {
    normalizeLCoeffAbsOne(&mut sum);
    let rhs = mkConst(nm, &-removeConstant(&mut sum));
    buildRelation(k, collectSum(nm, &sum), rhs, None)
}

pub fn decomposeSum(
    nm: &NodeManager,
    mut sum: Sum,
    negated: Option<&mut bool>,
    followLCoeffSign: Option<bool>,
) -> (Node, Node) {
    let negate = normalizeGCDLCM(&mut sum, followLCoeffSign);
    if let Some(negated) = negated {
        *negated = negate;
    }
    let constant = removeConstant(&mut sum);
    Assert!(constant.isRational());
    let c = nm.mkConstReal(&constant.toRational());
    let t = collectSum(nm, &sum);
    (t, c)
}

pub fn normalizeEquality(nm: &NodeManager, atom: &TNode, mut negated: Option<&mut bool>) -> Node {
    Assert!(atom.getKind() == Kind::EQUAL);
    Assert!(atom[0].getType(None).isRealOrInt());
    if let Some(negated) = negated.as_deref_mut() {
        *negated = false;
    }
    let left = Node::from(removeToReal(&atom[0]));
    let right = Node::from(removeToReal(&atom[1]));
    if let Some(response) = tryEvaluateRelationReflexive(Kind::EQUAL, &left, &right) {
        return mkConst(nm, &response);
    }
    if let Some(response) = tryEvaluateRelation(Kind::EQUAL, &left, &right) {
        return mkConst(nm, &response);
    }
    let mut sum = Sum::default();
    addToSum(&mut sum, &left, Some(false));
    addToSum(&mut sum, &right, Some(true));
    if isIntegral(&sum) {
        let isReal = atom[0].getType(None).isReal();
        return buildIntegerEquality(nm, sum, isReal, negated);
    }
    buildRealEquality(nm, sum, negated)
}

pub fn decomposeRelation(nm: &NodeManager, a: &Node, b: &Node) -> (Node, Node) {
    let ar = if a.getKind() == Kind::TO_REAL {
        Node::from(&a[0])
    } else {
        a.clone()
    };
    let br = if b.getKind() == Kind::TO_REAL {
        Node::from(&b[0])
    } else {
        b.clone()
    };
    let mut sum = Sum::default();
    addToSumNoMixed(&mut sum, &ar, Some(false));
    addToSumNoMixed(&mut sum, &br, Some(true));
    normalizeGCDLCM(&mut sum, None);
    let constant = removeConstant(&mut sum);
    Assert!(constant.isRational());
    let c = nm.mkConstReal(&-constant.toRational());
    let t = collectSum(nm, &sum);
    (t, c)
}
