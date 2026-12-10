//! Port of src/theory/arith/rewriter/addition.{h,cpp}.
//!
//! Arithmetic sum accumulation and product distribution. Irrational algebraic
//! node branches are excluded without libpoly. Tracing is omitted.

use super::node_utils::{mkConst, mkNonlinearMult, removeToReal};
use super::ordering::LeafNodeComparator;
use crate::base::ostream::{StreamOut, ostream};
use crate::expr::node::{Node, TNode};
use crate::expr::node_builder::NodeBuilder;
use crate::expr::node_manager::NodeManager;
use crate::{Assert, Integer, Kind, Rational, RealAlgebraicNumber, stream};
use std::cmp::Ordering;
use std::collections::{BTreeMap, btree_map::Entry};
use std::ops::{Deref, DerefMut};

/// BTreeMap's key carries the source map's LeafNodeComparator.
#[derive(Clone, Eq, PartialEq)]
pub struct SumKey(pub Node);

impl Deref for SumKey {
    type Target = Node;
    fn deref(&self) -> &Node {
        &self.0
    }
}

impl PartialOrd for SumKey {
    fn partial_cmp(&self, rhs: &Self) -> Option<Ordering> {
        Some(self.cmp(rhs))
    }
}

impl Ord for SumKey {
    fn cmp(&self, rhs: &Self) -> Ordering {
        if self == rhs {
            Ordering::Equal
        } else if LeafNodeComparator.call(&self.0, &rhs.0) {
            Ordering::Less
        } else {
            Ordering::Greater
        }
    }
}

/// Maps monomials to multiplicities, ordered as cvc5's Sum, not by node id.
// A newtype also permits StreamOut alongside its blanket Display impl.
#[derive(Clone, Default)]
pub struct Sum(pub BTreeMap<SumKey, RealAlgebraicNumber>);

impl Deref for Sum {
    type Target = BTreeMap<SumKey, RealAlgebraicNumber>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl DerefMut for Sum {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl StreamOut for Sum {
    fn stream_out(&self, out: &mut dyn ostream) {
        for (i, (n, c)) in self.iter().enumerate() {
            if i != 0 {
                stream!(out, " + ");
            }
            if n.isConst() {
                Assert!(n.getConst::<Rational>().isOne());
                stream!(out, c);
                continue;
            }
            stream!(out, c, "*", &n.0);
        }
    }
}

fn addToProduct(product: &mut Vec<Node>, multiplicity: &mut RealAlgebraicNumber, n: &TNode) {
    match n.getKind() {
        Kind::MULT | Kind::NONLINEAR_MULT => {
            for child in n {
                addToProduct(product, multiplicity, child);
            }
        }
        _ => {
            if n.isConst() {
                *multiplicity *= RealAlgebraicNumber::from(&*n.getConst::<Rational>());
            } else {
                product.push(Node::from(n));
            }
        }
    }
}

// Anonymous-namespace overload; the suffix distinguishes its product argument.
fn addToSum_product(sum: &mut Sum, product: &TNode, multiplicity: &RealAlgebraicNumber) {
    if multiplicity.isZero() {
        return;
    }
    match sum.entry(SumKey(Node::from(product))) {
        Entry::Vacant(entry) => {
            entry.insert(multiplicity.clone());
        }
        Entry::Occupied(mut entry) => {
            *entry.get_mut() += multiplicity;
            if entry.get().isZero() {
                entry.remove();
            }
        }
    }
}

fn collectSumWithBase(
    nm: &NodeManager,
    sum: &Sum,
    basemultiplicity: &RealAlgebraicNumber,
    baseproduct: &[Node],
) -> Node {
    if sum.is_empty() {
        return mkConst(nm, &Rational::from(0));
    }
    let mut nb = NodeBuilder::new(nm, Some(Kind::ADD));
    for (n, c) in sum.iter() {
        Assert!(!c.isZero());
        let mut mult = c * basemultiplicity;
        let mut product = baseproduct.to_vec();
        addToProduct(&mut product, &mut mult, n);
        nb <<= &nm.mkMultTerm(&mult, product);
    }
    if nb.getNumChildren() == 1 {
        return Node::from(&nb[0]);
    }
    nb.constructNode()
}

/// Whether denominator scaling can make the sum integral. Rational constants
/// themselves do not make this false, even when fractional.
pub fn isIntegral(sum: &Sum) -> bool {
    let mut queue = Vec::new();
    for (n, c) in sum.iter() {
        queue.push(TNode::from(&n.0));
        if !c.isRational() {
            return false;
        }
    }
    while let Some(cur) = queue.pop() {
        if cur.isConst() {
            continue;
        }
        match cur.getKind() {
            Kind::ADD | Kind::NEG | Kind::SUB | Kind::MULT | Kind::NONLINEAR_MULT => {
                queue.extend(cur.begin().cloned());
            }
            _ => {
                if !cur.getType(None).isInteger() {
                    return false;
                }
            }
        }
    }
    true
}

pub fn addToSum(sum: &mut Sum, n: &TNode, negate: Option<bool>) {
    let negate = negate.unwrap_or(false);
    if n.getKind() == Kind::ADD {
        for child in n {
            addToSum(sum, child, Some(negate));
        }
        return;
    }
    let mut monomial = Vec::new();
    let mut multiplicity = RealAlgebraicNumber::from(Integer::from(if negate { -1 } else { 1 }));
    addToProduct(&mut monomial, &mut multiplicity, n);
    addToSum_product(
        sum,
        &mkNonlinearMult(&n.getNodeManager(), &monomial),
        &multiplicity,
    );
}

pub fn addToSumNoMixed(sum: &mut Sum, n: &TNode, negate: Option<bool>) {
    let negate = negate.unwrap_or(false);
    let k = n.getKind();
    if k == Kind::ADD {
        for child in n {
            addToSumNoMixed(sum, child, Some(negate));
        }
        return;
    } else if k == Kind::TO_REAL {
        addToSumNoMixed(sum, &n[0], Some(negate));
        return;
    }
    let mut monomial = Vec::new();
    let mut multiplicity = RealAlgebraicNumber::from(Integer::from(if negate { -1 } else { 1 }));
    addToProduct(&mut monomial, &mut multiplicity, n);
    let mut factors = Vec::new();
    for f in &monomial {
        let fr = Node::from(removeToReal(f));
        if fr.isConst() {
            multiplicity *= RealAlgebraicNumber::from(&*fr.getConst::<Rational>());
        } else {
            factors.push(fr);
        }
    }
    addToSum_product(
        sum,
        &mkNonlinearMult(&n.getNodeManager(), &factors),
        &multiplicity,
    );
}

pub fn addMonomialToSum(sum: &mut Sum, product: &TNode, multiplicity: &mut RealAlgebraicNumber) {
    Assert!(product.getKind() != Kind::ADD);
    let mut monomial = Vec::new();
    addToProduct(&mut monomial, multiplicity, product);
    addToSum_product(
        sum,
        &mkNonlinearMult(&product.getNodeManager(), &monomial),
        multiplicity,
    );
}

pub fn collectSum(nm: &NodeManager, sum: &Sum) -> Node {
    if sum.is_empty() {
        return mkConst(nm, &Rational::from(0));
    }
    let mut nb = NodeBuilder::new(nm, Some(Kind::ADD));
    for (n, c) in sum.iter() {
        nb <<= &c.mkMultTerm(n);
    }
    if nb.getNumChildren() == 1 {
        return Node::from(&nb[0]);
    }
    nb.constructNode()
}

pub fn distributeMultiplication(nm: &NodeManager, factors: &[TNode]) -> Node {
    let mut basemultiplicity = RealAlgebraicNumber::from(Integer::from(1));
    let mut base = Vec::new();
    let mut sum = Sum::default();
    sum.insert(
        SumKey(mkConst(nm, &Rational::from(1))),
        RealAlgebraicNumber::from(Integer::from(1)),
    );
    for factor in factors {
        Assert!(factor.getKind() != Kind::SUB);
        Assert!(factor.getKind() != Kind::NEG || factor[0].isConst());
        if factor.getKind() != Kind::ADD {
            Assert!(!(factor.isConst() && factor.getConst::<Rational>().isZero()));
            addToProduct(&mut base, &mut basemultiplicity, factor);
            continue;
        }
        let mut newsum = Sum::default();
        for (n, c) in sum.iter() {
            for child in factor {
                let mut multiplicity = c.clone();
                if child.isConst() {
                    multiplicity *= RealAlgebraicNumber::from(&*child.getConst::<Rational>());
                    addToSum_product(&mut newsum, n, &multiplicity);
                    continue;
                }
                let mut newProduct = Vec::new();
                addToProduct(&mut newProduct, &mut multiplicity, n);
                addToProduct(&mut newProduct, &mut multiplicity, child);
                newProduct.sort_by(|a, b| {
                    if a == b {
                        Ordering::Equal
                    } else if LeafNodeComparator.call(a, b) {
                        Ordering::Less
                    } else {
                        Ordering::Greater
                    }
                });
                addToSum_product(
                    &mut newsum,
                    &mkNonlinearMult(nm, &newProduct),
                    &multiplicity,
                );
            }
        }
        sum = newsum;
    }
    collectSumWithBase(nm, &sum, &basemultiplicity, &base)
}
