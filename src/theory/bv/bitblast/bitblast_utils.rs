//! Port of src/theory/bv/bitblast/bitblast_utils.h.
//!
//! Various utility functions for bit-blasting.
//!
//! cvc5's function templates `mkTrue<T>`, ..., `mkIte<T>`, which it
//! specializes for `Node` only, are the trait `BitblastBit`, implemented for
//! `Node`, and generic functions that call it (docs/porting.md, "Where Rust
//! forces a difference": a function template specialized per type). Of the
//! overloads, `mkOr(a, b)` keeps the name, the one of a braced list of
//! children (`mkOr({a, b})`, a template over its length) is `mkOr_list`,
//! and the one of a vector is `mkOr_vec`; likewise for `mkAnd`. `toString`,
//! which only trace output reads, is left out with it.

use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::{Assert, Kind};

/// The bits a bit-blaster makes (cvc5's template parameter `T`).
pub trait BitblastBit: Clone + PartialEq + Default + 'static {
    fn mkTrue(nm: &NodeManager) -> Self;
    fn mkFalse(nm: &NodeManager) -> Self;
    fn mkNot(a: Self) -> Self;
    fn mkOr(a: Self, b: Self) -> Self;
    fn mkOr_list(children: &[Self]) -> Self;
    fn mkOr_vec(nm: &NodeManager, a: &[Self]) -> Self;
    fn mkAnd(a: Self, b: Self) -> Self;
    fn mkAnd_list(children: &[Self]) -> Self;
    fn mkAnd_vec(nm: &NodeManager, a: &[Self]) -> Self;
    fn mkXor(a: Self, b: Self) -> Self;
    fn mkIff(a: Self, b: Self) -> Self;
    fn mkIte(cond: Self, a: Self, b: Self) -> Self;
}

pub fn mkTrue<T: BitblastBit>(nm: &NodeManager) -> T {
    T::mkTrue(nm)
}
pub fn mkFalse<T: BitblastBit>(nm: &NodeManager) -> T {
    T::mkFalse(nm)
}
pub fn mkNot<T: BitblastBit>(a: T) -> T {
    T::mkNot(a)
}
pub fn mkOr<T: BitblastBit>(a: T, b: T) -> T {
    T::mkOr(a, b)
}
pub fn mkOr_list<T: BitblastBit>(children: &[T]) -> T {
    T::mkOr_list(children)
}
pub fn mkOr_vec<T: BitblastBit>(nm: &NodeManager, a: &[T]) -> T {
    T::mkOr_vec(nm, a)
}
pub fn mkAnd<T: BitblastBit>(a: T, b: T) -> T {
    T::mkAnd(a, b)
}
pub fn mkAnd_list<T: BitblastBit>(children: &[T]) -> T {
    T::mkAnd_list(children)
}
pub fn mkAnd_vec<T: BitblastBit>(nm: &NodeManager, a: &[T]) -> T {
    T::mkAnd_vec(nm, a)
}
pub fn mkXor<T: BitblastBit>(a: T, b: T) -> T {
    T::mkXor(a, b)
}
pub fn mkIff<T: BitblastBit>(a: T, b: T) -> T {
    T::mkIff(a, b)
}
pub fn mkIte<T: BitblastBit>(cond: T, a: T, b: T) -> T {
    T::mkIte(cond, a, b)
}

impl BitblastBit for Node {
    fn mkTrue(nm: &NodeManager) -> Node {
        nm.mkConst(&true)
    }

    fn mkFalse(nm: &NodeManager) -> Node {
        nm.mkConst(&false)
    }

    fn mkNot(a: Node) -> Node {
        a.getNodeManager().mkNode(Kind::NOT, &a)
    }

    fn mkOr(a: Node, b: Node) -> Node {
        a.getNodeManager().mkNode(Kind::OR, (&a, &b))
    }

    fn mkOr_list(children: &[Node]) -> Node {
        Assert!(!children.is_empty(), "mkOr requires at least 1 child!");
        if children.len() == 1 {
            return children[0].clone();
        }
        children[0].getNodeManager().mkNode(Kind::OR, children)
    }

    fn mkOr_vec(nm: &NodeManager, children: &[Node]) -> Node {
        Assert!(!children.is_empty());
        if children.len() == 1 {
            return children[0].clone();
        }
        nm.mkNode(Kind::OR, children)
    }

    fn mkAnd(a: Node, b: Node) -> Node {
        a.getNodeManager().mkNode(Kind::AND, (&a, &b))
    }

    fn mkAnd_list(children: &[Node]) -> Node {
        Assert!(!children.is_empty(), "mkAnd requires at least 1 child!");
        if children.len() == 1 {
            return children[0].clone();
        }
        children[0].getNodeManager().mkNode(Kind::AND, children)
    }

    fn mkAnd_vec(nm: &NodeManager, children: &[Node]) -> Node {
        Assert!(!children.is_empty());
        if children.len() == 1 {
            return children[0].clone();
        }
        nm.mkNode(Kind::AND, children)
    }

    fn mkXor(a: Node, b: Node) -> Node {
        a.getNodeManager().mkNode(Kind::XOR, (&a, &b))
    }

    fn mkIff(a: Node, b: Node) -> Node {
        a.getNodeManager().mkNode(Kind::EQUAL, (&a, &b))
    }

    fn mkIte(cond: Node, a: Node, b: Node) -> Node {
        cond.getNodeManager().mkNode(Kind::ITE, (&cond, &a, &b))
    }
}

// Various helper functions that get called by the bitblasting procedures

pub fn extractBits<T: Clone>(b: &[T], dest: &mut Vec<T>, lo: u32, hi: u32) {
    Assert!((lo as usize) < b.len() && (hi as usize) < b.len() && lo <= hi);
    for i in lo..=hi {
        dest.push(b[i as usize].clone());
    }
}

pub fn negateBits<T: BitblastBit>(bits: &[T], negated_bits: &mut Vec<T>) {
    for b in bits {
        negated_bits.push(mkNot(b.clone()));
    }
}

pub fn isZero<T: BitblastBit>(nm: &NodeManager, bits: &[T]) -> bool {
    for b in bits {
        if *b != mkFalse::<T>(nm) {
            return false;
        }
    }
    true
}

pub fn rshift<T: BitblastBit>(nm: &NodeManager, bits: &mut [T], amount: u32) {
    let amount = amount as usize;
    for i in 0..bits.len() - amount {
        bits[i] = bits[i + amount].clone();
    }
    let len = bits.len();
    for b in bits.iter_mut().skip(len - amount) {
        *b = mkFalse::<T>(nm);
    }
}

pub fn lshift<T: BitblastBit>(nm: &NodeManager, bits: &mut [T], amount: u32) {
    let amount = amount as usize;
    for i in (amount..bits.len()).rev() {
        bits[i] = bits[i - amount].clone();
    }
    for b in bits.iter_mut().take(amount) {
        *b = mkFalse::<T>(nm);
    }
}

pub fn makeZero<T: BitblastBit>(nm: &NodeManager, bits: &mut Vec<T>, width: u32) {
    Assert!(bits.is_empty());
    for _ in 0..width {
        bits.push(mkFalse::<T>(nm));
    }
}

/// Constructs a simple ripple carry adder
///
/// @param a first term to be added
/// @param b second term to be added
/// @param res the result
/// @param carry the carry-in bit
///
/// @return the carry-out
pub fn rippleCarryAdder<T: BitblastBit>(a: &[T], b: &[T], res: &mut Vec<T>, mut carry: T) -> T {
    Assert!(a.len() == b.len() && res.is_empty());

    for i in 0..a.len() {
        let sum = mkXor(mkXor(a[i].clone(), b[i].clone()), carry.clone());
        carry = mkOr_list(&[
            mkAnd(a[i].clone(), b[i].clone()),
            mkAnd(mkXor(a[i].clone(), b[i].clone()), carry),
        ]);
        res.push(sum);
    }

    carry
}

pub fn shiftAddMultiplier<T: BitblastBit>(nm: &NodeManager, a: &[T], b: &[T], res: &mut Vec<T>) {
    for ai in a {
        res.push(mkAnd(b[0].clone(), ai.clone()));
    }

    for k in 1..res.len() {
        let mut carry_in = mkFalse::<T>(nm);
        let mut carry_out;
        for j in 0..res.len() - k {
            let aj = mkAnd(b[k].clone(), a[j].clone());
            carry_out = mkOr_list(&[
                mkAnd(res[j + k].clone(), aj.clone()),
                mkAnd(mkXor(res[j + k].clone(), aj.clone()), carry_in.clone()),
            ]);
            res[j + k] = mkXor(mkXor(res[j + k].clone(), aj), carry_in);
            carry_in = carry_out;
        }
    }
}

pub fn uLessThanBB<T: BitblastBit>(a: &[T], b: &[T], orEqual: bool) -> T {
    Assert!(!a.is_empty() && !b.is_empty());

    let mut res = mkAnd(mkNot(a[0].clone()), b[0].clone());

    if orEqual {
        res = mkOr(res, mkIff(a[0].clone(), b[0].clone()));
    }

    for i in 1..a.len() {
        // a < b iff ( a[i] <-> b[i] AND a[i-1:0] < b[i-1:0]) OR (~a[i] AND b[i])
        res = mkOr_list(&[
            mkAnd(mkIff(a[i].clone(), b[i].clone()), res),
            mkAnd(mkNot(a[i].clone()), b[i].clone()),
        ]);
    }
    res
}

pub fn sLessThanBB<T: BitblastBit>(a: &[T], b: &[T], orEqual: bool) -> T {
    Assert!(!a.is_empty() && !b.is_empty());
    if a.len() == 1 {
        if orEqual {
            return mkOr_list(&[
                mkIff(a[0].clone(), b[0].clone()),
                mkAnd(a[0].clone(), mkNot(b[0].clone())),
            ]);
        }

        return mkAnd(a[0].clone(), mkNot(b[0].clone()));
    }
    let n = (a.len() - 1) as u32;
    let mut a1: Vec<T> = Vec::new();
    let mut b1: Vec<T> = Vec::new();
    extractBits(a, &mut a1, 0, n - 1);
    extractBits(b, &mut b1, 0, n - 1);

    // unsigned comparison of the first n-1 bits
    let ures = uLessThanBB(&a1, &b1, orEqual);
    let n = n as usize;
    mkOr_list(&[
        // a b have the same sign
        mkAnd(mkIff(a[n].clone(), b[n].clone()), ures),
        // a is negative and b positive
        mkAnd(a[n].clone(), mkNot(b[n].clone())),
    ])
}
