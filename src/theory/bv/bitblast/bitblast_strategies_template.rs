//! Port of src/theory/bv/bitblast/bitblast_strategies_template.h.
//!
//! Implementation of bitblasting functions for various operators.
//!
//! The strategies are generic over the bits a bit-blaster makes, as cvc5's
//! templates are (theory/bv/bitblast/bitblast_utils). Left out, as nothing
//! refers to them (docs/cvc5-changes.md, "Code that nothing reaches"):
//! `AdderUltBB`, and `DefaultSdivBB`, `DefaultSremBB` and `DefaultSmodBB`,
//! whose kinds the bit-blaster maps to `UndefinedTermBBStrategy`. Trace
//! output is omitted, as in the safe build.

use crate::expr::node::{Node, TNode};
use crate::theory::bv::bitblast::bitblast_utils::*;
use crate::theory::bv::bitblast::bitblaster::TBitblaster;
use crate::theory::bv::utils;
use crate::util::bitvector::BitVector;
use crate::util::integer::Integer;
use crate::{Assert, Kind, Unimplemented, Unreachable};

// Default Atom Bitblasting strategies:
//
// @param node the atom to be bitblasted
// @param bb the bitblaster

pub fn UndefinedAtomBBStrategy<T: BitblastBit>(_node: &TNode, _bb: &dyn TBitblaster<T>) -> T {
    Unreachable!();
}

pub fn DefaultEqBB<T: BitblastBit>(node: &TNode, bb: &dyn TBitblaster<T>) -> T {
    Assert!(node.getKind() == Kind::EQUAL);
    let mut lhs: Vec<T> = Vec::new();
    let mut rhs: Vec<T> = Vec::new();
    bb.bbTerm(&node[0], &mut lhs);
    bb.bbTerm(&node[1], &mut rhs);

    Assert!(lhs.len() == rhs.len());

    let mut bits_eq: Vec<T> = Vec::new();
    for i in 0..lhs.len() {
        let bit_eq = mkIff(lhs[i].clone(), rhs[i].clone());
        bits_eq.push(bit_eq);
    }
    mkAnd_vec(&node.getNodeManager(), &bits_eq)
}

pub fn DefaultUltBB<T: BitblastBit>(node: &TNode, bb: &dyn TBitblaster<T>) -> T {
    Assert!(node.getKind() == Kind::BITVECTOR_ULT);
    let mut a: Vec<T> = Vec::new();
    let mut b: Vec<T> = Vec::new();
    bb.bbTerm(&node[0], &mut a);
    bb.bbTerm(&node[1], &mut b);
    Assert!(a.len() == b.len());

    // construct bitwise comparison
    uLessThanBB(&a, &b, false)
}

pub fn DefaultUleBB<T: BitblastBit>(node: &TNode, bb: &dyn TBitblaster<T>) -> T {
    Assert!(node.getKind() == Kind::BITVECTOR_ULE);
    let mut a: Vec<T> = Vec::new();
    let mut b: Vec<T> = Vec::new();

    bb.bbTerm(&node[0], &mut a);
    bb.bbTerm(&node[1], &mut b);
    Assert!(a.len() == b.len());
    // construct bitwise comparison
    uLessThanBB(&a, &b, true)
}

pub fn DefaultUgtBB<T: BitblastBit>(_node: &TNode, _bb: &dyn TBitblaster<T>) -> T {
    // should be rewritten
    Unimplemented!();
}

pub fn DefaultUgeBB<T: BitblastBit>(_node: &TNode, _bb: &dyn TBitblaster<T>) -> T {
    // should be rewritten
    Unimplemented!();
}

pub fn DefaultSltBB<T: BitblastBit>(node: &TNode, bb: &dyn TBitblaster<T>) -> T {
    let mut a: Vec<T> = Vec::new();
    let mut b: Vec<T> = Vec::new();
    bb.bbTerm(&node[0], &mut a);
    bb.bbTerm(&node[1], &mut b);
    Assert!(a.len() == b.len());

    sLessThanBB(&a, &b, false)
}

pub fn DefaultSleBB<T: BitblastBit>(node: &TNode, bb: &dyn TBitblaster<T>) -> T {
    let mut a: Vec<T> = Vec::new();
    let mut b: Vec<T> = Vec::new();
    bb.bbTerm(&node[0], &mut a);
    bb.bbTerm(&node[1], &mut b);
    Assert!(a.len() == b.len());

    sLessThanBB(&a, &b, true)
}

pub fn DefaultSgtBB<T: BitblastBit>(_node: &TNode, _bb: &dyn TBitblaster<T>) -> T {
    // should be rewritten
    Unimplemented!();
}

pub fn DefaultSgeBB<T: BitblastBit>(_node: &TNode, _bb: &dyn TBitblaster<T>) -> T {
    // should be rewritten
    Unimplemented!();
}

// Term bitblasting strategies

// Default Term Bitblasting strategies
//
// @param node the term to be bitblasted
// @param bits [output parameter] bits representing the new term
// @param bb the bitblaster in which the clauses are added

pub fn UndefinedTermBBStrategy<T: BitblastBit>(
    _node: &TNode,
    _bits: &mut Vec<T>,
    _bb: &dyn TBitblaster<T>,
) {
    Unreachable!();
}

pub fn DefaultVarBB<T: BitblastBit>(node: &TNode, bits: &mut Vec<T>, bb: &dyn TBitblaster<T>) {
    Assert!(bits.is_empty());
    bb.makeVariable(node, bits);
}

pub fn DefaultConstBB<T: BitblastBit>(node: &TNode, bits: &mut Vec<T>, _bb: &dyn TBitblaster<T>) {
    Assert!(node.getKind() == Kind::CONST_BITVECTOR);
    Assert!(bits.is_empty());

    let nm = node.getNodeManager();
    for i in 0..utils::getSize(node) {
        let bit: Integer = node
            .getConst::<BitVector>()
            .extract(i, i)
            .getValue()
            .clone();
        if bit == 0 {
            bits.push(mkFalse::<T>(&nm));
        } else {
            Assert!(bit == 1);
            bits.push(mkTrue::<T>(&nm));
        }
    }
}

pub fn DefaultNotBB<T: BitblastBit>(node: &TNode, bits: &mut Vec<T>, bb: &dyn TBitblaster<T>) {
    Assert!(node.getKind() == Kind::BITVECTOR_NOT);
    Assert!(bits.is_empty());
    let mut bv: Vec<T> = Vec::new();
    bb.bbTerm(&node[0], &mut bv);
    negateBits(&bv, bits);
}

pub fn DefaultConcatBB<T: BitblastBit>(node: &TNode, bits: &mut Vec<T>, bb: &dyn TBitblaster<T>) {
    Assert!(bits.is_empty());

    Assert!(node.getKind() == Kind::BITVECTOR_CONCAT);
    for i in (0..node.getNumChildren()).rev() {
        let current = &node[i];
        let mut current_bits: Vec<T> = Vec::new();
        bb.bbTerm(current, &mut current_bits);

        for j in 0..utils::getSize(current) {
            bits.push(current_bits[j as usize].clone());
        }
    }
    Assert!(bits.len() == utils::getSize(node) as usize);
}

pub fn DefaultAndBB<T: BitblastBit>(node: &TNode, bits: &mut Vec<T>, bb: &dyn TBitblaster<T>) {
    Assert!(node.getKind() == Kind::BITVECTOR_AND && bits.is_empty());

    bb.bbTerm(&node[0], bits);
    let mut current: Vec<T> = Vec::new();
    for j in 1..node.getNumChildren() {
        bb.bbTerm(&node[j], &mut current);
        for i in 0..utils::getSize(node) as usize {
            bits[i] = mkAnd(bits[i].clone(), current[i].clone());
        }
        current.clear();
    }
    Assert!(bits.len() == utils::getSize(node) as usize);
}

pub fn DefaultOrBB<T: BitblastBit>(node: &TNode, bits: &mut Vec<T>, bb: &dyn TBitblaster<T>) {
    Assert!(node.getKind() == Kind::BITVECTOR_OR && bits.is_empty());

    bb.bbTerm(&node[0], bits);
    let mut current: Vec<T> = Vec::new();
    for j in 1..node.getNumChildren() {
        bb.bbTerm(&node[j], &mut current);
        for i in 0..utils::getSize(node) as usize {
            bits[i] = mkOr(bits[i].clone(), current[i].clone());
        }
        current.clear();
    }
    Assert!(bits.len() == utils::getSize(node) as usize);
}

pub fn DefaultXorBB<T: BitblastBit>(node: &TNode, bits: &mut Vec<T>, bb: &dyn TBitblaster<T>) {
    Assert!(node.getKind() == Kind::BITVECTOR_XOR && bits.is_empty());

    bb.bbTerm(&node[0], bits);
    let mut current: Vec<T> = Vec::new();
    for j in 1..node.getNumChildren() {
        bb.bbTerm(&node[j], &mut current);
        for i in 0..utils::getSize(node) as usize {
            bits[i] = mkXor(bits[i].clone(), current[i].clone());
        }
        current.clear();
    }
    Assert!(bits.len() == utils::getSize(node) as usize);
}

pub fn DefaultXnorBB<T: BitblastBit>(node: &TNode, bits: &mut Vec<T>, bb: &dyn TBitblaster<T>) {
    Assert!(
        node.getNumChildren() == 2 && node.getKind() == Kind::BITVECTOR_XNOR && bits.is_empty()
    );
    let mut lhs: Vec<T> = Vec::new();
    let mut rhs: Vec<T> = Vec::new();
    bb.bbTerm(&node[0], &mut lhs);
    bb.bbTerm(&node[1], &mut rhs);
    Assert!(lhs.len() == rhs.len());

    for i in 0..lhs.len() {
        bits.push(mkIff(lhs[i].clone(), rhs[i].clone()));
    }
}

pub fn DefaultNandBB<T: BitblastBit>(_node: &TNode, _bits: &mut Vec<T>, _bb: &dyn TBitblaster<T>) {
    Unimplemented!();
}

pub fn DefaultNorBB<T: BitblastBit>(_node: &TNode, _bits: &mut Vec<T>, _bb: &dyn TBitblaster<T>) {
    Unimplemented!();
}

pub fn DefaultCompBB<T: BitblastBit>(node: &TNode, bits: &mut Vec<T>, bb: &dyn TBitblaster<T>) {
    Assert!(utils::getSize(node) == 1 && bits.is_empty() && node.getKind() == Kind::BITVECTOR_COMP);
    let mut a: Vec<T> = Vec::new();
    let mut b: Vec<T> = Vec::new();
    bb.bbTerm(&node[0], &mut a);
    bb.bbTerm(&node[1], &mut b);

    let mut bit_eqs: Vec<T> = Vec::new();
    for i in 0..a.len() {
        let eq = mkIff(a[i].clone(), b[i].clone());
        bit_eqs.push(eq);
    }
    let a_eq_b = mkAnd_vec(&node.getNodeManager(), &bit_eqs);
    bits.push(a_eq_b);
}

pub fn DefaultMultBB<T: BitblastBit>(node: &TNode, res: &mut Vec<T>, bb: &dyn TBitblaster<T>) {
    Assert!(res.is_empty() && node.getKind() == Kind::BITVECTOR_MULT);

    let mut newres: Vec<T> = Vec::new();
    bb.bbTerm(&node[0], res);
    let nm = node.getNodeManager();
    for i in 1..node.getNumChildren() {
        let mut current: Vec<T> = Vec::new();
        bb.bbTerm(&node[i], &mut current);
        newres.clear();
        // constructs a simple shift and add multiplier building the result
        // in res
        shiftAddMultiplier(&nm, res, &current, &mut newres);
        *res = newres.clone();
    }
}

pub fn DefaultAddBB<T: BitblastBit>(node: &TNode, res: &mut Vec<T>, bb: &dyn TBitblaster<T>) {
    Assert!(node.getKind() == Kind::BITVECTOR_ADD && res.is_empty());

    bb.bbTerm(&node[0], res);

    let mut newres: Vec<T> = Vec::new();

    let nm = node.getNodeManager();
    for i in 1..node.getNumChildren() {
        let mut current: Vec<T> = Vec::new();
        bb.bbTerm(&node[i], &mut current);
        newres.clear();
        rippleCarryAdder(res, &current, &mut newres, mkFalse::<T>(&nm));
        *res = newres.clone();
    }

    Assert!(res.len() == utils::getSize(node) as usize);
}

pub fn DefaultSubBB<T: BitblastBit>(node: &TNode, bits: &mut Vec<T>, bb: &dyn TBitblaster<T>) {
    Assert!(node.getKind() == Kind::BITVECTOR_SUB && node.getNumChildren() == 2 && bits.is_empty());

    let mut a: Vec<T> = Vec::new();
    let mut b: Vec<T> = Vec::new();
    bb.bbTerm(&node[0], &mut a);
    bb.bbTerm(&node[1], &mut b);
    Assert!(a.len() == b.len() && utils::getSize(node) as usize == a.len());

    // bvsub a b = adder(a, ~b, 1)
    let mut not_b: Vec<T> = Vec::new();
    negateBits(&b, &mut not_b);
    rippleCarryAdder(&a, &not_b, bits, mkTrue::<T>(&node.getNodeManager()));
}

pub fn DefaultNegBB<T: BitblastBit>(node: &TNode, bits: &mut Vec<T>, bb: &dyn TBitblaster<T>) {
    Assert!(node.getKind() == Kind::BITVECTOR_NEG);

    let mut a: Vec<T> = Vec::new();
    bb.bbTerm(&node[0], &mut a);
    Assert!(utils::getSize(node) as usize == a.len());

    let nm = node.getNodeManager();

    // -a = add(~a, 0, 1).
    let mut not_a: Vec<T> = Vec::new();
    negateBits(&a, &mut not_a);
    let mut zero: Vec<T> = Vec::new();
    makeZero(&nm, &mut zero, utils::getSize(node));

    rippleCarryAdder(&not_a, &zero, bits, mkTrue::<T>(&nm));
}

pub fn uDivModRec<T: BitblastBit>(
    nm: &crate::expr::node_manager::NodeManager,
    a: &[T],
    b: &[T],
    q: &mut Vec<T>,
    r: &mut Vec<T>,
    rec_width: u32,
) {
    Assert!(q.is_empty() && r.is_empty());

    if rec_width == 0 || isZero(nm, a) {
        makeZero(nm, q, a.len() as u32);
        makeZero(nm, r, a.len() as u32);
        return;
    }

    let mut q1: Vec<T> = Vec::new();
    let mut r1: Vec<T> = Vec::new();
    let mut a1: Vec<T> = a.to_vec();
    rshift(nm, &mut a1, 1);

    uDivModRec(nm, &a1, b, &mut q1, &mut r1, rec_width - 1);
    // shift the quotient and remainder (i.e. multiply by two) and add 1 to
    // remainder if a is odd
    lshift(nm, &mut q1, 1);
    lshift(nm, &mut r1, 1);

    // Use t_true to ensure deterministic node ID assignments
    let t_true = mkTrue::<T>(nm);
    let is_odd = mkIff(a[0].clone(), t_true.clone());
    let one_if_odd = mkIte(is_odd, t_true, mkFalse::<T>(nm));

    let mut zero: Vec<T> = Vec::new();
    makeZero(nm, &mut zero, b.len() as u32);

    let mut r1_shift_add: Vec<T> = Vec::new();
    // account for a being odd
    rippleCarryAdder(&r1, &zero, &mut r1_shift_add, one_if_odd);
    // now check if the remainder is greater than b
    let mut not_b: Vec<T> = Vec::new();
    negateBits(b, &mut not_b);
    let mut r_minus_b: Vec<T> = Vec::new();
    // use adder because we need r_minus_b anyway
    let co1 = rippleCarryAdder(&r1_shift_add, &not_b, &mut r_minus_b, mkTrue::<T>(nm));
    // sign is true if r1 < b
    let sign = mkNot(co1);

    q1[0] = mkIte(sign.clone(), q1[0].clone(), mkTrue::<T>(nm));

    // would be nice to have a high level ITE instead of bitwise
    for i in 0..a.len() {
        r1_shift_add[i] = mkIte(sign.clone(), r1_shift_add[i].clone(), r_minus_b[i].clone());
    }

    // check if a < b

    let mut a_minus_b: Vec<T> = Vec::new();
    let co2 = rippleCarryAdder(a, &not_b, &mut a_minus_b, mkTrue::<T>(nm));
    let a_lt_b = mkNot(co2);

    for i in 0..a.len() {
        let qval = mkIte(a_lt_b.clone(), mkFalse::<T>(nm), q1[i].clone());
        let rval = mkIte(a_lt_b.clone(), a[i].clone(), r1_shift_add[i].clone());
        q.push(qval);
        r.push(rval);
    }
}

pub fn UdivUremBB<T: BitblastBit>(
    node: &TNode,
    quot: &mut Vec<T>,
    rem: &mut Vec<T>,
    bb: &dyn TBitblaster<T>,
) {
    Assert!(quot.is_empty());
    Assert!(rem.is_empty());
    Assert!(node.getKind() == Kind::BITVECTOR_UDIV || node.getKind() == Kind::BITVECTOR_UREM);

    let mut a: Vec<T> = Vec::new();
    let mut b: Vec<T> = Vec::new();
    bb.bbTerm(&node[0], &mut a);
    bb.bbTerm(&node[1], &mut b);

    let nm = node.getNodeManager();

    uDivModRec(&nm, &a, &b, quot, rem, utils::getSize(node));
    // adding a special case for division by 0
    let mut iszero: Vec<T> = Vec::new();
    for bi in &b {
        iszero.push(mkIff(bi.clone(), mkFalse::<T>(&nm)));
    }
    let b_is_0 = mkAnd_vec(&nm, &iszero);

    for i in 0..quot.len() {
        quot[i] = mkIte(b_is_0.clone(), mkTrue::<T>(&nm), quot[i].clone()); // a udiv 0 is 11..11
        rem[i] = mkIte(b_is_0.clone(), a[i].clone(), rem[i].clone()); // a urem 0 is a
    }
}

pub fn DefaultUdivBB<T: BitblastBit>(node: &TNode, quot: &mut Vec<T>, bb: &dyn TBitblaster<T>) {
    Assert!(quot.is_empty());
    Assert!(node.getKind() == Kind::BITVECTOR_UDIV);

    let mut r: Vec<T> = Vec::new();
    UdivUremBB(node, quot, &mut r, bb);
}

pub fn DefaultUremBB<T: BitblastBit>(node: &TNode, rem: &mut Vec<T>, bb: &dyn TBitblaster<T>) {
    Assert!(rem.is_empty());
    Assert!(node.getKind() == Kind::BITVECTOR_UREM);

    let mut q: Vec<T> = Vec::new();
    UdivUremBB(node, &mut q, rem, bb);
}

/// eikon: `unsigned log2_size = std::ceil(log2((double)size))`.
fn ceilLog2(size: u32) -> u32 {
    (size as f64).log2().ceil() as u32
}

pub fn DefaultShlBB<T: BitblastBit>(node: &TNode, res: &mut Vec<T>, bb: &dyn TBitblaster<T>) {
    Assert!(node.getKind() == Kind::BITVECTOR_SHL && res.is_empty());
    let mut a: Vec<T> = Vec::new();
    let mut b: Vec<T> = Vec::new();
    bb.bbTerm(&node[0], &mut a);
    bb.bbTerm(&node[1], &mut b);

    let nm = node.getNodeManager();

    // check for b < log2(n)
    let size = utils::getSize(node);
    let log2_size = ceilLog2(size);
    let a_size: Node = utils::mkConst(&nm, size, size);

    let mut a_size_bits: Vec<T> = Vec::new();
    DefaultConstBB(&a_size, &mut a_size_bits, bb);
    let b_ult_a_size = uLessThanBB(&b, &a_size_bits, false);

    let mut prev_res: Vec<T>;
    *res = a.clone();
    // we only need to look at the bits bellow log2_a_size
    for s in 0..log2_size {
        // barrel shift stage: at each stage you can either shift by 2^s bits
        // or leave the previous stage untouched
        prev_res = res.clone();
        let threshold = 1usize << s;
        for i in 0..a.len() {
            if i < threshold {
                // if b[s] is true then we must have shifted by at least 2^b
                // bits so all bits bellow 2^s will be 0, otherwise just use
                // previous shift value
                res[i] = mkIte(
                    b[s as usize].clone(),
                    mkFalse::<T>(&nm),
                    prev_res[i].clone(),
                );
            } else {
                // if b[s]= 0, use previous value, otherwise shift by threshold
                // bits
                Assert!(i >= threshold);
                res[i] = mkIte(
                    b[s as usize].clone(),
                    prev_res[i - threshold].clone(),
                    prev_res[i].clone(),
                );
            }
        }
    }
    prev_res = res.clone();
    for i in 0..b.len() {
        // this is fine  because b_ult_a_size has been bit-blasted
        res[i] = mkIte(b_ult_a_size.clone(), prev_res[i].clone(), mkFalse::<T>(&nm));
    }
}

pub fn DefaultLshrBB<T: BitblastBit>(node: &TNode, res: &mut Vec<T>, bb: &dyn TBitblaster<T>) {
    Assert!(node.getKind() == Kind::BITVECTOR_LSHR && res.is_empty());
    let mut a: Vec<T> = Vec::new();
    let mut b: Vec<T> = Vec::new();
    bb.bbTerm(&node[0], &mut a);
    bb.bbTerm(&node[1], &mut b);

    let nm = node.getNodeManager();

    // check for b < log2(n)
    let size = utils::getSize(node);
    let log2_size = ceilLog2(size);
    let a_size: Node = utils::mkConst(&nm, size, size);

    let mut a_size_bits: Vec<T> = Vec::new();
    DefaultConstBB(&a_size, &mut a_size_bits, bb);
    let b_ult_a_size = uLessThanBB(&b, &a_size_bits, false);

    *res = a.clone();
    let mut prev_res: Vec<T>;

    for s in 0..log2_size {
        // barrel shift stage: at each stage you can either shift by 2^s bits
        // or leave the previous stage untouched
        prev_res = res.clone();
        let threshold = 1usize << s;
        for i in 0..a.len() {
            if i + threshold >= a.len() {
                // if b[s] is true then we must have shifted by at least 2^b
                // bits so all bits above 2^s will be 0, otherwise just use
                // previous shift value
                res[i] = mkIte(
                    b[s as usize].clone(),
                    mkFalse::<T>(&nm),
                    prev_res[i].clone(),
                );
            } else {
                // if b[s]= 0, use previous value, otherwise shift by threshold
                // bits
                Assert!(i + threshold < a.len());
                res[i] = mkIte(
                    mkNot(b[s as usize].clone()),
                    prev_res[i].clone(),
                    prev_res[i + threshold].clone(),
                );
            }
        }
    }

    prev_res = res.clone();
    for i in 0..b.len() {
        // this is fine  because b_ult_a_size has been bit-blasted
        res[i] = mkIte(b_ult_a_size.clone(), prev_res[i].clone(), mkFalse::<T>(&nm));
    }
}

pub fn DefaultAshrBB<T: BitblastBit>(node: &TNode, res: &mut Vec<T>, bb: &dyn TBitblaster<T>) {
    Assert!(node.getKind() == Kind::BITVECTOR_ASHR && res.is_empty());
    let mut a: Vec<T> = Vec::new();
    let mut b: Vec<T> = Vec::new();
    bb.bbTerm(&node[0], &mut a);
    bb.bbTerm(&node[1], &mut b);

    let nm = node.getNodeManager();

    //   check for b < n
    let size = utils::getSize(node);
    let log2_size = ceilLog2(size);
    let a_size: Node = utils::mkConst(&nm, size, size);

    let mut a_size_bits: Vec<T> = Vec::new();
    DefaultConstBB(&a_size, &mut a_size_bits, bb);
    let b_ult_a_size = uLessThanBB(&b, &a_size_bits, false);

    *res = a.clone();
    let sign_bit = a.last().expect("a bit-vector has a bit").clone();
    let mut prev_res: Vec<T>;

    for s in 0..log2_size {
        // barrel shift stage: at each stage you can either shift by 2^s bits
        // or leave the previous stage untouched
        prev_res = res.clone();
        let threshold = 1usize << s;
        for i in 0..a.len() {
            if i + threshold >= a.len() {
                // if b[s] is true then we must have shifted by at least 2^b
                // bits so all bits above 2^s will be the sign bit, otherwise
                // just use previous shift value
                res[i] = mkIte(b[s as usize].clone(), sign_bit.clone(), prev_res[i].clone());
            } else {
                // if b[s]= 0, use previous value, otherwise shift by threshold
                // bits
                Assert!(i + threshold < a.len());
                res[i] = mkIte(
                    mkNot(b[s as usize].clone()),
                    prev_res[i].clone(),
                    prev_res[i + threshold].clone(),
                );
            }
        }
    }

    prev_res = res.clone();
    for i in 0..b.len() {
        // this is fine  because b_ult_a_size has been bit-blasted
        res[i] = mkIte(b_ult_a_size.clone(), prev_res[i].clone(), sign_bit.clone());
    }
}

pub fn DefaultUltbvBB<T: BitblastBit>(node: &TNode, res: &mut Vec<T>, bb: &dyn TBitblaster<T>) {
    Assert!(node.getKind() == Kind::BITVECTOR_ULTBV);
    let mut a: Vec<T> = Vec::new();
    let mut b: Vec<T> = Vec::new();
    bb.bbTerm(&node[0], &mut a);
    bb.bbTerm(&node[1], &mut b);
    Assert!(a.len() == b.len());

    // construct bitwise comparison
    res.push(uLessThanBB(&a, &b, false));
}

pub fn DefaultSltbvBB<T: BitblastBit>(node: &TNode, res: &mut Vec<T>, bb: &dyn TBitblaster<T>) {
    Assert!(node.getKind() == Kind::BITVECTOR_SLTBV);
    let mut a: Vec<T> = Vec::new();
    let mut b: Vec<T> = Vec::new();
    bb.bbTerm(&node[0], &mut a);
    bb.bbTerm(&node[1], &mut b);
    Assert!(a.len() == b.len());

    // construct bitwise comparison
    res.push(sLessThanBB(&a, &b, false));
}

pub fn DefaultIteBB<T: BitblastBit>(node: &TNode, res: &mut Vec<T>, bb: &dyn TBitblaster<T>) {
    Assert!(node.getKind() == Kind::BITVECTOR_ITE);
    let mut cond: Vec<T> = Vec::new();
    let mut thenpart: Vec<T> = Vec::new();
    let mut elsepart: Vec<T> = Vec::new();
    bb.bbTerm(&node[0], &mut cond);
    bb.bbTerm(&node[1], &mut thenpart);
    bb.bbTerm(&node[2], &mut elsepart);

    Assert!(cond.len() == 1);
    Assert!(thenpart.len() == elsepart.len());

    for i in 0..thenpart.len() {
        // (~cond OR thenpart) AND (cond OR elsepart)
        res.push(mkAnd_list(&[
            mkOr(mkNot(cond[0].clone()), thenpart[i].clone()),
            mkOr(cond[0].clone(), elsepart[i].clone()),
        ]));
    }
}

pub fn DefaultExtractBB<T: BitblastBit>(node: &TNode, bits: &mut Vec<T>, bb: &dyn TBitblaster<T>) {
    Assert!(node.getKind() == Kind::BITVECTOR_EXTRACT);
    Assert!(bits.is_empty());

    let mut base_bits: Vec<T> = Vec::new();
    bb.bbTerm(&node[0], &mut base_bits);
    let high = utils::getExtractHigh(node);
    let low = utils::getExtractLow(node);

    for i in low..=high {
        bits.push(base_bits[i as usize].clone());
    }
    Assert!(bits.len() == (high - low + 1) as usize);
}

pub fn DefaultRepeatBB<T: BitblastBit>(
    _node: &TNode,
    _bits: &mut Vec<T>,
    _bb: &dyn TBitblaster<T>,
) {
    // this should be rewritten
    Unimplemented!();
}

pub fn DefaultZeroExtendBB<T: BitblastBit>(
    _node: &TNode,
    _res_bits: &mut Vec<T>,
    _bb: &dyn TBitblaster<T>,
) {
    // this should be rewritten
    Unimplemented!();
}

pub fn DefaultSignExtendBB<T: BitblastBit>(
    node: &TNode,
    res_bits: &mut Vec<T>,
    bb: &dyn TBitblaster<T>,
) {
    Assert!(node.getKind() == Kind::BITVECTOR_SIGN_EXTEND && res_bits.is_empty());

    let mut bits: Vec<T> = Vec::new();
    bb.bbTerm(&node[0], &mut bits);

    let sign_bit = bits.last().expect("a bit-vector has a bit").clone();
    let amount = utils::getSignExtendAmount(node);

    for b in &bits {
        res_bits.push(b.clone());
    }

    for _ in 0..amount {
        res_bits.push(sign_bit.clone());
    }

    Assert!(res_bits.len() == amount as usize + bits.len());
}

pub fn DefaultRotateRightBB<T: BitblastBit>(
    _node: &TNode,
    _res: &mut Vec<T>,
    _bb: &dyn TBitblaster<T>,
) {
    Unimplemented!();
}

pub fn DefaultRotateLeftBB<T: BitblastBit>(
    _node: &TNode,
    _bits: &mut Vec<T>,
    _bb: &dyn TBitblaster<T>,
) {
    Unimplemented!();
}
