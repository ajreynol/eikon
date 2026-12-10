//! Port of src/theory/arith/arith_poly_norm.{h,cpp}.
//!
//! Arithmetic and bit-vector polynomial normalization, including relation
//! scaling and the node-attribute cache. Tracing is omitted in the safe build.

use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::theory::bv::utils;
use crate::util::hash::HashMap;
use crate::{Assert, BitVector, Integer, Kind, Rational, Unhandled, attribute};
use std::collections::BTreeMap;

/// A utility class for polynomial normalization.
#[derive(Clone, Default)]
pub struct PolyNorm {
    d_polyNorm: BTreeMap<Node, Rational>,
}

impl PolyNorm {
    /// Add x*c; null x denotes the constant monomial.
    pub fn addMonomial(&mut self, x: &TNode, c: &Rational, isNeg: Option<bool>) {
        if c.sgn() == 0 {
            return;
        }
        let c = if isNeg.unwrap_or(false) {
            -c
        } else {
            c.clone()
        };
        let x = Node::from(x);
        if let Some(prev) = self.d_polyNorm.get(&x) {
            let res = prev + &c;
            if res.sgn() == 0 {
                self.d_polyNorm.remove(&x);
            } else {
                self.d_polyNorm.insert(x, res);
            }
        } else {
            self.d_polyNorm.insert(x, c);
        }
    }

    pub fn multiplyMonomial(&mut self, x: &TNode, c: &Rational) {
        Assert!(c.sgn() != 0);
        if x.isNull() {
            for value in self.d_polyNorm.values_mut() {
                *value *= c;
            }
        } else {
            let ptmp = std::mem::take(&mut self.d_polyNorm);
            for (term, coeff) in &ptmp {
                let newM = Self::multMonoVar(term, x);
                self.d_polyNorm.insert(newM, coeff * c);
            }
        }
    }

    pub fn mulCoeffs(&mut self, c: &Rational) {
        if c.sgn() == 0 {
            self.d_polyNorm.clear();
            return;
        }
        for value in self.d_polyNorm.values_mut() {
            *value *= c;
        }
    }

    pub fn modCoeffs(&mut self, c: &Rational) {
        Assert!(c.sgn() != 0);
        Assert!(c.isIntegral());
        let ci = c.getNumerator();
        let mut zeroes = Vec::new();
        for (term, coeff) in &mut self.d_polyNorm {
            Assert!(coeff.isIntegral());
            *coeff = Rational::from(coeff.getNumerator().euclidianDivideRemainder(&ci));
            if coeff.sgn() == 0 {
                zeroes.push(term.clone());
            }
        }
        for z in &zeroes {
            self.d_polyNorm.remove(z);
        }
        // libc++ destroys the vector from the back, after all map erasures.
        while zeroes.pop().is_some() {}
    }

    pub fn add(&mut self, p: &PolyNorm) {
        for (term, coeff) in &p.d_polyNorm {
            self.addMonomial(term, coeff, None);
        }
    }

    pub fn subtract(&mut self, p: &PolyNorm) {
        for (term, coeff) in &p.d_polyNorm {
            self.addMonomial(term, coeff, Some(true));
        }
    }

    pub fn multiply(&mut self, p: &PolyNorm) {
        if p.d_polyNorm.len() == 1 {
            for (term, coeff) in &p.d_polyNorm {
                self.multiplyMonomial(term, coeff);
            }
        } else {
            let ptmp = std::mem::take(&mut self.d_polyNorm);
            for (term, coeff) in &p.d_polyNorm {
                let mut pbase = Self {
                    d_polyNorm: ptmp.clone(),
                };
                pbase.multiplyMonomial(term, coeff);
                self.add(&pbase);
            }
        }
    }

    pub fn clear(&mut self) {
        self.d_polyNorm.clear();
    }

    pub fn empty(&self) -> bool {
        self.d_polyNorm.is_empty()
    }

    pub fn isEqual(&self, p: &PolyNorm) -> bool {
        if self.d_polyNorm.len() != p.d_polyNorm.len() {
            return false;
        }
        for (term, coeff) in &self.d_polyNorm {
            Assert!(coeff.sgn() != 0);
            if p.d_polyNorm.get(term) != Some(coeff) {
                return false;
            }
        }
        true
    }

    pub fn isConstant(&self, c: &mut Rational) -> bool {
        if self.d_polyNorm.is_empty() {
            *c = Rational::from(0);
            return true;
        }
        if self.d_polyNorm.len() == 1 {
            let (term, coeff) = self.d_polyNorm.first_key_value().unwrap();
            if term.isNull() {
                *c = coeff.clone();
                return true;
            }
        }
        false
    }

    pub fn isEqualMod(&self, p: &PolyNorm, c: &mut Rational) -> bool {
        if self.d_polyNorm.len() != p.d_polyNorm.len() {
            return false;
        }
        let mut firstTime = true;
        *c = Rational::from(1);
        for (term, coeff) in &self.d_polyNorm {
            Assert!(coeff.sgn() != 0);
            let Some(other) = p.d_polyNorm.get(term) else {
                return false;
            };
            if firstTime {
                *c = coeff / other;
                firstTime = false;
            } else if coeff / other != *c {
                return false;
            }
        }
        true
    }

    pub fn toNode(&self, tn: &TypeNode) -> Node {
        let mut sum = Vec::new();
        let nm = tn.getNodeManager();
        let isArith = tn.isInteger() || tn.isReal();
        let isBv = tn.isBitVector();
        let (multKind, addKind, one) = if isArith {
            (
                Kind::MULT,
                Kind::ADD,
                NodeManager::mkConstRealOrInt_type(tn, &Rational::from(1)),
            )
        } else if isBv {
            (
                Kind::BITVECTOR_MULT,
                Kind::BITVECTOR_ADD,
                utils::mkOne(&nm, tn.getBitVectorSize()),
            )
        } else {
            return Node::null();
        };
        for (term, value) in &self.d_polyNorm {
            let coeff = if isArith {
                NodeManager::mkConstRealOrInt_type(tn, value)
            } else {
                Assert!(isBv);
                nm.mkConst(&BitVector::new(tn.getBitVectorSize(), value.getNumerator()))
            };
            if term.isNull() {
                sum.push(coeff);
                continue;
            }
            let t = if term.getKind() == Kind::SEXPR {
                nm.mkNode(multKind, term.begin().map(Node::from).collect::<Vec<_>>())
            } else {
                term.clone()
            };
            if coeff == one {
                sum.push(t);
            } else {
                // cvc5 drops TO_REAL while normalizing, but its assertion
                // rejects the resulting Int monomial in a Real polynomial.
                // See "Polynomial normalization rejects Int monomials in
                // Real polynomials" in cvc5-changes.md. Arithmetic MULT
                // permits this Int-to-Real promotion.
                Assert!(
                    t.getType(None).isComparableTo(tn)
                        || (tn.isReal() && t.getType(None).isInteger())
                );
                sum.push(nm.mkNode(multKind, (&coeff, &t)));
            }
        }
        if sum.len() == 1 {
            return sum[0].clone();
        }
        if sum.is_empty() {
            return if isArith {
                NodeManager::mkConstRealOrInt_type(tn, &Rational::from(0))
            } else {
                Assert!(isBv);
                utils::mkZero(&nm, tn.getBitVectorSize())
            };
        }
        sum.sort();
        nm.mkNode(addKind, sum)
    }

    fn multMonoVar(m1: &TNode, m2: &TNode) -> Node {
        let mut vars = Self::getMonoVars(m1);
        vars.extend(Self::getMonoVars(m2));
        if vars.is_empty() {
            return Node::null();
        } else if vars.len() == 1 {
            return Node::from(&vars[0]);
        }
        vars.sort();
        m2.getNodeManager().mkNode(Kind::SEXPR, vars)
    }

    fn getMonoVars(m: &TNode) -> Vec<TNode> {
        let mut vars = Vec::new();
        if !m.isNull() {
            let k = m.getKind();
            Assert!(k != Kind::CONST_RATIONAL && k != Kind::CONST_INTEGER);
            if k == Kind::SEXPR {
                vars.extend(m.begin().cloned());
            } else {
                vars.push(m.clone());
            }
        }
        vars
    }

    pub fn mkPolyNorm(n: &TNode) -> PolyNorm {
        let one = Rational::from(1);
        let null = Node::null();
        let mut visited: HashMap<TNode, PolyNorm> = HashMap::default();
        let mut visit = vec![n.clone()];
        while let Some(cur) = visit.last().cloned() {
            let k = cur.getKind();
            if !visited.contains_key(&cur) {
                if matches!(k, Kind::CONST_RATIONAL | Kind::CONST_INTEGER) {
                    let r = cur.getConst::<Rational>().clone();
                    visited.entry(cur).or_default().addMonomial(&null, &r, None);
                    visit.pop();
                    continue;
                } else if k == Kind::CONST_BITVECTOR {
                    let bv = cur.getConst::<BitVector>().clone();
                    visited.entry(cur).or_default().addMonomial(
                        &null,
                        &Rational::from(bv.getValue().clone()),
                        None,
                    );
                    visit.pop();
                    continue;
                } else if matches!(
                    k,
                    Kind::ADD
                        | Kind::SUB
                        | Kind::NEG
                        | Kind::MULT
                        | Kind::NONLINEAR_MULT
                        | Kind::TO_REAL
                        | Kind::BITVECTOR_ADD
                        | Kind::BITVECTOR_SUB
                        | Kind::BITVECTOR_NEG
                        | Kind::BITVECTOR_MULT
                ) {
                    visited.insert(cur.clone(), Self::default());
                    visit.extend(cur.begin().cloned());
                    continue;
                } else if matches!(k, Kind::DIVISION | Kind::DIVISION_TOTAL)
                    && cur[1].isConst()
                    && cur[1].getConst::<Rational>().sgn() != 0
                {
                    visited.insert(cur.clone(), Self::default());
                    visit.push(cur[0].clone());
                    continue;
                }
                visited
                    .entry(cur.clone())
                    .or_default()
                    .addMonomial(&cur, &one, None);
                visit.pop();
                continue;
            }
            visit.pop();
            if visited[&cur].empty() {
                // Build beside the visited table so child polynomials can be
                // borrowed while constructing the result in safe Rust.
                let mut ret = Self::default();
                match k {
                    Kind::ADD
                    | Kind::SUB
                    | Kind::NEG
                    | Kind::MULT
                    | Kind::NONLINEAR_MULT
                    | Kind::TO_REAL
                    | Kind::BITVECTOR_ADD
                    | Kind::BITVECTOR_SUB
                    | Kind::BITVECTOR_NEG
                    | Kind::BITVECTOR_MULT => {
                        for (i, child) in cur.begin().enumerate() {
                            Assert!(visited.contains_key(child));
                            let p = &visited[child];
                            if (matches!(k, Kind::SUB | Kind::BITVECTOR_SUB) && i == 1)
                                || matches!(k, Kind::NEG | Kind::BITVECTOR_NEG)
                            {
                                ret.subtract(p);
                            } else if i > 0
                                && matches!(
                                    k,
                                    Kind::MULT | Kind::NONLINEAR_MULT | Kind::BITVECTOR_MULT
                                )
                            {
                                ret.multiply(p);
                            } else {
                                ret.add(p);
                            }
                        }
                    }
                    Kind::DIVISION | Kind::DIVISION_TOTAL => {
                        Assert!(visited.contains_key(&cur[0]));
                        ret.add(&visited[&cur[0]]);
                        Assert!(cur[1].isConst());
                        let invc = cur[1].getConst::<Rational>().inverse();
                        ret.multiplyMonomial(&TNode::null(), &invc);
                    }
                    Kind::CONST_RATIONAL | Kind::CONST_INTEGER | Kind::CONST_BITVECTOR => {}
                    _ => Unhandled!("Unhandled polynomial operation {:?}", cur),
                }
                visited.insert(cur, ret);
            }
        }
        Assert!(visited.contains_key(n));
        visited[n].clone()
    }

    pub fn isArithPolyNorm(a: &TNode, b: &TNode) -> bool {
        let at = a.getType(None);
        Assert!(!at.isBoolean());
        if a == b {
            return true;
        }
        let mut pa = Self::mkPolyNorm(a);
        let mut pb = Self::mkPolyNorm(b);
        Self::areEqualPolyNormTyped(&at, &mut pa, &mut pb)
    }

    fn areEqualPolyNormTyped(t: &TypeNode, pa: &mut PolyNorm, pb: &mut PolyNorm) -> bool {
        if t.isBitVector() {
            let w = Rational::from(Integer::from(2).pow(t.getBitVectorSize()));
            pa.modCoeffs(&w);
            pb.modCoeffs(&w);
        }
        pa.isEqual(pb)
    }

    pub fn isArithPolyNormRel(a: &TNode, b: &TNode, ca: &mut Rational, cb: &mut Rational) -> bool {
        Assert!(a.getType(None).isBoolean());
        if a == b {
            *ca = Rational::from(1);
            *cb = Rational::from(1);
            return true;
        }
        let k = a.getKind();
        if b.getKind() != k {
            return false;
        }
        let mut eqtn = TypeNode::null();
        if k == Kind::EQUAL {
            Assert!(a[0].getType(None).isComparableTo(&a[1].getType(None)));
            Assert!(b[0].getType(None).isComparableTo(&b[1].getType(None)));
            eqtn = a[0].getType(None).leastUpperBound(&a[1].getType(None));
            let eqtn2 = b[0].getType(None).leastUpperBound(&b[1].getType(None));
            if eqtn.isRealOrInt() {
                if !eqtn2.isRealOrInt() {
                    return false;
                }
            } else {
                eqtn = eqtn.leastUpperBound(&eqtn2);
                if !eqtn.isBitVector() {
                    return false;
                }
            }
        } else if !matches!(k, Kind::GEQ | Kind::LEQ | Kind::GT | Kind::LT) {
            return false;
        }
        let mut pa = Self::mkDiff(&a[0], &a[1]);
        let mut pb = Self::mkDiff(&b[0], &b[1]);
        if k == Kind::EQUAL && !eqtn.isRealOrInt() {
            Assert!(eqtn.isBitVector());
            *ca = Rational::from(1);
            *cb = Rational::from(1);
            for (term, coeff) in &pa.d_polyNorm {
                let Some(other) = pb.d_polyNorm.get(term) else {
                    return false;
                };
                let oddA = coeff.getNumerator().testBit(0);
                let oddB = other.getNumerator().testBit(0);
                if oddA != oddB {
                    return false;
                } else if oddA && oddB {
                    let w = Integer::from(2).pow(eqtn.getBitVectorSize());
                    let ai = coeff.getNumerator().euclidianDivideRemainder(&w);
                    let bi = other.getNumerator().euclidianDivideRemainder(&w);
                    if ai != bi {
                        *ca = Rational::from(bi);
                        *cb = Rational::from(ai);
                    }
                    break;
                }
            }
            pa.mulCoeffs(ca);
            pb.mulCoeffs(cb);
            return Self::areEqualPolyNormTyped(&eqtn, &mut pa, &mut pb);
        }
        *ca = pb
            .d_polyNorm
            .first_key_value()
            .map_or_else(|| Rational::from(1), |(_, c)| c.clone());
        *cb = pa
            .d_polyNorm
            .first_key_value()
            .map_or_else(|| Rational::from(1), |(_, c)| c.clone());
        pa.mulCoeffs(ca);
        pb.mulCoeffs(cb);
        if !pa.isEqual(&pb) {
            return false;
        }
        Assert!(ca.sgn() != 0);
        Assert!(cb.sgn() != 0);
        k == Kind::EQUAL || ca.sgn() == cb.sgn()
    }

    pub fn getArithPolyNormRelPremise(a: &TNode, b: &TNode, rx: &Rational, ry: &Rational) -> Node {
        let nm = a.getNodeManager();
        let (lhs, rhs) = if a[0].getType(None).isBitVector() {
            let wa = a[0].getType(None).getBitVectorSize();
            let wb = b[0].getType(None).getBitVectorSize();
            let cx = nm.mkConst(&BitVector::new(wa, rx.getNumerator()));
            let cy = nm.mkConst(&BitVector::new(wb, ry.getNumerator()));
            let x = nm.mkNode(Kind::BITVECTOR_SUB, (&a[0], &a[1]));
            let y = nm.mkNode(Kind::BITVECTOR_SUB, (&b[0], &b[1]));
            (
                nm.mkNode(Kind::BITVECTOR_MULT, (&cx, &x)),
                nm.mkNode(Kind::BITVECTOR_MULT, (&cy, &y)),
            )
        } else {
            let mut x = nm.mkNode(Kind::SUB, (&a[0], &a[1]));
            let mut y = nm.mkNode(Kind::SUB, (&b[0], &b[1]));
            let (cx, cy) = if x.getType(None).isInteger() && y.getType(None).isInteger() {
                (nm.mkConstInt(rx), nm.mkConstInt(ry))
            } else {
                let cx = nm.mkConstReal(rx);
                let cy = nm.mkConstReal(ry);
                if x.getType(None).isInteger() {
                    x = nm.mkNode(Kind::TO_REAL, x);
                }
                if y.getType(None).isInteger() {
                    y = nm.mkNode(Kind::TO_REAL, y);
                }
                (cx, cy)
            };
            (
                nm.mkNode(Kind::MULT, (&cx, &x)),
                nm.mkNode(Kind::MULT, (&cy, &y)),
            )
        };
        lhs.eqNode(&rhs)
    }

    fn mkDiff(a: &TNode, b: &TNode) -> PolyNorm {
        let mut pa = Self::mkPolyNorm(a);
        let pb = Self::mkPolyNorm(b);
        pa.subtract(&pb);
        pa
    }
}

struct ArithPolyNormTag;
attribute!(ArithPolyNormAttr = Attribute<ArithPolyNormTag, Node>);

impl PolyNorm {
    pub fn getPolyNorm(a: &Node) -> Node {
        let apna = ArithPolyNormAttr;
        let mut an = a.getAttribute(apna);
        if an.isNull() {
            let pa = Self::mkPolyNorm(a);
            an = pa.toNode(&a.getType(None));
            if an.isNull() {
                a.setAttribute(apna, a.clone());
                return a.clone();
            } else {
                a.setAttribute(apna, an.clone());
                if *a != an {
                    an.setAttribute(apna, an.clone());
                }
            }
        }
        an
    }
}
