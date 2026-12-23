//! Port of src/theory/arith/arith_msum.{h,cpp}.
//!
//! Monomial sums, coefficient construction, isolation and decomposition.
//! Null coefficients denote one; a null variable denotes the constant term.
//! The tracing-only debugPrintMonomialSum is omitted in the safe build.
//! The class is in namespace theory, despite its file's arith/ directory.

use super::arith_utilities as arith;
use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::{Assert, AssertEqual, Kind, Rational};
use std::collections::BTreeMap;
use std::collections::btree_map::Entry;

pub struct ArithMSum;

impl ArithMSum {
    pub fn getMonomial(n: &Node, c: &mut Node, v: &mut Node) -> bool {
        if n.getKind() == Kind::MULT && n.getNumChildren() == 2 && n[0].isConst() {
            *c = Node::from(&n[0]);
            *v = Node::from(&n[1]);
            return true;
        }
        false
    }

    pub fn getMonomial_msum(n: &Node, msum: &mut BTreeMap<Node, Node>) -> bool {
        if n.isConst() {
            if let Entry::Vacant(entry) = msum.entry(Node::null()) {
                entry.insert(n.clone());
                return true;
            }
        } else if n.getKind() == Kind::MULT && n.getNumChildren() == 2 && n[0].isConst() {
            if let Entry::Vacant(entry) = msum.entry(Node::from(&n[1])) {
                entry.insert(Node::from(&n[0]));
                return true;
            }
        } else if let Entry::Vacant(entry) = msum.entry(n.clone()) {
            entry.insert(Node::null());
            return true;
        }
        false
    }

    pub fn getMonomialSum(n: &Node, msum: &mut BTreeMap<Node, Node>) -> bool {
        if n.getKind() == Kind::ADD {
            for nc in n.begin() {
                if !Self::getMonomial_msum(&Node::from(nc), msum) {
                    return false;
                }
            }
            return true;
        }
        Self::getMonomial_msum(n, msum)
    }

    pub fn getMonomialSumLit(lit: &Node, msum: &mut BTreeMap<Node, Node>) -> bool {
        if (lit.getKind() == Kind::GEQ
            || (lit.getKind() == Kind::EQUAL && lit[0].getType(None).isRealOrInt()))
            && Self::getMonomialSum(&Node::from(&lit[0]), msum)
        {
            if lit[1].isConst() && lit[1].getConst::<Rational>().isZero() {
                return true;
            } else {
                let mut msum2 = BTreeMap::new();
                let nm = lit.getNodeManager();
                if Self::getMonomialSum(&Node::from(&lit[1]), &mut msum2) {
                    for (term, coeff) in &msum2 {
                        if let Some(left) = msum.get(term) {
                            let r1 = if left.isNull() {
                                Rational::from(1)
                            } else {
                                left.getConst::<Rational>().clone()
                            };
                            let r2 = if coeff.isNull() {
                                Rational::from(1)
                            } else {
                                coeff.getConst::<Rational>().clone()
                            };
                            msum.insert(term.clone(), nm.mkConstRealOrInt(&(r1 - r2)));
                        } else {
                            msum.insert(
                                term.clone(),
                                if coeff.isNull() {
                                    nm.mkConstInt(&Rational::from(-1))
                                } else {
                                    nm.mkConstRealOrInt(&(-&*coeff.getConst::<Rational>()))
                                },
                            );
                        }
                    }
                    return true;
                }
            }
        }
        false
    }

    pub fn mkNode(nm: &NodeManager, msum: &BTreeMap<Node, Node>) -> Node {
        let mut children = Vec::new();
        for (term, coeff) in msum {
            let m = if !term.isNull() {
                Self::mkCoeffTerm(coeff, term)
            } else {
                Assert!(!coeff.isNull());
                coeff.clone()
            };
            children.push(m);
        }
        if children.len() > 1 {
            nm.mkNode(Kind::ADD, children)
        } else if children.len() == 1 {
            children[0].clone()
        } else {
            nm.mkConstInt(&Rational::from(0))
        }
    }

    pub fn mkCoeffTerm(c: &Node, t: &Node) -> Node {
        if c.isNull() {
            return t.clone();
        }
        Assert!(c.isConst());
        let nm = t.getNodeManager();
        let r = c.getConst::<Rational>().clone();
        let tt = t.getType(None);
        if !r.isIntegral() && !tt.isReal() {
            Assert!(tt.isInteger());
            return nm.mkNode(Kind::MULT, (c, nm.mkNode(Kind::TO_REAL, t)));
        }
        nm.mkNode(
            Kind::MULT,
            (
                NodeManager::mkConstRealOrInt_type(&tt, &c.getConst::<Rational>()),
                t,
            ),
        )
    }

    /// Isolate a variable, returning its coefficient, other side and orientation.
    pub fn isolate(
        v: &Node,
        msum: &BTreeMap<Node, Node>,
        veq_c: &mut Node,
        val: &mut Node,
        k: Kind,
    ) -> i32 {
        Assert!(veq_c.isNull());
        if let Some(coeff) = msum.get(v) {
            let isReal = v.getType(None).isReal();
            let nm = v.getNodeManager();
            let mut children = Vec::new();
            let r = if coeff.isNull() {
                Rational::from(1)
            } else {
                coeff.getConst::<Rational>().clone()
            };
            if r.sgn() != 0 {
                let vtn = v.getType(None);
                for (term, coeff) in msum {
                    if term != v {
                        let mut m = if !term.isNull() {
                            Self::mkCoeffTerm(coeff, term)
                        } else {
                            coeff.clone()
                        };
                        if isReal && !m.getType(None).isReal() {
                            Assert!(m.getType(None).isInteger());
                            m = arith::castToReal(&nm, &m);
                        }
                        children.push(m);
                    }
                }
                *val = if children.len() > 1 {
                    nm.mkNode(Kind::ADD, children)
                } else if children.len() == 1 {
                    children[0].clone()
                } else {
                    NodeManager::mkConstRealOrInt_type(&v.getType(None), &Rational::from(0))
                };
                if !r.isOne() && !r.isNegativeOne() {
                    if vtn.isInteger() {
                        *veq_c = nm.mkConstRealOrInt(&r.abs());
                    } else {
                        *val = nm.mkNode(
                            Kind::MULT,
                            (&*val, nm.mkConstReal(&(Rational::from(1) / r.abs()))),
                        );
                    }
                }
                if r.sgn() == 1 {
                    *val = nm.mkNode(
                        Kind::MULT,
                        (
                            NodeManager::mkConstRealOrInt_type(
                                &val.getType(None),
                                &Rational::from(-1),
                            ),
                            &*val,
                        ),
                    );
                }
                return if r.sgn() == 1 || k == Kind::EQUAL {
                    1
                } else {
                    -1
                };
            }
        }
        0
    }

    /// The literal-producing overload, with C++'s default doCoeff=false.
    ///
    /// This function returns 0 indicating a failure if msum does not contain
    /// a (non-zero) monomial having variable v, or if veq_c must be non-null
    /// for an integer constraint and doCoeff is false. It also returns 0 if k
    /// is EQUAL, ([veq_c] * v) has integer type and val would have real type,
    /// since an equality of the above form would then require rounding val to
    /// an integer, which in general does not give a literal equivalent to
    /// ([msum] = 0). The other isolate method may be used in this case to
    /// obtain the solved form of v.
    pub fn isolate_literal(
        v: &Node,
        msum: &BTreeMap<Node, Node>,
        veq: &mut Node,
        k: Kind,
        doCoeff: Option<bool>,
    ) -> i32 {
        let mut veq_c = Node::null();
        let mut val = Node::null();
        let ires = Self::isolate(v, msum, &mut veq_c, &mut val, k);
        if ires != 0 {
            let nm = v.getNodeManager();
            let mut vc = v.clone();
            if !veq_c.isNull() {
                if doCoeff.unwrap_or(false) {
                    vc = nm.mkNode(Kind::MULT, (&veq_c, &vc));
                } else {
                    return 0;
                }
            }
            let inOrder = ires == 1;
            if k == Kind::EQUAL {
                let vci = vc.getType(None).isInteger();
                let vi = val.getType(None).isInteger();
                if !vci && vi {
                    val = nm.mkNode(Kind::TO_REAL, &val);
                } else if vci && !vi {
                    // Since val has real type, an equality of the required
                    // form would require rounding val to an integer. However,
                    // (= vc (to_int val)) is weaker than ([msum] = 0) when val
                    // is not integral, e.g. when val is (- r s) for reals r
                    // and s. Hence, we fail.
                    return 0;
                }
                AssertEqual!(val.getType(None), vc.getType(None));
            }
            *veq = nm.mkNode(k, if inOrder { (&vc, &val) } else { (&val, &vc) });
        }
        ires
    }

    pub fn solveEqualityFor(lit: &Node, v: &Node) -> Node {
        Assert!(lit.getKind() == Kind::EQUAL);
        let tn = lit[0].getType(None);
        for r in 0..2 {
            if lit[r] == **v {
                return Node::from(&lit[1 - r]);
            }
        }
        if tn.isRealOrInt() {
            let mut msum = BTreeMap::new();
            if Self::getMonomialSumLit(lit, &mut msum) {
                let mut val = Node::null();
                let mut veqc = Node::null();
                if Self::isolate(v, &msum, &mut veqc, &mut val, Kind::EQUAL) != 0 && veqc.isNull() {
                    return val;
                }
            }
        }
        Node::null()
    }

    pub fn decompose(n: &Node, v: &Node, coeff: &mut Node, rem: &mut Node) -> bool {
        let mut msum = BTreeMap::new();
        if Self::getMonomialSum(n, &mut msum)
            && let Some(c) = msum.remove(v)
        {
            *coeff = c;
            *rem = Self::mkNode(&n.getNodeManager(), &msum);
            return true;
        }
        false
    }
}
