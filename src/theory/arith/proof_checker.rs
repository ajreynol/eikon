//! Port of src/theory/arith/proof_checker.{h,cpp}.
//!
//! Arithmetic proof checker utility.
//!
//! eikon leaves out the checkers that safe mode excludes (docs/porting.md,
//! "Safe mode decides the scope"): POW2 (`d_pow2Checker`), whose rules only
//! the POW2 solver uses, transcendental (`d_trChecker`) and coverings
//! (`d_covChecker`, libpoly builds only). Tracing is not ported. These rule conclusions do not
//! authorize an eikon unsat result.

use std::collections::BTreeSet;
use std::rc::Rc;

use crate::expr::node::{Node, TNode};
use crate::expr::node_builder::NodeBuilder;
use crate::expr::node_manager::NodeManager;
use crate::proof::proof_checker::ProofChecker;
use crate::proof::proof_rule_checker::{ProofRuleChecker, ProofRuleChecker_data};
use crate::theory::arith::arith_poly_norm::PolyNorm;
use crate::theory::arith::arith_utilities::{
    greatestIntLessThan, leastIntGreaterThan, negateProofLiteral, reverseRelationKind,
};
use crate::theory::arith::nl::ext::proof_checker::ExtProofRuleChecker;
use crate::theory::arith::operator_elim::OperatorElim;
use crate::{Assert, Kind, ProofRule, Rational};

/// A checker for arithmetic reasoning in proofs
pub struct ArithProofRuleChecker {
    base: ProofRuleChecker_data,
    /// extended rules
    d_extChecker: Rc<ExtProofRuleChecker>,
}

impl ArithProofRuleChecker {
    pub fn new(nm: &NodeManager) -> Self {
        Self {
            base: ProofRuleChecker_data::new(nm),
            d_extChecker: Rc::new(ExtProofRuleChecker::new(nm)),
        }
    }
}

impl ProofRuleChecker for ArithProofRuleChecker {
    fn ProofRuleChecker_data(&self) -> &ProofRuleChecker_data {
        &self.base
    }

    /// Register all rules owned by this rule checker into pc.
    fn registerTo(self: Rc<Self>, pc: &ProofChecker) {
        use ProofRule::*;
        for id in [
            MACRO_ARITH_SCALE_SUM_UB,
            ARITH_SUM_UB,
            ARITH_TRICHOTOMY,
            INT_TIGHT_UB,
            INT_TIGHT_LB,
            ARITH_REDUCTION,
            ARITH_MULT_POS,
            ARITH_MULT_NEG,
            ARITH_POLY_NORM,
            ARITH_POLY_NORM_REL,
        ] {
            pc.registerChecker(id, Some(self.clone()));
        }
        // register the extended proof checkers
        self.d_extChecker.clone().registerTo(pc);
        // eikon: cvc5 also registers the POW2, transcendental and coverings
        // checkers here (see the header).
    }

    /// Return the conclusion of the given proof step, or null if it is
    /// invalid
    fn checkInternal(&self, id: ProofRule, children: &[Node], args: &[Node]) -> Node {
        let nm = self.nodeManager();
        match id {
            ProofRule::ARITH_MULT_POS => {
                Assert!(children.is_empty());
                Assert!(args.len() == 2);
                let mult = &args[0];
                let rel = args[1].getKind();
                Assert!(matches!(
                    rel,
                    Kind::EQUAL | Kind::LT | Kind::LEQ | Kind::GT | Kind::GEQ
                ));
                let lhs = &args[1][0];
                let rhs = &args[1][1];
                let zero =
                    NodeManager::mkConstRealOrInt_type(&mult.getType(None), &Rational::from(0));
                nm.mkNode(
                    Kind::IMPLIES,
                    (
                        &nm.mkAnd(&[nm.mkNode(Kind::GT, (mult, &zero)), args[1].clone()]),
                        &nm.mkNode(
                            rel,
                            (
                                &nm.mkNode(Kind::MULT, (mult, lhs)),
                                &nm.mkNode(Kind::MULT, (mult, rhs)),
                            ),
                        ),
                    ),
                )
            }
            ProofRule::ARITH_MULT_NEG => {
                Assert!(children.is_empty());
                Assert!(args.len() == 2);
                let mult = &args[0];
                let rel = args[1].getKind();
                Assert!(matches!(
                    rel,
                    Kind::EQUAL | Kind::LT | Kind::LEQ | Kind::GT | Kind::GEQ
                ));
                let rel_inv = reverseRelationKind(rel);
                let lhs = &args[1][0];
                let rhs = &args[1][1];
                let zero =
                    NodeManager::mkConstRealOrInt_type(&mult.getType(None), &Rational::from(0));
                nm.mkNode(
                    Kind::IMPLIES,
                    (
                        &nm.mkAnd(&[nm.mkNode(Kind::LT, (mult, &zero)), args[1].clone()]),
                        &nm.mkNode(
                            rel_inv,
                            (
                                &nm.mkNode(Kind::MULT, (mult, lhs)),
                                &nm.mkNode(Kind::MULT, (mult, rhs)),
                            ),
                        ),
                    ),
                )
            }
            ProofRule::ARITH_SUM_UB => {
                if children.len() < 2 {
                    return Node::null();
                }

                // Whether a strict inequality is in the sum.
                let mut strict = false;
                let mut leftSum = NodeBuilder::new(nm, Some(Kind::ADD));
                let mut rightSum = NodeBuilder::new(nm, Some(Kind::ADD));
                for child in children {
                    // Adjust strictness
                    match child.getKind() {
                        Kind::LT => {
                            strict = true;
                        }
                        Kind::LEQ | Kind::EQUAL => {}
                        _ => {
                            return Node::null();
                        }
                    }
                    leftSum <<= &child[0];
                    rightSum <<= &child[1];
                }
                nm.mkNode(
                    if strict { Kind::LT } else { Kind::LEQ },
                    (&leftSum.constructNode(), &rightSum.constructNode()),
                )
            }
            ProofRule::MACRO_ARITH_SCALE_SUM_UB => {
                //================================================= Arithmetic rules
                // ======== Adding Inequalities
                // Note: an ArithLiteral is a term of the form (>< poly const)
                // where
                //   >< is >=, >, ==, <, <=, or not(== ...).
                //   poly is a polynomial
                //   const is a rational constant

                // Children: (P1:l1, ..., Pn:ln)
                //           where each li is an ArithLiteral
                //           not(= ...) is dis-allowed!
                //
                // Arguments: (k1, ..., kn), non-zero reals
                // ---------------------
                // Conclusion: (>< t1 t2)
                //    where >< is the fusion of the combination of the ><i,
                //    (flipping each it its ki is negative). >< is always one
                //    of <, <= NB: this implies that lower bounds must have
                //    negative ki, and upper bounds must have positive ki.
                //    t1 is the sum of the scaled polynomials (k_1 * poly_1 +
                //    ... + k_n * poly_n) t2 is the sum of the scaled
                //    constants (k_1 * const_1 + ... + k_n * const_n)
                Assert!(children.len() == args.len());
                if children.len() < 2 {
                    return Node::null();
                }

                // Whether a strict inequality is in the sum.
                let mut strict = false;
                let mut leftSum = NodeBuilder::new(nm, Some(Kind::ADD));
                let mut rightSum = NodeBuilder::new(nm, Some(Kind::ADD));
                for (child, arg) in children.iter().zip(args) {
                    let scalar = arg.getConst::<Rational>().clone();
                    if scalar == 0 {
                        return Node::null();
                    }

                    // Adjust strictness
                    match child.getKind() {
                        Kind::GT | Kind::LT => {
                            strict = true;
                        }
                        // eikon: cvc5 only traces other kinds here.
                        _ => {}
                    }
                    // check for spurious mixed arithmetic
                    if child[0].getType(None).isReal() || child[1].getType(None).isReal() {
                        if arg.getType(None).isInteger() {
                            // Should use real for predicates over reals. This
                            // is only necessary for avoiding spurious usage of
                            // mixed arithmetic, but we check here to be
                            // pedantic.
                            return Node::null();
                        }
                    } else if arg.getType(None).isReal() && scalar.isIntegral() {
                        // conversely, don't use (integral) real for integer
                        // relation.
                        return Node::null();
                    }
                    // Check sign
                    match child.getKind() {
                        Kind::GT | Kind::GEQ if scalar > 0 => {
                            return Node::null();
                        }
                        Kind::LEQ | Kind::LT if scalar < 0 => {
                            return Node::null();
                        }
                        // eikon: cvc5 only traces other kinds here.
                        _ => {}
                    }
                    // if multiplying by one, don't introduce MULT
                    if scalar == 1 {
                        leftSum <<= &child[0];
                        rightSum <<= &child[1];
                    } else {
                        leftSum <<= &nm.mkNode(Kind::MULT, (arg, &child[0]));
                        rightSum <<= &nm.mkNode(Kind::MULT, (arg, &child[1]));
                    }
                }
                nm.mkNode(
                    if strict { Kind::LT } else { Kind::LEQ },
                    (&leftSum.constructNode(), &rightSum.constructNode()),
                )
            }
            ProofRule::INT_TIGHT_LB => {
                // Children: (P:(> i c))
                //         where i has integer type.
                // Arguments: none
                // ---------------------
                // Conclusion: (>= i leastIntGreaterThan(c)})
                if children.len() != 1
                    || (children[0].getKind() != Kind::GT && children[0].getKind() != Kind::GEQ)
                    || !children[0][0].getType(None).isInteger()
                    || !children[0][1].isConst()
                {
                    Node::null()
                } else {
                    let originalBound = children[0][1].getConst::<Rational>().clone();
                    let newBound = leastIntGreaterThan(&originalBound);
                    let rational = nm.mkConstInt(&newBound);
                    nm.mkNode(Kind::GEQ, (&children[0][0], &rational))
                }
            }
            ProofRule::INT_TIGHT_UB => {
                // ======== Tightening Strict Integer Upper Bounds
                // Children: (P:(< i c))
                //         where i has integer type.
                // Arguments: none
                // ---------------------
                // Conclusion: (<= i greatestIntLessThan(c)})
                if children.len() != 1
                    || (children[0].getKind() != Kind::LT && children[0].getKind() != Kind::LEQ)
                    || !children[0][0].getType(None).isInteger()
                    || !children[0][1].isConst()
                {
                    Node::null()
                } else {
                    let originalBound = children[0][1].getConst::<Rational>().clone();
                    let newBound = greatestIntLessThan(&originalBound);
                    let rational = nm.mkConstInt(&newBound);
                    nm.mkNode(Kind::LEQ, (&children[0][0], &rational))
                }
            }
            ProofRule::ARITH_TRICHOTOMY => {
                let a = negateProofLiteral(&TNode::from(&children[0]));
                let b = negateProofLiteral(&TNode::from(&children[1]));
                if a[0] == b[0] && a[1] == b[1] {
                    let mut cmps = BTreeSet::new();
                    cmps.insert(a.getKind());
                    cmps.insert(b.getKind());
                    let mut retk = Kind::UNDEFINED_KIND;
                    if !cmps.contains(&Kind::EQUAL) {
                        retk = Kind::EQUAL;
                    }
                    if !cmps.contains(&Kind::GT) {
                        if retk != Kind::UNDEFINED_KIND {
                            return Node::null();
                        }
                        retk = Kind::GT;
                    }
                    if !cmps.contains(&Kind::LT) {
                        if retk != Kind::UNDEFINED_KIND {
                            return Node::null();
                        }
                        retk = Kind::LT;
                    }
                    nm.mkNode(retk, (&a[0], &a[1]))
                } else {
                    Node::null()
                }
            }
            ProofRule::ARITH_REDUCTION => {
                Assert!(children.is_empty());
                Assert!(args.len() == 1);
                OperatorElim::getAxiomFor(nm, &args[0])
            }
            ProofRule::ARITH_POLY_NORM => {
                Assert!(children.is_empty());
                Assert!(args.len() == 1);
                if args[0].getKind() != Kind::EQUAL || !args[0][0].getType(None).isRealOrInt() {
                    return Node::null();
                }
                if !PolyNorm::isArithPolyNorm(&args[0][0], &args[0][1]) {
                    return Node::null();
                }
                args[0].clone()
            }
            ProofRule::ARITH_POLY_NORM_REL => {
                Assert!(children.len() == 1);
                Assert!(args.len() == 1);
                if args[0].getKind() != Kind::EQUAL {
                    return Node::null();
                }
                let k = args[0][0].getKind();
                if !matches!(k, Kind::LT | Kind::LEQ | Kind::EQUAL | Kind::GT | Kind::GEQ) {
                    return Node::null();
                }
                if children[0].getKind() != Kind::EQUAL {
                    return Node::null();
                }
                let l = &children[0][0];
                let r = &children[0][1];
                if l.getKind() != Kind::MULT || r.getKind() != Kind::MULT {
                    return Node::null();
                }
                let lr = &l[1];
                let lr = if lr.getKind() == Kind::TO_REAL {
                    &lr[0]
                } else {
                    lr
                };
                let rr = &r[1];
                let rr = if rr.getKind() == Kind::TO_REAL {
                    &rr[0]
                } else {
                    rr
                };
                if lr.getKind() != Kind::SUB || rr.getKind() != Kind::SUB {
                    return Node::null();
                }
                let cx = &l[0];
                let x1 = &lr[0];
                let x2 = &lr[1];
                let cy = &r[0];
                let y1 = &rr[0];
                let y2 = &rr[1];
                if matches!(cx.getKind(), Kind::CONST_INTEGER | Kind::CONST_RATIONAL)
                    && matches!(cy.getKind(), Kind::CONST_INTEGER | Kind::CONST_RATIONAL)
                {
                    let c1 = cx.getConst::<Rational>().clone();
                    let c2 = cy.getConst::<Rational>().clone();
                    if c1.sgn() == 0 || c2.sgn() == 0 {
                        return Node::null();
                    }
                    if k != Kind::EQUAL && c1.sgn() != c2.sgn() {
                        return Node::null();
                    }
                }
                let ret = nm.mkNode(k, (x1, x2)).eqNode(&nm.mkNode(k, (y1, y2)));
                if ret != args[0] {
                    return Node::null();
                }
                ret
            }
            _ => Node::null(),
        }
    }
}
