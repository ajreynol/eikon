//! Port of src/theory/arith/nl/ext/proof_checker.{h,cpp}: the proof checker
//! for the rules of the nonlinear extension's checks.
//!
//! Tracing is not ported. These rule conclusions do not authorize an eikon
//! unsat result.

use std::collections::BTreeMap;
use std::rc::Rc;

use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::proof::proof_checker::ProofChecker;
use crate::proof::proof_rule_checker::{ProofRuleChecker, ProofRuleChecker_data};
use crate::theory::arith::nl::ext::arith_nl_compare_proof_gen::ArithNlCompareProofGenerator;
use crate::{Assert, DebugUnhandled, Kind, ProofRule, Rational};

/// A checker for NlExt proofs
///
/// This proof checker takes care of all proofs for lemmas from the ext
/// subsolver.
pub struct ExtProofRuleChecker {
    base: ProofRuleChecker_data,
}

impl ExtProofRuleChecker {
    pub fn new(nm: &NodeManager) -> Self {
        Self {
            base: ProofRuleChecker_data::new(nm),
        }
    }
}

impl ProofRuleChecker for ExtProofRuleChecker {
    fn ProofRuleChecker_data(&self) -> &ProofRuleChecker_data {
        &self.base
    }

    /// Register all rules owned by this rule checker in pc.
    fn registerTo(self: Rc<Self>, pc: &ProofChecker) {
        pc.registerChecker(ProofRule::ARITH_MULT_SIGN, Some(self.clone()));
        pc.registerChecker(ProofRule::ARITH_MULT_TANGENT, Some(self.clone()));
        pc.registerChecker(ProofRule::ARITH_MULT_ABS_COMPARISON, Some(self));
    }

    /// Return the conclusion of the given proof step, or null if it is
    /// invalid
    fn checkInternal(&self, id: ProofRule, children: &[Node], args: &[Node]) -> Node {
        let nm = self.nodeManager();
        if id == ProofRule::ARITH_MULT_SIGN {
            Assert!(children.is_empty());
            Assert!(args.len() == 2);
            let mon = &args[1];
            let mut exps: BTreeMap<Node, i32> = BTreeMap::new();
            let mut premise: Vec<Node> = Vec::new();
            if args[0].getKind() == Kind::AND {
                premise.extend(args[0].begin().map(Node::from));
            } else {
                premise.push(args[0].clone());
            }
            Assert!(mon.getKind() == Kind::MULT || mon.getKind() == Kind::NONLINEAR_MULT);
            let mut vars: Vec<Node> = Vec::new();
            for v in mon.begin().map(Node::from) {
                if vars.last() != Some(&v) {
                    vars.push(v.clone());
                }
                *exps.entry(v).or_insert(0) += 1;
            }
            // unique variables must equal the number of given premises
            if vars.len() != premise.len() {
                return Node::null();
            }
            let mut signs: BTreeMap<Node, i32> = BTreeMap::new();
            for (i, f) in premise.iter().enumerate() {
                if f.getKind() == Kind::NOT {
                    // variables must be in order
                    if f[0][0] != vars[i] {
                        return Node::null();
                    }
                    Assert!(f[0].getKind() == Kind::EQUAL);
                    Assert!(f[0][1].isConst() && f[0][1].getConst::<Rational>().isZero());
                    Assert!(!signs.contains_key(&f[0][0]));
                    signs.entry(Node::from(&f[0][0])).or_insert(0);
                    continue;
                }
                // variables must be in order
                if f[0] != vars[i] {
                    return Node::null();
                }
                Assert!(f.getKind() == Kind::LT || f.getKind() == Kind::GT);
                Assert!(f[1].isConst() && f[1].getConst::<Rational>().isZero());
                Assert!(!signs.contains_key(&f[0]));
                signs
                    .entry(Node::from(&f[0]))
                    .or_insert(if f.getKind() == Kind::LT { -1 } else { 1 });
            }
            let mut sign = 1;
            for (v, e) in &exps {
                let sit = signs.get(v);
                Assert!(sit.is_some());
                let s = sit.copied().unwrap_or(0);
                if e % 2 == 0 {
                    Assert!(s == 0);
                } else {
                    Assert!(s != 0);
                    sign *= s;
                }
            }
            let zero = NodeManager::mkConstRealOrInt_type(&mon.getType(None), &Rational::from(0));
            match sign {
                -1 => {
                    return nm.mkNode(
                        Kind::IMPLIES,
                        (&nm.mkAnd(&premise), &nm.mkNode(Kind::LT, (mon, &zero))),
                    );
                }
                1 => {
                    return nm.mkNode(
                        Kind::IMPLIES,
                        (&nm.mkAnd(&premise), &nm.mkNode(Kind::GT, (mon, &zero))),
                    );
                }
                _ => {
                    DebugUnhandled!("ARITH_MULT_SIGN with sign {}", sign);
                    return Node::null();
                }
            }
        } else if id == ProofRule::ARITH_MULT_TANGENT {
            Assert!(children.is_empty());
            Assert!(args.len() == 5);
            Assert!(args[0].getType(None).isRealOrInt());
            Assert!(args[1].getType(None).isRealOrInt());
            Assert!(args[2].getType(None).isRealOrInt());
            Assert!(args[3].getType(None).isRealOrInt());
            Assert!(args[4].isConst() && args[4].getType(None).isBoolean());
            let x = &args[0];
            let y = &args[1];
            let t = nm.mkNode(Kind::NONLINEAR_MULT, (x, y));
            let a = &args[2];
            let b = &args[3];
            let sgn = if *args[4].getConst::<bool>() { 1 } else { -1 };
            // cvc5 builds these in braced lists, which C++ evaluates from
            // left to right.
            let bx = nm.mkNode(Kind::MULT, (b, x));
            let ay = nm.mkNode(Kind::MULT, (a, y));
            let sum = nm.mkNode(Kind::ADD, (&bx, &ay));
            let ab = nm.mkNode(Kind::MULT, (a, b));
            let tplane = nm.mkNode(Kind::SUB, (&sum, &ab));
            let lhs = nm.mkNode(if sgn == -1 { Kind::LEQ } else { Kind::GEQ }, (&t, &tplane));
            let xa1 = nm.mkNode(Kind::LEQ, (x, a));
            let yb1 = nm.mkNode(if sgn == -1 { Kind::GEQ } else { Kind::LEQ }, (y, b));
            let and1 = nm.mkNode(Kind::AND, (&xa1, &yb1));
            let xa2 = nm.mkNode(Kind::GEQ, (x, a));
            let yb2 = nm.mkNode(if sgn == -1 { Kind::LEQ } else { Kind::GEQ }, (y, b));
            let and2 = nm.mkNode(Kind::AND, (&xa2, &yb2));
            let rhs = nm.mkNode(Kind::OR, (&and1, &and2));
            return nm.mkNode(Kind::EQUAL, (&lhs, &rhs));
        } else if id == ProofRule::ARITH_MULT_ABS_COMPARISON {
            Assert!(!children.is_empty());
            Assert!(args.is_empty());
            // the conclusion kind is kind of the first premise
            let k = children[0].getKind();
            let mut concProd: [Vec<Node>; 2] = [Vec::new(), Vec::new()];
            for c in children {
                let mut ck = c.getKind();
                let mut zeroGuard = Node::null();
                let mut lit = c.clone();
                if ck == Kind::AND {
                    zeroGuard = ArithNlCompareProofGenerator::isDisequalZero(&Node::from(&c[1]));
                    // it should be a disequality with zero
                    if c.getNumChildren() == 2 && !zeroGuard.isNull() {
                        lit = Node::from(&c[0]);
                    } else {
                        return Node::null();
                    }
                }
                ck = lit.getKind();
                if k == Kind::EQUAL {
                    // should be an equality
                    if ck != Kind::EQUAL {
                        return Node::null();
                    }
                } else if k == Kind::GT {
                    if ck != Kind::GT {
                        // if an equality, needs a disequal to zero guard
                        if ck == Kind::EQUAL {
                            // guarded zero disequality should be for LHS
                            if zeroGuard.isNull()
                                || lit[0].getKind() != Kind::ABS
                                || zeroGuard != lit[0][0]
                            {
                                return Node::null();
                            }
                        } else {
                            return Node::null();
                        }
                    }
                } else {
                    return Node::null();
                }
                Assert!(ck == Kind::EQUAL || ck == Kind::GT);
                if lit[0].getKind() != Kind::ABS || lit[1].getKind() != Kind::ABS {
                    return Node::null();
                }
                // add to the product
                for j in 0..2 {
                    if lit[j][0].isConst() {
                        if !lit[j][0].getConst::<Rational>().isOne() {
                            return Node::null();
                        }
                        let jj = 1 - j;
                        if lit[jj][0].isConst() {
                            return Node::null();
                        }
                        // always ensure type matches
                        let one = NodeManager::mkConstRealOrInt_type(
                            &lit[jj][0].getType(None),
                            &Rational::from(1),
                        );
                        concProd[j].push(one);
                        continue;
                    }
                    concProd[j].push(Node::from(&lit[j][0]));
                }
            }
            let lhs = ArithNlCompareProofGenerator::mkProduct(nm, &concProd[0]);
            let rhs = ArithNlCompareProofGenerator::mkProduct(nm, &concProd[1]);
            return ArithNlCompareProofGenerator::mkLit(nm, k, &lhs, &rhs);
        }
        Node::null()
    }
}
