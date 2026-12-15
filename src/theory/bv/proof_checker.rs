//! Port of src/theory/bv/proof_checker.{h,cpp}.
//!
//! Bit-vectors proof checker.

use std::rc::Rc;

use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::proof::proof_checker::ProofChecker;
use crate::proof::proof_rule_checker::{ProofRuleChecker, ProofRuleChecker_data};
use crate::theory::arith::arith_poly_norm::PolyNorm;
use crate::theory::bv::utils;
use crate::{Assert, Kind, ProofRule};

/// The proof checker for bit-vectors.
pub struct BVProofRuleChecker {
    base: ProofRuleChecker_data,
}

impl BVProofRuleChecker {
    pub fn new(nm: &NodeManager) -> Self {
        Self {
            base: ProofRuleChecker_data::new(nm),
        }
    }
}

impl ProofRuleChecker for BVProofRuleChecker {
    fn ProofRuleChecker_data(&self) -> &ProofRuleChecker_data {
        &self.base
    }

    /// Register all rules owned by this rule checker into pc.
    fn registerTo(self: Rc<Self>, pc: &ProofChecker) {
        pc.registerTrustedChecker(ProofRule::MACRO_BV_BITBLAST, Some(self.clone()), 2);
        pc.registerChecker(ProofRule::BV_BITBLAST_STEP, Some(self.clone()));
        pc.registerChecker(ProofRule::BV_POLY_NORM, Some(self.clone()));
        pc.registerChecker(ProofRule::BV_POLY_NORM_EQ, Some(self.clone()));
        pc.registerChecker(ProofRule::BV_EAGER_ATOM, Some(self));
    }

    /// Return the conclusion of the given proof step, or null if it is invalid
    fn checkInternal(&self, id: ProofRule, children: &[Node], args: &[Node]) -> Node {
        if id == ProofRule::MACRO_BV_BITBLAST {
            Assert!(children.is_empty());
            Assert!(args.len() == 1);
            Assert!(args[0].getKind() == Kind::EQUAL);
            return args[0].clone();
        } else if id == ProofRule::BV_BITBLAST_STEP {
            Assert!(children.is_empty());
            Assert!(args.len() == 1);
            Assert!(args[0].getKind() == Kind::EQUAL);
            return args[0].clone();
        } else if id == ProofRule::BV_EAGER_ATOM {
            Assert!(children.is_empty());
            Assert!(args.len() == 1);
            Assert!(args[0].getKind() == Kind::BITVECTOR_EAGER_ATOM);
            return args[0].eqNode(&args[0][0]);
        } else if id == ProofRule::BV_POLY_NORM {
            Assert!(children.is_empty());
            Assert!(args.len() == 1);
            if args[0].getKind() != Kind::EQUAL || !args[0][0].getType(None).isBitVector() {
                return Node::null();
            }
            if !PolyNorm::isArithPolyNorm(&args[0][0], &args[0][1]) {
                return Node::null();
            }
            return args[0].clone();
        } else if id == ProofRule::BV_POLY_NORM_EQ {
            Assert!(children.len() == 1);
            Assert!(args.len() == 1);
            if args[0].getKind() != Kind::EQUAL {
                return Node::null();
            }
            let k = args[0][0].getKind();
            if k != Kind::EQUAL {
                return Node::null();
            }
            if children[0].getKind() != Kind::EQUAL {
                return Node::null();
            }
            let l = Node::from(&children[0][0]);
            let r = Node::from(&children[0][1]);
            if l.getKind() != Kind::BITVECTOR_MULT || r.getKind() != Kind::BITVECTOR_MULT {
                return Node::null();
            }
            let cx = Node::from(&l[0]);
            let lr = Node::from(&l[1]);
            let cy = Node::from(&r[0]);
            let rr = Node::from(&r[1]);
            if lr.getKind() != Kind::BITVECTOR_SUB || rr.getKind() != Kind::BITVECTOR_SUB {
                return Node::null();
            }
            if cx.getKind() == Kind::CONST_BITVECTOR && cy.getKind() == Kind::CONST_BITVECTOR {
                // must be odd
                if !utils::getBit(&cx, 0) || !utils::getBit(&cy, 0) {
                    return Node::null();
                }
            } else {
                return Node::null();
            }
            let x1 = Node::from(&lr[0]);
            let x2 = Node::from(&lr[1]);
            let y1 = Node::from(&rr[0]);
            let y2 = Node::from(&rr[1]);
            let nm = self.nodeManager();
            let ret = nm.mkNode(k, (&x1, &x2)).eqNode(&nm.mkNode(k, (&y1, &y2)));
            if ret != args[0] {
                return Node::null();
            }
            return ret;
        }
        // no rule
        Node::null()
    }
}
