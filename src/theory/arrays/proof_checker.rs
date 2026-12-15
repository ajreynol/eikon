//! Port of src/theory/arrays/proof_checker.{h,cpp}.
//!
//! A checker for array reasoning in proofs. These rule conclusions do not
//! authorize an eikon unsat result.

use std::rc::Rc;

use crate::proof::proof_checker::ProofChecker;
use crate::proof::proof_rule_checker::{ProofRuleChecker, ProofRuleChecker_data};
use crate::theory::arrays::skolem_cache::SkolemCache;
use crate::{Assert, Kind, Node, NodeManager, ProofRule};

pub struct ArraysProofRuleChecker {
    base: ProofRuleChecker_data,
}

impl ArraysProofRuleChecker {
    pub fn new(nm: &NodeManager) -> Self {
        Self {
            base: ProofRuleChecker_data::new(nm),
        }
    }
}

impl ProofRuleChecker for ArraysProofRuleChecker {
    fn ProofRuleChecker_data(&self) -> &ProofRuleChecker_data {
        &self.base
    }

    /// Register all rules owned by this rule checker into pc.
    fn registerTo(self: Rc<Self>, pc: &ProofChecker) {
        pc.registerChecker(ProofRule::ARRAYS_READ_OVER_WRITE, Some(self.clone()));
        pc.registerChecker(ProofRule::ARRAYS_READ_OVER_WRITE_CONTRA, Some(self.clone()));
        pc.registerChecker(ProofRule::ARRAYS_READ_OVER_WRITE_1, Some(self.clone()));
        pc.registerChecker(ProofRule::ARRAYS_EXT, Some(self.clone()));
    }

    /// Return the conclusion of the given proof step, or null if it is invalid.
    fn checkInternal(&self, id: ProofRule, children: &[Node], args: &[Node]) -> Node {
        let nm = self.nodeManager();
        if id == ProofRule::ARRAYS_READ_OVER_WRITE {
            Assert!(children.len() == 1);
            Assert!(args.len() == 1);
            let ideq = &children[0];
            if ideq.getKind() != Kind::NOT || ideq[0].getKind() != Kind::EQUAL {
                return Node::null();
            }
            let lhs = &args[0];
            if lhs.getKind() != Kind::SELECT
                || lhs[0].getKind() != Kind::STORE
                || lhs[0][1] != ideq[0][0]
            {
                return Node::null();
            }
            let rhs = nm.mkNode(
                Kind::SELECT,
                &[Node::from(&lhs[0][0]), Node::from(&ideq[0][1])],
            );
            return lhs.eqNode(&rhs);
        } else if id == ProofRule::ARRAYS_READ_OVER_WRITE_CONTRA {
            Assert!(children.len() == 1);
            Assert!(args.is_empty());
            let adeq = &children[0];
            if adeq.getKind() != Kind::NOT || adeq[0].getKind() != Kind::EQUAL {
                return Node::null();
            }
            let lhs = Node::from(&adeq[0][0]);
            let rhs = Node::from(&adeq[0][1]);
            if lhs.getKind() != Kind::SELECT
                || lhs[0].getKind() != Kind::STORE
                || rhs.getKind() != Kind::SELECT
                || lhs[1] != rhs[1]
            {
                return Node::null();
            }
            return lhs[1].eqNode(&lhs[0][1]);
        }
        if id == ProofRule::ARRAYS_READ_OVER_WRITE_1 {
            Assert!(children.is_empty());
            Assert!(args.len() == 1);
            let lhs = &args[0];
            if lhs.getKind() != Kind::SELECT
                || lhs[0].getKind() != Kind::STORE
                || lhs[0][1] != lhs[1]
            {
                return Node::null();
            }
            let rhs = &lhs[0][2];
            return lhs.eqNode(rhs);
        }
        if id == ProofRule::ARRAYS_EXT {
            Assert!(children.len() == 1);
            Assert!(args.is_empty());
            let adeq = &children[0];
            if adeq.getKind() != Kind::NOT
                || adeq[0].getKind() != Kind::EQUAL
                || !adeq[0][0].getType(None).isArray()
            {
                return Node::null();
            }
            let k = SkolemCache::getExtIndexSkolem(nm, adeq);
            let a = Node::from(&adeq[0][0]);
            let b = Node::from(&adeq[0][1]);
            let r#as = nm.mkNode(Kind::SELECT, &[a, k.clone()]);
            let bs = nm.mkNode(Kind::SELECT, &[b, k]);
            return r#as.eqNode(&bs).notNode();
        }
        // no rule
        Node::null()
    }
}
