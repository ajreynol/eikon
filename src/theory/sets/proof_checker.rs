//! Port of src/theory/sets/proof_checker.{h,cpp}.
//!
//! Sets proof checker utility.
//!
//! Left out, as safe mode never reaches them (docs/porting.md, "Safe mode
//! decides the scope"): the rules SETS_FILTER_UP and SETS_FILTER_DOWN, for
//! `set.filter`, which safe mode excludes, and which eikon's ProofRule does
//! not have.

use std::rc::Rc;

use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::proof::proof_checker::ProofChecker;
use crate::proof::proof_rule_checker::{ProofRuleChecker, ProofRuleChecker_data};
use crate::theory::sets::set_reduction::SetReduction;
use crate::{Assert, Kind, ProofRule, SkolemId};

/// A checker for sets proofs
pub struct SetsProofRuleChecker {
    base: ProofRuleChecker_data,
}

impl SetsProofRuleChecker {
    pub fn new(nm: &NodeManager) -> Self {
        Self {
            base: ProofRuleChecker_data::new(nm),
        }
    }
}

impl ProofRuleChecker for SetsProofRuleChecker {
    fn ProofRuleChecker_data(&self) -> &ProofRuleChecker_data {
        &self.base
    }

    /// Register all rules owned by this rule checker into pc.
    fn registerTo(self: Rc<Self>, pc: &ProofChecker) {
        pc.registerChecker(ProofRule::SETS_SINGLETON_INJ, Some(self.clone()));
        pc.registerChecker(ProofRule::SETS_EXT, Some(self.clone()));
        pc.registerChecker(ProofRule::SETS_CHOOSE_MEMBER, Some(self));
    }

    /// Return the conclusion of the given proof step, or null if it is invalid
    fn checkInternal(&self, id: ProofRule, children: &[Node], args: &[Node]) -> Node {
        let nm = self.nodeManager();
        if id == ProofRule::SETS_SINGLETON_INJ {
            Assert!(children.len() == 1);
            Assert!(args.is_empty());
            let eq = &children[0];
            if eq.getKind() != Kind::EQUAL
                || eq[0].getKind() != Kind::SET_SINGLETON
                || eq[1].getKind() != Kind::SET_SINGLETON
            {
                return Node::null();
            }
            return eq[0][0].eqNode(&eq[1][0]);
        } else if id == ProofRule::SETS_EXT {
            Assert!(children.len() == 1);
            Assert!(args.is_empty());
            let deq = &children[0];
            if deq.getKind() != Kind::NOT
                || deq[0].getKind() != Kind::EQUAL
                || !deq[0][0].getType(None).isSet()
            {
                return Node::null();
            }
            let a = Node::from(&deq[0][0]);
            let b = Node::from(&deq[0][1]);
            let sm = nm.getSkolemManager();
            let k = sm.mkSkolemFunction_cacheVals(SkolemId::SETS_DEQ_DIFF, &[a.clone(), b.clone()]);
            let r#as = nm.mkNode(Kind::SET_MEMBER, (&k, &a));
            let bs = nm.mkNode(Kind::SET_MEMBER, (&k, &b));
            return r#as.eqNode(&bs).notNode();
        } else if id == ProofRule::SETS_CHOOSE_MEMBER {
            Assert!(children.is_empty());
            Assert!(args.len() == 1);
            if args[0].getKind() != Kind::SET_CHOOSE {
                return Node::null();
            }
            return SetReduction::mkChooseMemberAxiom(&args[0]);
        }
        // no rule
        Node::null()
    }
}
