//! Port of src/theory/datatypes/proof_checker.{h,cpp}.
//!
//! Datatypes proof checker utility.

use std::rc::Rc;

use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::proof::proof_checker::ProofChecker;
use crate::proof::proof_rule_checker::{ProofRuleChecker, ProofRuleChecker_data};
use crate::theory::datatypes::utils;
use crate::{Assert, Kind, ProofRule};

/// A checker for datatypes reasoning in proofs
pub struct DatatypesProofRuleChecker {
    base: ProofRuleChecker_data,
}

impl DatatypesProofRuleChecker {
    pub fn new(nm: &NodeManager) -> Self {
        Self {
            base: ProofRuleChecker_data::new(nm),
        }
    }
}

impl ProofRuleChecker for DatatypesProofRuleChecker {
    fn ProofRuleChecker_data(&self) -> &ProofRuleChecker_data {
        &self.base
    }

    /// Register all rules owned by this rule checker into pc.
    fn registerTo(self: Rc<Self>, pc: &ProofChecker) {
        pc.registerChecker(ProofRule::DT_SPLIT, Some(self.clone()));
        pc.registerChecker(ProofRule::DT_INST, Some(self));
    }

    /// Return the conclusion of the given proof step, or null if it is invalid
    fn checkInternal(&self, id: ProofRule, _children: &[Node], args: &[Node]) -> Node {
        if id == ProofRule::DT_SPLIT {
            Assert!(_children.is_empty());
            Assert!(args.len() == 1);
            let tn = args[0].getType(None);
            if !tn.isDatatype() {
                return Node::null();
            }
            let dt = tn.getDType();
            return utils::mkSplit(&args[0], &dt);
        } else if id == ProofRule::DT_INST {
            Assert!(_children.is_empty());
            Assert!(args.len() == 1);
            let eq = &args[0];
            if eq.getKind() != Kind::EQUAL || eq[1].getKind() != Kind::EQUAL {
                return Node::null();
            }
            if utils::mkDtInst(&Node::from(&eq[0]), &Node::from(&eq[1][0])) != *eq {
                return Node::null();
            }
            return eq.clone();
        }
        // no rule
        Node::null()
    }
}
