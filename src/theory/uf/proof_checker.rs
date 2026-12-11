//! Port of src/theory/uf/proof_checker.{h,cpp}.
//!
//! HO_APP_ENCODE is omitted: its only producer is HoExtension, which requires
//! higher-order logic excluded by safe mode. HO_CONG remains for internal
//! application congruence, including APPLY_UF operator substitutions. Tracing
//! is omitted. These rule conclusions do not authorize an eikon unsat result.

use std::rc::Rc;

use crate::expr::metakind::metakind;
use crate::proof::proof_checker::ProofChecker;
use crate::proof::proof_rule_checker::{ProofRuleChecker, ProofRuleChecker_data};
use crate::theory::arith::arith_utilities as arith;
use crate::{Assert, Kind, Node, NodeManager, ProofRule};

pub struct UfProofRuleChecker {
    base: ProofRuleChecker_data,
}

impl UfProofRuleChecker {
    pub fn new(nm: &NodeManager) -> Self {
        Self {
            base: ProofRuleChecker_data::new(nm),
        }
    }
}

impl ProofRuleChecker for UfProofRuleChecker {
    fn ProofRuleChecker_data(&self) -> &ProofRuleChecker_data {
        &self.base
    }

    fn registerTo(self: Rc<Self>, pc: &ProofChecker) {
        use ProofRule::*;
        for id in [
            REFL,
            SYMM,
            TRANS,
            CONG,
            NARY_CONG,
            PAIRWISE_CONG,
            TRUE_INTRO,
            TRUE_ELIM,
            FALSE_INTRO,
            FALSE_ELIM,
            HO_CONG,
            UBV_TO_INT_RANGE,
        ] {
            pc.registerChecker(id, Some(self.clone()));
        }
    }

    fn checkInternal(&self, id: ProofRule, children: &[Node], args: &[Node]) -> Node {
        use ProofRule::*;
        match id {
            REFL => {
                Assert!(children.is_empty());
                Assert!(args.len() == 1);
                args[0].eqNode(&args[0])
            }
            SYMM => {
                Assert!(children.len() == 1);
                Assert!(args.is_empty());
                let polarity = children[0].getKind() != Kind::NOT;
                let eqp = if polarity {
                    children[0].clone()
                } else {
                    Node::from(&children[0][0])
                };
                if eqp.getKind() != Kind::EQUAL {
                    return Node::null();
                }
                let conc = eqp[1].eqNode(&eqp[0]);
                if polarity { conc } else { conc.notNode() }
            }
            TRANS => {
                Assert!(!children.is_empty());
                Assert!(args.is_empty());
                let mut first = Node::null();
                let mut curr = Node::null();
                for eqp in children {
                    if eqp.getKind() != Kind::EQUAL {
                        return Node::null();
                    }
                    if first.isNull() {
                        first = Node::from(&eqp[0]);
                    } else if eqp[0] != curr {
                        return Node::null();
                    }
                    curr = Node::from(&eqp[1]);
                }
                first.eqNode(&curr)
            }
            CONG | NARY_CONG | PAIRWISE_CONG => {
                Assert!(!children.is_empty());
                if args.len() != 1 {
                    return Node::null();
                }
                let t = &args[0];
                let mut lchildren = Vec::new();
                let mut rchildren = Vec::new();
                let k = t.getKind();
                if t.getMetaKind() == metakind::PARAMETERIZED {
                    lchildren.push(t.getOperator());
                    rchildren.push(t.getOperator());
                }
                if t.isClosure() {
                    lchildren.push(Node::from(&t[0]));
                    rchildren.push(Node::from(&t[0]));
                }
                for eqp in children {
                    if eqp.getKind() != Kind::EQUAL {
                        return Node::null();
                    }
                    lchildren.push(Node::from(&eqp[0]));
                    rchildren.push(Node::from(&eqp[1]));
                }
                let nm = self.nodeManager();
                let l = nm.mkNode(k, &lchildren);
                let r = nm.mkNode(k, &rchildren);
                l.eqNode(&r)
            }
            TRUE_INTRO => {
                Assert!(children.len() == 1);
                Assert!(args.is_empty());
                let trueNode = self.nodeManager().mkConst(&true);
                children[0].eqNode(&trueNode)
            }
            TRUE_ELIM => {
                Assert!(children.len() == 1);
                Assert!(args.is_empty());
                if children[0].getKind() != Kind::EQUAL
                    || !children[0][1].isConst()
                    || !*children[0][1].getConst::<bool>()
                {
                    return Node::null();
                }
                Node::from(&children[0][0])
            }
            FALSE_INTRO => {
                Assert!(children.len() == 1);
                Assert!(args.is_empty());
                if children[0].getKind() != Kind::NOT {
                    return Node::null();
                }
                let falseNode = self.nodeManager().mkConst(&false);
                children[0][0].eqNode(&falseNode)
            }
            FALSE_ELIM => {
                Assert!(children.len() == 1);
                Assert!(args.is_empty());
                if children[0].getKind() != Kind::EQUAL
                    || !children[0][1].isConst()
                    || *children[0][1].getConst::<bool>()
                {
                    return Node::null();
                }
                children[0][0].notNode()
            }
            HO_CONG => {
                let mut k = Kind::HO_APPLY;
                if args.len() == 1 && !<dyn ProofRuleChecker>::getKind(&args[0], &mut k) {
                    return Node::null();
                }
                let mut lchildren = Vec::new();
                let mut rchildren = Vec::new();
                for eqp in children {
                    if eqp.getKind() != Kind::EQUAL {
                        return Node::null();
                    }
                    lchildren.push(Node::from(&eqp[0]));
                    rchildren.push(Node::from(&eqp[1]));
                }
                let nm = self.nodeManager();
                let l = nm.mkNode(k, &lchildren);
                let r = nm.mkNode(k, &rchildren);
                l.eqNode(&r)
            }
            UBV_TO_INT_RANGE => {
                Assert!(children.is_empty());
                Assert!(args.len() == 1);
                if args[0].getKind() != Kind::BITVECTOR_UBV_TO_INT {
                    return Node::null();
                }
                arith::ubvToIntRange(&args[0])
            }
            _ => Node::null(),
        }
    }
}
