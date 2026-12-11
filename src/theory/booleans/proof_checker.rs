//! Port of src/theory/booleans/proof_checker.{h,cpp}.
//!
//! Boolean rule conclusions and registration. The SAT/DRAT/external refutation
//! rules retain cvc5's trusted-placeholder behavior; they do not check a SAT
//! certificate or authorize an eikon unsat result. Tracing is omitted.

use std::rc::Rc;

use crate::proof::proof_checker::ProofChecker;
use crate::proof::proof_rule_checker::{ProofRuleChecker, ProofRuleChecker_data};
use crate::util::hash::HashSet;
use crate::{AlwaysAssert, Assert, Kind, Node, NodeManager, ProofRule};

pub struct BoolProofRuleChecker {
    base: ProofRuleChecker_data,
}

impl BoolProofRuleChecker {
    pub fn new(nm: &NodeManager) -> Self {
        Self {
            base: ProofRuleChecker_data::new(nm),
        }
    }
}

impl ProofRuleChecker for BoolProofRuleChecker {
    fn ProofRuleChecker_data(&self) -> &ProofRuleChecker_data {
        &self.base
    }

    fn registerTo(self: Rc<Self>, pc: &ProofChecker) {
        use ProofRule::*;
        for id in [
            SPLIT,
            RESOLUTION,
            CHAIN_RESOLUTION,
            CHAIN_M_RESOLUTION,
            FACTORING,
            REORDERING,
            EQ_RESOLVE,
            MODUS_PONENS,
            NOT_NOT_ELIM,
            CONTRA,
            AND_ELIM,
            AND_INTRO,
            NOT_OR_ELIM,
            IMPLIES_ELIM,
            NOT_IMPLIES_ELIM1,
            NOT_IMPLIES_ELIM2,
            EQUIV_ELIM1,
            EQUIV_ELIM2,
            NOT_EQUIV_ELIM1,
            NOT_EQUIV_ELIM2,
            XOR_ELIM1,
            XOR_ELIM2,
            NOT_XOR_ELIM1,
            NOT_XOR_ELIM2,
            ITE_ELIM1,
            ITE_ELIM2,
            NOT_ITE_ELIM1,
            NOT_ITE_ELIM2,
            NOT_AND,
            CNF_AND_POS,
            CNF_AND_NEG,
            CNF_OR_POS,
            CNF_OR_NEG,
            CNF_IMPLIES_POS,
            CNF_IMPLIES_NEG1,
            CNF_IMPLIES_NEG2,
            CNF_EQUIV_POS1,
            CNF_EQUIV_POS2,
            CNF_EQUIV_NEG1,
            CNF_EQUIV_NEG2,
            CNF_XOR_POS1,
            CNF_XOR_POS2,
            CNF_XOR_NEG1,
            CNF_XOR_NEG2,
            CNF_ITE_POS1,
            CNF_ITE_POS2,
            CNF_ITE_POS3,
            CNF_ITE_NEG1,
            CNF_ITE_NEG2,
            CNF_ITE_NEG3,
        ] {
            pc.registerChecker(id, Some(self.clone()));
        }
        for id in [SAT_REFUTATION, DRAT_REFUTATION, SAT_EXTERNAL_PROVE] {
            pc.registerTrustedChecker(id, Some(self.clone()), 1);
        }
    }

    fn checkInternal(&self, id: ProofRule, children: &[Node], args: &[Node]) -> Node {
        use ProofRule::*;
        let nm = self.nodeManager();
        match id {
            RESOLUTION => {
                Assert!(children.len() == 2);
                Assert!(args.len() == 2);
                let mut disjuncts = Vec::new();
                let mut pivots = if args[0] == nm.mkConst(&true) {
                    [args[1].clone(), args[1].notNode()]
                } else {
                    Assert!(args[0] == nm.mkConst(&false));
                    [args[1].notNode(), args[1].clone()]
                };
                for i in 0..2 {
                    let lits = if children[i].getKind() == Kind::OR && pivots[i] != children[i] {
                        children[i].begin().map(Node::from).collect::<Vec<_>>()
                    } else {
                        vec![children[i].clone()]
                    };
                    for lit in lits {
                        if pivots[i] != lit {
                            disjuncts.push(lit);
                        } else {
                            pivots[i] = Node::null();
                        }
                    }
                }
                nm.mkOr(&disjuncts)
            }
            FACTORING => {
                Assert!(children.len() == 1);
                Assert!(args.is_empty());
                if children[0].getKind() != Kind::OR {
                    return Node::null();
                }
                let mut clauseSet = HashSet::default();
                let mut disjuncts = Vec::new();
                for lit in &children[0] {
                    if clauseSet.insert(Node::from(lit)) {
                        disjuncts.push(Node::from(lit));
                    }
                }
                if disjuncts.len() == children[0].getNumChildren() {
                    return Node::null();
                }
                nm.mkOr(&disjuncts)
            }
            REORDERING => {
                Assert!(children.len() == 1);
                Assert!(args.len() == 1);
                let clauseSet1: HashSet<Node> = if children[0].getKind() == Kind::OR {
                    children[0].begin().map(Node::from).collect()
                } else {
                    [children[0].clone()].into_iter().collect()
                };
                let clauseSet2: HashSet<Node> = if args[0].getKind() == Kind::OR {
                    args[0].begin().map(Node::from).collect()
                } else {
                    [args[0].clone()].into_iter().collect()
                };
                if clauseSet1 != clauseSet2 {
                    Node::null()
                } else {
                    args[0].clone()
                }
            }
            CHAIN_RESOLUTION => {
                Assert!(children.len() > 1);
                Assert!(args.len() == 2);
                Assert!(args[0].getNumChildren() == children.len() - 1);
                Assert!(args[1].getNumChildren() == children.len() - 1);
                let trueNode = nm.mkConst(&true);
                let falseNode = nm.mkConst(&false);
                let pols = &args[0];
                let lits = &args[1];
                let mut lhsClause: Vec<Node> = if children[0].getKind() != Kind::OR
                    || (pols[0] == trueNode && children[0] == lits[0])
                    || (pols[0] == falseNode && children[0] == lits[0].notNode())
                {
                    vec![children[0].clone()]
                } else {
                    children[0].begin().map(Node::from).collect()
                };
                for i in 0..pols.getNumChildren() {
                    let (lhsElim, rhsElim) = if pols[i] == trueNode {
                        (Node::from(&lits[i]), lits[i].notNode())
                    } else {
                        Assert!(pols[i] == falseNode);
                        (lits[i].notNode(), Node::from(&lits[i]))
                    };
                    let rhs = &children[i + 1];
                    let rhsClause: Vec<Node> = if rhs.getKind() != Kind::OR || *rhs == rhsElim {
                        vec![rhs.clone()]
                    } else {
                        rhs.begin().map(Node::from).collect()
                    };
                    let itlhs = lhsClause.iter().position(|n| *n == lhsElim);
                    AlwaysAssert!(itlhs.is_some(), "missing lhs resolution pivot");
                    lhsClause.remove(itlhs.unwrap());
                    let itrhs = rhsClause.iter().position(|n| *n == rhsElim);
                    AlwaysAssert!(itrhs.is_some(), "missing rhs resolution pivot");
                    let itrhs = itrhs.unwrap();
                    lhsClause.extend_from_slice(&rhsClause[..itrhs]);
                    lhsClause.extend_from_slice(&rhsClause[itrhs + 1..]);
                }
                nm.mkOr(&lhsClause)
            }
            CHAIN_M_RESOLUTION => {
                Assert!(children.len() > 1);
                let trueNode = nm.mkConst(&true);
                let falseNode = nm.mkConst(&false);
                Assert!(args.len() == 3);
                let pols: Vec<Node> = args[1].begin().map(Node::from).collect();
                let lits: Vec<Node> = args[2].begin().map(Node::from).collect();
                if pols.len() != lits.len() {
                    return Node::null();
                }
                let mut lhsClause: Vec<Node> = if children[0].getKind() != Kind::OR
                    || (pols[0] == trueNode && children[0] == lits[0])
                    || (pols[0] == falseNode && children[0] == lits[0].notNode())
                {
                    vec![children[0].clone()]
                } else {
                    children[0].begin().map(Node::from).collect()
                };
                for i in 0..pols.len() {
                    let (lhsElim, rhsElim) = if pols[i] == trueNode {
                        (lits[i].clone(), lits[i].notNode())
                    } else {
                        Assert!(pols[i] == falseNode);
                        (lits[i].notNode(), lits[i].clone())
                    };
                    let rhs = &children[i + 1];
                    let rhsClause: Vec<Node> = if rhs.getKind() != Kind::OR || *rhs == rhsElim {
                        vec![rhs.clone()]
                    } else {
                        rhs.begin().map(Node::from).collect()
                    };
                    lhsClause.retain(|n| *n != lhsElim);
                    lhsClause.extend(rhsClause.into_iter().filter(|n| *n != rhsElim));
                }
                let clauseComputed: HashSet<Node> = lhsClause.into_iter().collect();
                if clauseComputed.is_empty() {
                    return if args[0] == falseNode {
                        args[0].clone()
                    } else {
                        Node::null()
                    };
                }
                if clauseComputed.len() == 1 {
                    return if clauseComputed.contains(&args[0]) {
                        args[0].clone()
                    } else {
                        Node::null()
                    };
                }
                if args[0].getKind() != Kind::OR {
                    return Node::null();
                }
                let clauseGiven: HashSet<Node> = args[0].begin().map(Node::from).collect();
                if clauseComputed == clauseGiven {
                    args[0].clone()
                } else {
                    Node::null()
                }
            }
            SPLIT => {
                Assert!(children.is_empty());
                Assert!(args.len() == 1);
                nm.mkNode(Kind::OR, (&args[0], &args[0].notNode()))
            }
            CONTRA => {
                Assert!(children.len() == 2);
                if children[1].getKind() == Kind::NOT && children[0] == children[1][0] {
                    nm.mkConst(&false)
                } else {
                    Node::null()
                }
            }
            EQ_RESOLVE => {
                Assert!(children.len() == 2);
                Assert!(args.is_empty());
                if children[1].getKind() != Kind::EQUAL || children[0] != children[1][0] {
                    return Node::null();
                }
                Node::from(&children[1][1])
            }
            MODUS_PONENS => {
                Assert!(children.len() == 2);
                Assert!(args.is_empty());
                if children[1].getKind() != Kind::IMPLIES || children[0] != children[1][0] {
                    return Node::null();
                }
                Node::from(&children[1][1])
            }
            NOT_NOT_ELIM => {
                Assert!(children.len() == 1);
                Assert!(args.is_empty());
                if children[0].getKind() != Kind::NOT || children[0][0].getKind() != Kind::NOT {
                    return Node::null();
                }
                Node::from(&children[0][0][0])
            }
            AND_ELIM => {
                Assert!(children.len() == 1);
                Assert!(args.len() == 1);
                let mut i = 0;
                if children[0].getKind() != Kind::AND
                    || !<dyn ProofRuleChecker>::getUInt32(&args[0], &mut i)
                    || i as usize >= children[0].getNumChildren()
                {
                    return Node::null();
                }
                Node::from(&children[0][i as usize])
            }
            AND_INTRO => {
                Assert!(!children.is_empty());
                if children.len() == 1 {
                    children[0].clone()
                } else {
                    nm.mkNode(Kind::AND, children)
                }
            }
            NOT_OR_ELIM => {
                Assert!(children.len() == 1);
                Assert!(args.len() == 1);
                let mut i = 0;
                if children[0].getKind() != Kind::NOT
                    || children[0][0].getKind() != Kind::OR
                    || !<dyn ProofRuleChecker>::getUInt32(&args[0], &mut i)
                    || i as usize >= children[0][0].getNumChildren()
                {
                    return Node::null();
                }
                children[0][0][i as usize].notNode()
            }
            IMPLIES_ELIM => {
                Assert!(children.len() == 1);
                Assert!(args.is_empty());
                if children[0].getKind() != Kind::IMPLIES {
                    return Node::null();
                }
                nm.mkNode(Kind::OR, (&children[0][0].notNode(), &children[0][1]))
            }
            NOT_IMPLIES_ELIM1 => {
                Assert!(children.len() == 1);
                Assert!(args.is_empty());
                if children[0].getKind() != Kind::NOT || children[0][0].getKind() != Kind::IMPLIES {
                    return Node::null();
                }
                Node::from(&children[0][0][0])
            }
            NOT_IMPLIES_ELIM2 => {
                Assert!(children.len() == 1);
                Assert!(args.is_empty());
                if children[0].getKind() != Kind::NOT || children[0][0].getKind() != Kind::IMPLIES {
                    return Node::null();
                }
                children[0][0][1].notNode()
            }
            EQUIV_ELIM1 => {
                Assert!(children.len() == 1);
                Assert!(args.is_empty());
                if children[0].getKind() != Kind::EQUAL {
                    return Node::null();
                }
                nm.mkNode(Kind::OR, (&children[0][0].notNode(), &children[0][1]))
            }
            EQUIV_ELIM2 => {
                Assert!(children.len() == 1);
                Assert!(args.is_empty());
                if children[0].getKind() != Kind::EQUAL {
                    return Node::null();
                }
                nm.mkNode(Kind::OR, (&children[0][0], &children[0][1].notNode()))
            }
            NOT_EQUIV_ELIM1 => {
                Assert!(children.len() == 1);
                Assert!(args.is_empty());
                if children[0].getKind() != Kind::NOT || children[0][0].getKind() != Kind::EQUAL {
                    return Node::null();
                }
                nm.mkNode(Kind::OR, (&children[0][0][0], &children[0][0][1]))
            }
            NOT_EQUIV_ELIM2 => {
                Assert!(children.len() == 1);
                Assert!(args.is_empty());
                if children[0].getKind() != Kind::NOT || children[0][0].getKind() != Kind::EQUAL {
                    return Node::null();
                }
                nm.mkNode(
                    Kind::OR,
                    (&children[0][0][0].notNode(), &children[0][0][1].notNode()),
                )
            }
            XOR_ELIM1 => {
                Assert!(children.len() == 1);
                Assert!(args.is_empty());
                if children[0].getKind() != Kind::XOR {
                    return Node::null();
                }
                nm.mkNode(Kind::OR, (&children[0][0], &children[0][1]))
            }
            XOR_ELIM2 => {
                Assert!(children.len() == 1);
                Assert!(args.is_empty());
                if children[0].getKind() != Kind::XOR {
                    return Node::null();
                }
                nm.mkNode(
                    Kind::OR,
                    (&children[0][0].notNode(), &children[0][1].notNode()),
                )
            }
            NOT_XOR_ELIM1 => {
                Assert!(children.len() == 1);
                Assert!(args.is_empty());
                if children[0].getKind() != Kind::NOT || children[0][0].getKind() != Kind::XOR {
                    return Node::null();
                }
                nm.mkNode(Kind::OR, (&children[0][0][0], &children[0][0][1].notNode()))
            }
            NOT_XOR_ELIM2 => {
                Assert!(children.len() == 1);
                Assert!(args.is_empty());
                if children[0].getKind() != Kind::NOT || children[0][0].getKind() != Kind::XOR {
                    return Node::null();
                }
                nm.mkNode(Kind::OR, (&children[0][0][0].notNode(), &children[0][0][1]))
            }
            ITE_ELIM1 => {
                Assert!(children.len() == 1);
                Assert!(args.is_empty());
                if children[0].getKind() != Kind::ITE {
                    return Node::null();
                }
                nm.mkNode(Kind::OR, (&children[0][0].notNode(), &children[0][1]))
            }
            ITE_ELIM2 => {
                Assert!(children.len() == 1);
                Assert!(args.is_empty());
                if children[0].getKind() != Kind::ITE {
                    return Node::null();
                }
                nm.mkNode(Kind::OR, (&children[0][0], &children[0][2]))
            }
            NOT_ITE_ELIM1 => {
                Assert!(children.len() == 1);
                Assert!(args.is_empty());
                if children[0].getKind() != Kind::NOT || children[0][0].getKind() != Kind::ITE {
                    return Node::null();
                }
                nm.mkNode(
                    Kind::OR,
                    (&children[0][0][0].notNode(), &children[0][0][1].notNode()),
                )
            }
            NOT_ITE_ELIM2 => {
                Assert!(children.len() == 1);
                Assert!(args.is_empty());
                if children[0].getKind() != Kind::NOT || children[0][0].getKind() != Kind::ITE {
                    return Node::null();
                }
                nm.mkNode(Kind::OR, (&children[0][0][0], &children[0][0][2].notNode()))
            }
            NOT_AND => {
                Assert!(children.len() == 1);
                Assert!(args.is_empty());
                if children[0].getKind() != Kind::NOT || children[0][0].getKind() != Kind::AND {
                    return Node::null();
                }
                let disjuncts: Vec<Node> = children[0][0].begin().map(|n| n.notNode()).collect();
                nm.mkNode(Kind::OR, &disjuncts)
            }
            CNF_AND_POS => {
                Assert!(children.is_empty());
                Assert!(args.len() == 2);
                let mut i = 0;
                if args[0].getKind() != Kind::AND
                    || !<dyn ProofRuleChecker>::getUInt32(&args[1], &mut i)
                    || i as usize >= args[0].getNumChildren()
                {
                    return Node::null();
                }
                nm.mkNode(Kind::OR, (&args[0].notNode(), &args[0][i as usize]))
            }
            CNF_AND_NEG => {
                Assert!(children.is_empty());
                Assert!(args.len() == 1);
                if args[0].getKind() != Kind::AND {
                    return Node::null();
                }
                let mut disjuncts = vec![args[0].clone()];
                disjuncts.extend(args[0].begin().map(|n| n.notNode()));
                nm.mkNode(Kind::OR, &disjuncts)
            }
            CNF_OR_POS => {
                Assert!(children.is_empty());
                Assert!(args.len() == 1);
                if args[0].getKind() != Kind::OR {
                    return Node::null();
                }
                let mut disjuncts = vec![args[0].notNode()];
                disjuncts.extend(args[0].begin().map(Node::from));
                nm.mkNode(Kind::OR, &disjuncts)
            }
            CNF_OR_NEG => {
                Assert!(children.is_empty());
                Assert!(args.len() == 2);
                let mut i = 0;
                if args[0].getKind() != Kind::OR
                    || !<dyn ProofRuleChecker>::getUInt32(&args[1], &mut i)
                    || i as usize >= args[0].getNumChildren()
                {
                    return Node::null();
                }
                nm.mkNode(Kind::OR, (&args[0], &args[0][i as usize].notNode()))
            }
            CNF_IMPLIES_POS => {
                Assert!(children.is_empty());
                Assert!(args.len() == 1);
                if args[0].getKind() != Kind::IMPLIES {
                    return Node::null();
                }
                let disjuncts = [
                    args[0].notNode(),
                    args[0][0].notNode(),
                    Node::from(&args[0][1]),
                ];
                nm.mkNode(Kind::OR, &disjuncts)
            }
            CNF_IMPLIES_NEG1 => {
                Assert!(children.is_empty());
                Assert!(args.len() == 1);
                if args[0].getKind() != Kind::IMPLIES {
                    return Node::null();
                }
                let disjuncts = [args[0].clone(), Node::from(&args[0][0])];
                nm.mkNode(Kind::OR, &disjuncts)
            }
            CNF_IMPLIES_NEG2 => {
                Assert!(children.is_empty());
                Assert!(args.len() == 1);
                if args[0].getKind() != Kind::IMPLIES {
                    return Node::null();
                }
                let disjuncts = [args[0].clone(), args[0][1].notNode()];
                nm.mkNode(Kind::OR, &disjuncts)
            }
            CNF_EQUIV_POS1 => {
                Assert!(children.is_empty());
                Assert!(args.len() == 1);
                if args[0].getKind() != Kind::EQUAL {
                    return Node::null();
                }
                let disjuncts = [
                    args[0].notNode(),
                    args[0][0].notNode(),
                    Node::from(&args[0][1]),
                ];
                nm.mkNode(Kind::OR, &disjuncts)
            }
            CNF_EQUIV_POS2 => {
                Assert!(children.is_empty());
                Assert!(args.len() == 1);
                if args[0].getKind() != Kind::EQUAL {
                    return Node::null();
                }
                let disjuncts = [
                    args[0].notNode(),
                    Node::from(&args[0][0]),
                    args[0][1].notNode(),
                ];
                nm.mkNode(Kind::OR, &disjuncts)
            }
            CNF_EQUIV_NEG1 => {
                Assert!(children.is_empty());
                Assert!(args.len() == 1);
                if args[0].getKind() != Kind::EQUAL {
                    return Node::null();
                }
                let disjuncts = [
                    args[0].clone(),
                    Node::from(&args[0][0]),
                    Node::from(&args[0][1]),
                ];
                nm.mkNode(Kind::OR, &disjuncts)
            }
            CNF_EQUIV_NEG2 => {
                Assert!(children.is_empty());
                Assert!(args.len() == 1);
                if args[0].getKind() != Kind::EQUAL {
                    return Node::null();
                }
                let disjuncts = [args[0].clone(), args[0][0].notNode(), args[0][1].notNode()];
                nm.mkNode(Kind::OR, &disjuncts)
            }
            CNF_XOR_POS1 => {
                Assert!(children.is_empty());
                Assert!(args.len() == 1);
                if args[0].getKind() != Kind::XOR {
                    return Node::null();
                }
                let disjuncts = [
                    args[0].notNode(),
                    Node::from(&args[0][0]),
                    Node::from(&args[0][1]),
                ];
                nm.mkNode(Kind::OR, &disjuncts)
            }
            CNF_XOR_POS2 => {
                Assert!(children.is_empty());
                Assert!(args.len() == 1);
                if args[0].getKind() != Kind::XOR {
                    return Node::null();
                }
                let disjuncts = [
                    args[0].notNode(),
                    args[0][0].notNode(),
                    args[0][1].notNode(),
                ];
                nm.mkNode(Kind::OR, &disjuncts)
            }
            CNF_XOR_NEG1 => {
                Assert!(children.is_empty());
                Assert!(args.len() == 1);
                if args[0].getKind() != Kind::XOR {
                    return Node::null();
                }
                let disjuncts = [
                    args[0].clone(),
                    args[0][0].notNode(),
                    Node::from(&args[0][1]),
                ];
                nm.mkNode(Kind::OR, &disjuncts)
            }
            CNF_XOR_NEG2 => {
                Assert!(children.is_empty());
                Assert!(args.len() == 1);
                if args[0].getKind() != Kind::XOR {
                    return Node::null();
                }
                let disjuncts = [
                    args[0].clone(),
                    Node::from(&args[0][0]),
                    args[0][1].notNode(),
                ];
                nm.mkNode(Kind::OR, &disjuncts)
            }
            CNF_ITE_POS1 => {
                Assert!(children.is_empty());
                Assert!(args.len() == 1);
                if args[0].getKind() != Kind::ITE {
                    return Node::null();
                }
                let disjuncts = [
                    args[0].notNode(),
                    args[0][0].notNode(),
                    Node::from(&args[0][1]),
                ];
                nm.mkNode(Kind::OR, &disjuncts)
            }
            CNF_ITE_POS2 => {
                Assert!(children.is_empty());
                Assert!(args.len() == 1);
                if args[0].getKind() != Kind::ITE {
                    return Node::null();
                }
                let disjuncts = [
                    args[0].notNode(),
                    Node::from(&args[0][0]),
                    Node::from(&args[0][2]),
                ];
                nm.mkNode(Kind::OR, &disjuncts)
            }
            CNF_ITE_POS3 => {
                Assert!(children.is_empty());
                Assert!(args.len() == 1);
                if args[0].getKind() != Kind::ITE {
                    return Node::null();
                }
                let disjuncts = [
                    args[0].notNode(),
                    Node::from(&args[0][1]),
                    Node::from(&args[0][2]),
                ];
                nm.mkNode(Kind::OR, &disjuncts)
            }
            CNF_ITE_NEG1 => {
                Assert!(children.is_empty());
                Assert!(args.len() == 1);
                if args[0].getKind() != Kind::ITE {
                    return Node::null();
                }
                let disjuncts = [args[0].clone(), args[0][0].notNode(), args[0][1].notNode()];
                nm.mkNode(Kind::OR, &disjuncts)
            }
            CNF_ITE_NEG2 => {
                Assert!(children.is_empty());
                Assert!(args.len() == 1);
                if args[0].getKind() != Kind::ITE {
                    return Node::null();
                }
                let disjuncts = [
                    args[0].clone(),
                    Node::from(&args[0][0]),
                    args[0][2].notNode(),
                ];
                nm.mkNode(Kind::OR, &disjuncts)
            }
            CNF_ITE_NEG3 => {
                Assert!(children.is_empty());
                Assert!(args.len() == 1);
                if args[0].getKind() != Kind::ITE {
                    return Node::null();
                }
                let disjuncts = [args[0].clone(), args[0][1].notNode(), args[0][2].notNode()];
                nm.mkNode(Kind::OR, &disjuncts)
            }
            SAT_REFUTATION | DRAT_REFUTATION | SAT_EXTERNAL_PROVE => {
                Assert!(
                    args.len()
                        == match id {
                            SAT_REFUTATION => 0,
                            SAT_EXTERNAL_PROVE => 1,
                            _ => 2,
                        }
                );
                nm.mkConst(&false)
            }
            _ => Node::null(),
        }
    }
}
