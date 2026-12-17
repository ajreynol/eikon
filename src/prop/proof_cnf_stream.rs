//! Port of src/prop/proof_cnf_stream.{h,cpp}. Tracing, the unused DIMACS
//! forwarding methods and the unreachable double negation branch of
//! `convertAndAssert` are omitted (docs/cvc5-changes.md).
//!
//! eikon: `convertAndAssert` spends a `CnfStep` resource per call, as
//! `CnfStream::convertAndAssert` does, where cvc5's spends none
//! (docs/cvc5-changes.md, "Proof-producing clausification spends no
//! resources").

use std::cell::Cell;
use std::rc::{Rc, Weak};

use crate::expr::node_builder::NodeBuilderArgs;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::prop::cnf_stream::CnfStream;
use crate::prop::prop_proof_manager::PropPfManager;
use crate::prop::sat_solver_types::SatLiteral;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::THEORY_BOOL;
use crate::util::resource_manager::Resource;
use crate::{AlwaysAssert, Assert, Kind, Node, ProofRule, Rational, TNode};

/// Clausification that records proofs of the propositional clauses.
pub struct ProofCnfStream {
    base: EnvObj,
    d_cnfStream: Weak<CnfStream>,
    d_input: Cell<bool>,
    d_ppm: Weak<PropPfManager>,
}

impl ProofCnfStream {
    /// The PropPfManager makes its proof CNF stream while it is being made,
    /// so it passes a `Weak` to itself.
    pub fn new(env: &Rc<Env>, cnfStream: &Rc<CnfStream>, ppm: &Weak<PropPfManager>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_cnfStream: Rc::downgrade(cnfStream),
            d_input: Cell::new(false),
            d_ppm: ppm.clone(),
        }
    }

    pub fn convertAndAssert(
        &self,
        node: &TNode,
        negated: bool,
        removable: bool,
        input: bool,
        pg: Option<&Rc<dyn ProofGenerator>>,
    ) {
        // Preregistration may re-enter the proof stream to add lemmas.
        let backupInput = self.d_input.replace(input);
        self.cnf().d_removable.set(removable);
        if let Some(pg) = pg {
            let toJustify = Self::signedNode(node, negated);
            self.ppm().getCnfProof().addLazyStep(
                &toJustify,
                pg,
                true,
                "ProofCnfStream::convertAndAssert:cnf",
                false,
            );
        }
        self.convertAndAssert_internal(node, negated);
        self.d_input.set(backupInput);
    }

    fn convertAndAssert_internal(&self, node: &TNode, negated: bool) {
        // eikon: as CnfStream::convertAndAssert does, so that resource limits
        // bound the same work with proofs as without (see the header)
        self.base.resourceManager().spendResource(Resource::CnfStep);
        match node.getKind() {
            Kind::AND => self.convertAndAssertAnd(node, negated),
            Kind::OR => self.convertAndAssertOr(node, negated),
            Kind::XOR => self.convertAndAssertXor(node, negated),
            Kind::IMPLIES => self.convertAndAssertImplies(node, negated),
            Kind::ITE => self.convertAndAssertIte(node, negated),
            Kind::NOT => {
                if negated {
                    self.addStep(
                        &Node::from(&node[0]),
                        ProofRule::NOT_NOT_ELIM,
                        &[node.notNode()],
                        &[],
                    );
                }
                self.convertAndAssert_internal(&node[0], !negated);
            }
            Kind::EQUAL if node[0].getType(None).isBoolean() => {
                self.convertAndAssertIff(node, negated)
            }
            _ => {
                let nnode = Self::signedNode(node, negated);
                let lit = self.toCNF(node, negated);
                self.assertClause(&nnode, &[lit], false);
            }
        }
    }

    fn convertAndAssertAnd(&self, node: &TNode, negated: bool) {
        if !negated {
            let prem = Node::from(node);
            for (i, conjunct) in node.begin().enumerate() {
                let index = self
                    .base
                    .nodeManager()
                    .mkConstInt(&Rational::from(i as u32));
                self.addStep(
                    &Node::from(conjunct),
                    ProofRule::AND_ELIM,
                    std::slice::from_ref(&prem),
                    &[index],
                );
                self.convertAndAssert_internal(conjunct, false);
            }
        } else {
            let lits: Vec<_> = node.begin().map(|child| self.toCNF(child, true)).collect();
            let disjuncts: Vec<_> = node.begin().map(TNode::notNode).collect();
            self.addClause(
                &disjuncts,
                ProofRule::NOT_AND,
                Some((node, true)),
                &[],
                &lits,
            );
        }
    }

    fn convertAndAssertOr(&self, node: &TNode, negated: bool) {
        if !negated {
            let lits: Vec<_> = node.begin().map(|child| self.toCNF(child, false)).collect();
            self.assertClause(&Node::from(node), &lits, true);
        } else {
            for (i, child) in node.begin().enumerate() {
                let index = self
                    .base
                    .nodeManager()
                    .mkConstInt(&Rational::from(i as u32));
                let prem = node.notNode();
                self.addStep(&child.notNode(), ProofRule::NOT_OR_ELIM, &[prem], &[index]);
                self.convertAndAssert_internal(child, true);
            }
        }
    }

    fn convertAndAssertXor(&self, node: &TNode, negated: bool) {
        let p = self.toCNF(&node[0], false);
        let q = self.toCNF(&node[1], false);
        if negated {
            self.addClause(
                (&node[0].notNode(), &node[1]),
                ProofRule::NOT_XOR_ELIM2,
                Some((node, negated)),
                &[],
                &[!p, q],
            );
            self.addClause(
                (&node[0], &node[1].notNode()),
                ProofRule::NOT_XOR_ELIM1,
                Some((node, negated)),
                &[],
                &[p, !q],
            );
        } else {
            self.addClause(
                (&node[0].notNode(), &node[1].notNode()),
                ProofRule::XOR_ELIM2,
                Some((node, negated)),
                &[],
                &[!p, !q],
            );
            self.addClause(
                (&node[0], &node[1]),
                ProofRule::XOR_ELIM1,
                Some((node, negated)),
                &[],
                &[p, q],
            );
        }
    }

    fn convertAndAssertIff(&self, node: &TNode, negated: bool) {
        let p = self.toCNF(&node[0], false);
        let q = self.toCNF(&node[1], false);
        if negated {
            self.addClause(
                (&node[0].notNode(), &node[1].notNode()),
                ProofRule::NOT_EQUIV_ELIM2,
                Some((node, negated)),
                &[],
                &[!p, !q],
            );
            self.addClause(
                (&node[0], &node[1]),
                ProofRule::NOT_EQUIV_ELIM1,
                Some((node, negated)),
                &[],
                &[p, q],
            );
        } else {
            self.addClause(
                (&node[0].notNode(), &node[1]),
                ProofRule::EQUIV_ELIM1,
                Some((node, negated)),
                &[],
                &[!p, q],
            );
            self.addClause(
                (&node[0], &node[1].notNode()),
                ProofRule::EQUIV_ELIM2,
                Some((node, negated)),
                &[],
                &[p, !q],
            );
        }
    }

    fn convertAndAssertImplies(&self, node: &TNode, negated: bool) {
        if !negated {
            let p = self.toCNF(&node[0], false);
            let q = self.toCNF(&node[1], false);
            self.addClause(
                (&node[0].notNode(), &node[1]),
                ProofRule::IMPLIES_ELIM,
                Some((node, false)),
                &[],
                &[!p, q],
            );
        } else {
            self.convertAndAssert_internal(&node[0], false);
            self.addStep(
                &Node::from(&node[0]),
                ProofRule::NOT_IMPLIES_ELIM1,
                &[node.notNode()],
                &[],
            );
            self.convertAndAssert_internal(&node[1], true);
            let prem = node.notNode();
            self.addStep(
                &node[1].notNode(),
                ProofRule::NOT_IMPLIES_ELIM2,
                &[prem],
                &[],
            );
        }
    }

    fn convertAndAssertIte(&self, node: &TNode, negated: bool) {
        let p = self.toCNF(&node[0], false);
        let q = self.toCNF(&node[1], negated);
        let r = self.toCNF(&node[2], negated);
        let rules = if negated {
            [ProofRule::NOT_ITE_ELIM1, ProofRule::NOT_ITE_ELIM2]
        } else {
            [ProofRule::ITE_ELIM1, ProofRule::ITE_ELIM2]
        };
        self.addClause(
            (&node[0].notNode(), &Self::signedNode(&node[1], negated)),
            rules[0],
            Some((node, negated)),
            &[],
            &[!p, q],
        );
        self.addClause(
            (&node[0], &Self::signedNode(&node[2], negated)),
            rules[1],
            Some((node, negated)),
            &[],
            &[p, r],
        );
    }

    pub fn ensureLiteral(&self, n: &TNode, input: bool) {
        let cnf = self.cnf();
        if cnf.hasLiteral(n) {
            cnf.ensureMappingForLiteral(n);
            return;
        }
        let atom = if n.getKind() == Kind::NOT { &n[0] } else { n };
        let lit = if self.base.env().theoryOf_node(atom) == THEORY_BOOL && !atom.isVar() {
            cnf.d_removable.set(false);
            let backupInput = self.d_input.replace(input);
            let lit = self.toCNF(atom, false);
            self.d_input.set(backupInput);
            cnf.ensureMappingForLiteral(atom);
            lit
        } else {
            cnf.convertAtom(atom)
        };
        if n.getKind() == Kind::NOT {
            cnf.cacheNegatedLiteral(n, !lit);
        }
    }

    pub fn hasLiteral(&self, node: &TNode) -> bool {
        self.cnf().hasLiteral(node)
    }

    pub fn getLiteral(&self, node: &TNode) -> SatLiteral {
        self.cnf().getLiteral(node)
    }

    pub fn getBooleanVariables(&self, outputVariables: &mut Vec<TNode>) {
        self.cnf().getBooleanVariables(outputVariables);
    }

    fn toCNF(&self, node: &TNode, negated: bool) -> SatLiteral {
        let cnf = self.cnf();
        let lit = if cnf.hasLiteral(node) {
            cnf.getLiteral(node)
        } else {
            match node.getKind() {
                Kind::AND => self.handleAnd(node),
                Kind::OR => self.handleOr(node),
                Kind::XOR => self.handleXor(node),
                Kind::IMPLIES => self.handleImplies(node),
                Kind::ITE => self.handleIte(node),
                Kind::NOT => {
                    let lit = self.toCNF(&node[0], true);
                    cnf.cacheNegatedLiteral(node, lit);
                    lit
                }
                Kind::EQUAL if node[0].getType(None).isBoolean() => self.handleIff(node),
                _ => cnf.convertAtom(node),
            }
        };
        if negated { !lit } else { lit }
    }

    fn handleAnd(&self, node: &TNode) -> SatLiteral {
        let cnf = self.cnf();
        Assert!(!cnf.d_removable.get());
        let mut clause: Vec<_> = node.begin().map(|n| self.toCNF(n, true)).collect();
        let lit = cnf.newLiteral(node, false, false, true);
        let nm = self.base.nodeManager();
        let arg = Node::from(node);
        for (i, child) in node.begin().enumerate() {
            // The clause is built before its index, as in cvc5.
            let clauseNode = nm.mkNode(Kind::OR, (&node.notNode(), child));
            let index = nm.mkConstInt(&Rational::from(i as u32));
            self.addClauseNode(
                &clauseNode,
                ProofRule::CNF_AND_POS,
                &[],
                &[arg.clone(), index],
                &[!lit, !clause[i]],
            );
        }
        clause.push(lit);
        let mut disjuncts = vec![arg.clone()];
        disjuncts.extend(node.begin().map(TNode::notNode));
        self.addClause(&disjuncts, ProofRule::CNF_AND_NEG, None, &[arg], &clause);
        lit
    }

    fn handleOr(&self, node: &TNode) -> SatLiteral {
        let cnf = self.cnf();
        Assert!(!cnf.d_removable.get());
        let mut clause: Vec<_> = node.begin().map(|n| self.toCNF(n, false)).collect();
        let lit = cnf.newLiteral(node, false, false, true);
        let nm = self.base.nodeManager();
        let arg = Node::from(node);
        for (i, child) in node.begin().enumerate() {
            // The clause is built before its index, as in cvc5.
            let clauseNode = nm.mkNode(Kind::OR, (node, &child.notNode()));
            let index = nm.mkConstInt(&Rational::from(i as u32));
            self.addClauseNode(
                &clauseNode,
                ProofRule::CNF_OR_NEG,
                &[],
                &[arg.clone(), index],
                &[lit, !clause[i]],
            );
        }
        clause.push(!lit);
        let mut disjuncts = vec![node.notNode()];
        disjuncts.extend(node.begin().map(Node::from));
        self.addClause(&disjuncts, ProofRule::CNF_OR_POS, None, &[arg], &clause);
        lit
    }

    fn handleXor(&self, node: &TNode) -> SatLiteral {
        let cnf = self.cnf();
        Assert!(!cnf.d_removable.get());
        let a = self.toCNF(&node[0], false);
        let b = self.toCNF(&node[1], false);
        let lit = cnf.newLiteral(node, false, false, true);
        let args = [Node::from(node)];
        self.addClause(
            (&node.notNode(), &node[0], &node[1]),
            ProofRule::CNF_XOR_POS1,
            None,
            &args,
            &[a, b, !lit],
        );
        self.addClause(
            (&node.notNode(), &node[0].notNode(), &node[1].notNode()),
            ProofRule::CNF_XOR_POS2,
            None,
            &args,
            &[!a, !b, !lit],
        );
        self.addClause(
            (node, &node[0], &node[1].notNode()),
            ProofRule::CNF_XOR_NEG2,
            None,
            &args,
            &[a, !b, lit],
        );
        self.addClause(
            (node, &node[0].notNode(), &node[1]),
            ProofRule::CNF_XOR_NEG1,
            None,
            &args,
            &[!a, b, lit],
        );
        lit
    }

    fn handleIff(&self, node: &TNode) -> SatLiteral {
        let a = self.toCNF(&node[0], false);
        let b = self.toCNF(&node[1], false);
        let lit = self.cnf().newLiteral(node, false, false, true);
        let args = [Node::from(node)];
        self.addClause(
            (&node.notNode(), &node[0].notNode(), &node[1]),
            ProofRule::CNF_EQUIV_POS1,
            None,
            &args,
            &[!a, b, !lit],
        );
        self.addClause(
            (&node.notNode(), &node[0], &node[1].notNode()),
            ProofRule::CNF_EQUIV_POS2,
            None,
            &args,
            &[a, !b, !lit],
        );
        self.addClause(
            (node, &node[0].notNode(), &node[1].notNode()),
            ProofRule::CNF_EQUIV_NEG2,
            None,
            &args,
            &[!a, !b, lit],
        );
        self.addClause(
            (node, &node[0], &node[1]),
            ProofRule::CNF_EQUIV_NEG1,
            None,
            &args,
            &[a, b, lit],
        );
        lit
    }

    fn handleImplies(&self, node: &TNode) -> SatLiteral {
        let cnf = self.cnf();
        Assert!(!cnf.d_removable.get());
        let a = self.toCNF(&node[0], false);
        let b = self.toCNF(&node[1], false);
        let lit = cnf.newLiteral(node, false, false, true);
        let args = [Node::from(node)];
        self.addClause(
            (&node.notNode(), &node[0].notNode(), &node[1]),
            ProofRule::CNF_IMPLIES_POS,
            None,
            &args,
            &[!lit, !a, b],
        );
        self.addClause(
            (node, &node[0]),
            ProofRule::CNF_IMPLIES_NEG1,
            None,
            &args,
            &[a, lit],
        );
        self.addClause(
            (node, &node[1].notNode()),
            ProofRule::CNF_IMPLIES_NEG2,
            None,
            &args,
            &[!b, lit],
        );
        lit
    }

    fn handleIte(&self, node: &TNode) -> SatLiteral {
        let cnf = self.cnf();
        Assert!(!cnf.d_removable.get());
        let cond = self.toCNF(&node[0], false);
        let then = self.toCNF(&node[1], false);
        let other = self.toCNF(&node[2], false);
        let lit = cnf.newLiteral(node, false, false, true);
        let args = [Node::from(node)];
        self.addClause(
            (&node.notNode(), &node[1], &node[2]),
            ProofRule::CNF_ITE_POS3,
            None,
            &args,
            &[!lit, then, other],
        );
        self.addClause(
            (&node.notNode(), &node[0].notNode(), &node[1]),
            ProofRule::CNF_ITE_POS1,
            None,
            &args,
            &[!lit, !cond, then],
        );
        self.addClause(
            (&node.notNode(), &node[0], &node[2]),
            ProofRule::CNF_ITE_POS2,
            None,
            &args,
            &[!lit, cond, other],
        );
        self.addClause(
            (node, &node[1].notNode(), &node[2].notNode()),
            ProofRule::CNF_ITE_NEG3,
            None,
            &args,
            &[lit, !then, !other],
        );
        self.addClause(
            (node, &node[0].notNode(), &node[1].notNode()),
            ProofRule::CNF_ITE_NEG1,
            None,
            &args,
            &[lit, !cond, !then],
        );
        self.addClause(
            (node, &node[0], &node[2].notNode()),
            ProofRule::CNF_ITE_NEG2,
            None,
            &args,
            &[lit, cond, !other],
        );
        lit
    }

    /// Add the clause of `disjuncts`, justified by `rule` from `premise`, a
    /// node and whether it is negated. As in cvc5, the clause is built before
    /// the negated premise.
    fn addClause(
        &self,
        disjuncts: impl NodeBuilderArgs,
        rule: ProofRule,
        premise: Option<(&TNode, bool)>,
        args: &[Node],
        lits: &[SatLiteral],
    ) {
        let clause = self.base.nodeManager().mkNode(Kind::OR, disjuncts);
        let children: Vec<Node> = premise
            .map(|(node, negated)| Self::signedNode(node, negated))
            .into_iter()
            .collect();
        self.addClauseNode(&clause, rule, &children, args, lits);
    }

    fn addClauseNode(
        &self,
        clause: &Node,
        rule: ProofRule,
        children: &[Node],
        args: &[Node],
        lits: &[SatLiteral],
    ) {
        self.addStep(clause, rule, children, args);
        self.assertClause(clause, lits, true);
    }

    fn addStep(&self, fact: &Node, rule: ProofRule, children: &[Node], args: &[Node]) {
        let pf = self.ppm().getCnfProof();
        AlwaysAssert!(pf.addStep(fact, rule, children, args, false, CDPOverwrite::ASSUME_ONLY));
    }

    fn assertClause(&self, clause: &Node, lits: &[SatLiteral], normalize: bool) {
        self.ppm()
            .normalizeAndRegister(clause, self.d_input.get(), normalize);
        self.cnf().assertClause(clause, lits);
    }

    fn signedNode(node: &TNode, negated: bool) -> Node {
        if negated {
            node.notNode()
        } else {
            Node::from(node)
        }
    }

    fn cnf(&self) -> Rc<CnfStream> {
        self.d_cnfStream
            .upgrade()
            .expect("CnfStream must outlive ProofCnfStream")
    }

    fn ppm(&self) -> Rc<PropPfManager> {
        self.d_ppm
            .upgrade()
            .expect("PropPfManager must outlive ProofCnfStream")
    }
}
