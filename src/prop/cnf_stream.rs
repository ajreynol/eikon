//! Port of src/prop/cnf_stream.{h,cpp}. Tracing, the unused notify policies
//! and the uncalled DIMACS exporter are omitted (docs/cvc5-changes.md).

use std::cell::Cell;
use std::rc::{Rc, Weak};

use crate::context::cdinsert_hashmap::CDInsertHashMap;
use crate::context::cdlist::CDList;
use crate::context::context::Context;
use crate::proof::clause_id::ClauseIdUndef;
use crate::prop::registrar::Registrar;
use crate::prop::sat_solver::SatSolver;
use crate::prop::sat_solver_types::{SatClause, SatLiteral};
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::THEORY_BOOL;
use crate::util::hash::HashSet;
use crate::util::resource_manager::Resource;
use crate::util::statistics_registry::StatisticsRegistry;
use crate::util::statistics_stats::{CodeTimer, IntStat, TimerStat};
use crate::{AlwaysAssertArgument, Assert, Kind, Node, TNode};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum FormulaLitPolicy {
    /// Keep reverse mappings for formulas as well as theory atoms.
    TRACK,
    #[default]
    INTERNAL,
}

pub type LiteralToNodeMap = CDInsertHashMap<SatLiteral, TNode>;
pub type NodeToLiteralMap = CDInsertHashMap<Node, SatLiteral>;

/// Translate Boolean formulas into clauses and keep the term-to-literal map
/// at the caller's context level. The solver and registrar are non-owning links.
pub struct CnfStream {
    base: EnvObj,
    pub(in crate::prop) d_stats: Statistics,
    pub(super) d_removable: Cell<bool>,
    d_registrar: Weak<dyn Registrar>,
    d_flitPolicy: FormulaLitPolicy,
    d_literalToNodeMap: LiteralToNodeMap,
    d_nodeToLiteralMap: NodeToLiteralMap,
    d_booleanVariables: CDList<TNode>,
    d_satSolver: Weak<dyn SatSolver>,
}

impl CnfStream {
    pub fn new(
        env: &Rc<Env>,
        satSolver: &Rc<dyn SatSolver>,
        registrar: &Rc<dyn Registrar>,
        c: &Context,
        flpol: Option<FormulaLitPolicy>,
        name: Option<&str>,
    ) -> Self {
        Self {
            base: EnvObj::new(env),
            d_stats: Statistics::new(&env.getStatisticsRegistry(), name.unwrap_or("")),
            d_removable: Cell::new(false),
            d_registrar: Rc::downgrade(registrar),
            d_flitPolicy: flpol.unwrap_or_default(),
            d_literalToNodeMap: CDInsertHashMap::new(c),
            d_nodeToLiteralMap: CDInsertHashMap::new(c),
            d_booleanVariables: CDList::new(c, None, None),
            d_satSolver: Rc::downgrade(satSolver),
        }
    }

    pub(super) fn assertClause(&self, _node: &TNode, literals: &[SatLiteral]) -> bool {
        let mut seen = HashSet::default();
        // Keep the first occurrence of each literal and leave complementary
        // literals for the SAT backend to handle.
        let clause = SatClause(
            literals
                .iter()
                .copied()
                .filter(|l| seen.insert(l.toInt()))
                .collect(),
        );
        self.satSolver().addClause(&clause, self.d_removable.get()) != ClauseIdUndef
    }

    pub fn hasLiteral(&self, n: &TNode) -> bool {
        self.d_nodeToLiteralMap.contains(&Node::from(n))
    }

    pub(super) fn ensureMappingForLiteral(&self, n: &TNode) {
        let lit = self.getLiteral(n);
        if !self.d_literalToNodeMap.contains(&lit) {
            self.d_literalToNodeMap.insert(&lit, n);
            // cvc5 builds a double negation when n is already negated
            // (docs/cvc5-changes.md, "Lazy CNF reverse mapping can retain an expired term").
            self.d_literalToNodeMap.insert(&!lit, &n.negate());
        }
    }

    pub fn ensureLiteral(&self, n: &TNode) {
        AlwaysAssertArgument!(
            self.hasLiteral(n) || n.getType(None).isBoolean(),
            n,
            "expected a Boolean node"
        );
        let _timer = CodeTimer::new(&self.d_stats.d_cnfConversionTime, Some(true));
        if self.hasLiteral(n) {
            self.ensureMappingForLiteral(n);
            return;
        }
        let atom = if n.getKind() == Kind::NOT { &n[0] } else { n };
        if self.base.env().theoryOf_node(atom) == THEORY_BOOL && !atom.isVar() {
            self.d_removable.set(false);
            self.toCNF(atom, false);
            self.ensureMappingForLiteral(atom);
        } else {
            self.convertAtom(atom);
        }
        if n.getKind() == Kind::NOT {
            self.cacheNegatedLiteral(n, !self.getLiteral(atom));
        }
    }

    pub(super) fn newLiteral(
        &self,
        node: &TNode,
        isTheoryAtom: bool,
        notifyTheory: bool,
        canEliminate: bool,
    ) -> SatLiteral {
        Assert!(node.getKind() != Kind::NOT);
        let lit = if self.hasLiteral(node) {
            self.getLiteral(node)
        } else {
            let solver = self.satSolver();
            let var = if node.getKind() == Kind::CONST_BOOLEAN {
                if *node.getConst::<bool>() {
                    solver.trueVar()
                } else {
                    solver.falseVar()
                }
            } else {
                let var = solver.newVar(isTheoryAtom, canEliminate);
                self.d_stats.d_numAtoms.inc();
                var
            };
            let lit = SatLiteral::new(var, false);
            self.d_nodeToLiteralMap.insert(&Node::from(node), &lit);
            self.d_nodeToLiteralMap.insert(&node.notNode(), &!lit);
            lit
        };

        if isTheoryAtom || self.d_flitPolicy == FormulaLitPolicy::TRACK {
            self.d_literalToNodeMap.insert_safe(&lit, node);
            self.d_literalToNodeMap.insert_safe(&!lit, &node.notNode());
        }
        if notifyTheory {
            // Preregistration may re-enter clausification to assert lemmas.
            let backupRemovable = self.d_removable.get();
            let registrar = self
                .d_registrar
                .upgrade()
                .expect("CnfStream's registrar must outlive it");
            registrar.notifySatLiteral(&Node::from(node));
            self.d_removable.set(backupRemovable);
        }
        lit
    }

    pub fn getNode(&self, literal: &SatLiteral) -> TNode {
        self.d_literalToNodeMap.index(literal).clone()
    }

    pub fn getTranslationCache(&self) -> &NodeToLiteralMap {
        &self.d_nodeToLiteralMap
    }

    pub fn getNodeCache(&self) -> &LiteralToNodeMap {
        &self.d_literalToNodeMap
    }

    pub fn getBooleanVariables(&self, outputVariables: &mut Vec<TNode>) {
        outputVariables.extend(self.d_booleanVariables.begin().map(|n| n.clone()));
    }

    pub(super) fn convertAtom(&self, node: &TNode) -> SatLiteral {
        Assert!(!self.hasLiteral(node));
        // Boolean skolems introduced for term positions are theory atoms.
        let isInternalBoolVar = node.isVar() && !self.base.env().isBooleanTermSkolem(node);
        if isInternalBoolVar {
            self.d_booleanVariables.push_back(node);
        }
        self.newLiteral(
            node,
            !isInternalBoolVar,
            !isInternalBoolVar,
            isInternalBoolVar,
        )
    }

    pub fn getLiteral(&self, node: &TNode) -> SatLiteral {
        *self.d_nodeToLiteralMap.index(&Node::from(node))
    }

    pub(super) fn cacheNegatedLiteral(&self, node: &TNode, lit: SatLiteral) {
        Assert!(node.getKind() == Kind::NOT);
        self.d_nodeToLiteralMap.insert_safe(&Node::from(node), &lit);
    }

    fn handleXor(&self, node: &TNode) {
        let a = self.getLiteral(&node[0]);
        let b = self.getLiteral(&node[1]);
        let lit = self.newLiteral(node, false, false, true);
        self.assertClause(&node.negate(), &[a, b, !lit]);
        self.assertClause(&node.negate(), &[!a, !b, !lit]);
        self.assertClause(node, &[a, !b, lit]);
        self.assertClause(node, &[!a, b, lit]);
    }

    fn handleOr(&self, node: &TNode) {
        let lit = self.newLiteral(node, false, false, true);
        let mut clause = Vec::with_capacity(node.getNumChildren() + 1);
        for child in node {
            let a = self.getLiteral(child);
            clause.push(a);
            self.assertClause(node, &[lit, !a]);
        }
        clause.push(!lit);
        self.assertClause(&node.negate(), &clause);
    }

    fn handleAnd(&self, node: &TNode) {
        let lit = self.newLiteral(node, false, false, true);
        let mut clause = Vec::with_capacity(node.getNumChildren() + 1);
        for child in node {
            let a = self.getLiteral(child);
            clause.push(!a);
            self.assertClause(&node.negate(), &[!lit, a]);
        }
        clause.push(lit);
        self.assertClause(node, &clause);
    }

    fn handleImplies(&self, node: &TNode) {
        let a = self.getLiteral(&node[0]);
        let b = self.getLiteral(&node[1]);
        let lit = self.newLiteral(node, false, false, true);
        self.assertClause(&node.negate(), &[!lit, !a, b]);
        self.assertClause(node, &[a, lit]);
        self.assertClause(node, &[!b, lit]);
    }

    fn handleIff(&self, node: &TNode) {
        let a = self.getLiteral(&node[0]);
        let b = self.getLiteral(&node[1]);
        let lit = self.newLiteral(node, false, false, true);
        self.assertClause(&node.negate(), &[!a, b, !lit]);
        self.assertClause(&node.negate(), &[a, !b, !lit]);
        self.assertClause(node, &[!a, !b, lit]);
        self.assertClause(node, &[a, b, lit]);
    }

    fn handleIte(&self, node: &TNode) {
        let condLit = self.getLiteral(&node[0]);
        let thenLit = self.getLiteral(&node[1]);
        let elseLit = self.getLiteral(&node[2]);
        let lit = self.newLiteral(node, false, false, true);
        self.assertClause(&node.negate(), &[!lit, thenLit, elseLit]);
        self.assertClause(&node.negate(), &[!lit, !condLit, thenLit]);
        self.assertClause(&node.negate(), &[!lit, condLit, elseLit]);
        self.assertClause(node, &[lit, !thenLit, !elseLit]);
        self.assertClause(node, &[lit, !condLit, !thenLit]);
        self.assertClause(node, &[lit, condLit, !elseLit]);
    }

    fn toCNF(&self, node: &TNode, negated: bool) -> SatLiteral {
        let mut visit = vec![(node, false)];
        while let Some((cur, childrenDone)) = visit.pop() {
            Assert!(cur.getType(None).isBoolean());
            if self.hasLiteral(cur) {
                continue;
            }
            let k = cur.getKind();
            let isIff = k == Kind::EQUAL && cur[0].getType(None).isBoolean();
            if !childrenDone
                && (matches!(
                    k,
                    Kind::NOT | Kind::XOR | Kind::ITE | Kind::IMPLIES | Kind::OR | Kind::AND
                ) || isIff)
            {
                // Walk children left to right before allocating the parent.
                visit.push((cur, true));
                for i in (0..cur.getNumChildren()).rev() {
                    visit.push((&cur[i], false));
                }
                continue;
            }
            Assert!(k == Kind::NOT || !childrenDone || !self.d_removable.get());
            match k {
                Kind::NOT => {
                    // A NOT of an atom is already cached by newLiteral.
                    // cvc5 leaves nested NOT unmapped (docs/cvc5-changes.md,
                    // "CNF conversion can look up an unmapped nested negation").
                    let lit = !self.getLiteral(&cur[0]);
                    self.cacheNegatedLiteral(cur, lit);
                }
                Kind::XOR => self.handleXor(cur),
                Kind::ITE => self.handleIte(cur),
                Kind::IMPLIES => self.handleImplies(cur),
                Kind::OR => self.handleOr(cur),
                Kind::AND => self.handleAnd(cur),
                Kind::EQUAL if isIff => self.handleIff(cur),
                _ => {
                    self.convertAtom(cur);
                }
            }
        }
        let nodeLit = self.getLiteral(node);
        if negated { !nodeLit } else { nodeLit }
    }

    fn convertAndAssertAnd(&self, node: &TNode, negated: bool) {
        if negated {
            let literals: Vec<_> = node.begin().map(|child| self.toCNF(child, true)).collect();
            self.assertClause(&node.negate(), &literals);
        } else {
            for child in node {
                self.convertAndAssert_internal(child, false);
            }
        }
    }

    fn convertAndAssertOr(&self, node: &TNode, negated: bool) {
        if negated {
            for child in node {
                self.convertAndAssert_internal(child, true);
            }
        } else {
            let literals: Vec<_> = node.begin().map(|child| self.toCNF(child, false)).collect();
            self.assertClause(node, &literals);
        }
    }

    fn convertAndAssertXor(&self, node: &TNode, negated: bool) {
        let p = self.toCNF(&node[0], false);
        let q = self.toCNF(&node[1], false);
        if negated {
            self.assertClause(&node.negate(), &[!p, q]);
            self.assertClause(&node.negate(), &[p, !q]);
        } else {
            self.assertClause(node, &[!p, !q]);
            self.assertClause(node, &[p, q]);
        }
    }

    fn convertAndAssertIff(&self, node: &TNode, negated: bool) {
        let p = self.toCNF(&node[0], false);
        let q = self.toCNF(&node[1], false);
        if negated {
            self.assertClause(&node.negate(), &[!p, !q]);
            self.assertClause(&node.negate(), &[p, q]);
        } else {
            self.assertClause(node, &[!p, q]);
            self.assertClause(node, &[p, !q]);
        }
    }

    fn convertAndAssertImplies(&self, node: &TNode, negated: bool) {
        if negated {
            self.convertAndAssert_internal(&node[0], false);
            self.convertAndAssert_internal(&node[1], true);
        } else {
            let p = self.toCNF(&node[0], false);
            let q = self.toCNF(&node[1], false);
            self.assertClause(node, &[!p, q]);
        }
    }

    fn convertAndAssertIte(&self, node: &TNode, negated: bool) {
        let p = self.toCNF(&node[0], false);
        let q = self.toCNF(&node[1], negated);
        let r = self.toCNF(&node[2], negated);
        let nnode = if negated {
            node.negate()
        } else {
            Node::from(node)
        };
        self.assertClause(&nnode, &[!p, q]);
        self.assertClause(&nnode, &[p, r]);
    }

    pub fn convertAndAssert(&self, node: &TNode, removable: bool, negated: bool) {
        self.d_removable.set(removable);
        let _timer = CodeTimer::new(&self.d_stats.d_cnfConversionTime, Some(true));
        self.convertAndAssert_internal(node, negated);
    }

    fn convertAndAssert_internal(&self, node: &TNode, negated: bool) {
        self.base.resourceManager().spendResource(Resource::CnfStep);
        match node.getKind() {
            Kind::AND => self.convertAndAssertAnd(node, negated),
            Kind::OR => self.convertAndAssertOr(node, negated),
            Kind::XOR => self.convertAndAssertXor(node, negated),
            Kind::IMPLIES => self.convertAndAssertImplies(node, negated),
            Kind::ITE => self.convertAndAssertIte(node, negated),
            Kind::NOT => self.convertAndAssert_internal(&node[0], !negated),
            Kind::EQUAL if node[0].getType(None).isBoolean() => {
                self.convertAndAssertIff(node, negated)
            }
            _ => {
                let nnode = if negated {
                    node.negate()
                } else {
                    Node::from(node)
                };
                let lit = self.toCNF(node, negated);
                self.assertClause(&nnode, &[lit]);
            }
        }
    }

    fn satSolver(&self) -> Rc<dyn SatSolver> {
        self.d_satSolver
            .upgrade()
            .expect("CnfStream's SAT solver must outlive it")
    }
}

pub(in crate::prop) struct Statistics {
    d_cnfConversionTime: TimerStat,
    pub(in crate::prop) d_numAtoms: IntStat,
}

impl Statistics {
    fn new(sr: &StatisticsRegistry, name: &str) -> Self {
        Self {
            d_cnfConversionTime: sr
                .registerTimer(&format!("{name}::CnfStream::cnfConversionTime"), None),
            d_numAtoms: sr.registerInt(&format!("{name}::CnfStream::numAtoms"), None),
        }
    }
}
