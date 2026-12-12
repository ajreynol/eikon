//! Port of src/theory/uf/eq_proof.{h,cpp}.
//!
//! Intermediate steps over curried applications can have null conclusions.
//! Conversion expands these steps into the proof checker's rules.

use std::rc::Rc;

use super::equality_engine_types::MergeReasonType::{self, *};
use crate::expr::metakind::metakind;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::CDPOverwrite;
use crate::proof::proof_node_algorithm::getCongRule;
use crate::proof::proof_rule_checker::ProofRuleChecker;
use crate::proof::trust_id::TrustId;
use crate::util::hash::{HashMap, HashSet};
use crate::{Kind, Node, NodeManager, ProofRule, TNode};
use ProofRule::*;

/// Equality-engine reasoning in the rule vocabulary of MergeReasonType.
#[derive(Clone, Debug)]
pub struct EqProof {
    pub d_id: MergeReasonType,
    pub d_node: Node,
    pub d_children: Vec<Rc<EqProof>>,
}

impl EqProof {
    /// Adds this derivation to a proof with automatic symmetry and returns its
    /// conclusion. Boolean predicate equalities become literals at the root.
    pub fn addToProof(&self, p: &CDProof) -> Option<Node> {
        let mut conversion = EqProofConversion {
            d_proof: p,
            d_visited: HashMap::default(),
            d_assumptions: HashSet::default(),
        };
        let conclusion = conversion.addToProof(self)?;
        let Some(constant) = boolConstantIndex(&conclusion) else {
            return p.hasFact(&conclusion).then_some(conclusion);
        };
        let term = &conclusion[1 - constant];
        let (rule, literal) = if *conclusion[constant].getConst::<bool>() {
            (TRUE_ELIM, Node::from(term))
        } else {
            (FALSE_ELIM, term.notNode())
        };
        // Eliminating an intro back to its own assumption would be cyclic.
        if !conversion.d_assumptions.contains(&literal) && !p.hasStep(&literal) {
            conversion.step(
                &literal,
                rule,
                &[term.eqNode(&conclusion[constant])],
                &[],
                true,
            )?;
        }
        p.hasFact(&literal).then_some(literal)
    }
}

struct EqProofConversion<'a> {
    d_proof: &'a CDProof,
    d_visited: HashMap<Node, Node>,
    d_assumptions: HashSet<Node>,
}

fn boolConstantIndex(eq: &TNode) -> Option<usize> {
    if eq.getKind() != Kind::EQUAL {
        return None;
    }
    match (
        eq[0].getKind() == Kind::CONST_BOOLEAN,
        eq[1].getKind() == Kind::CONST_BOOLEAN,
    ) {
        (true, false) => Some(0),
        (false, true) => Some(1),
        _ => None,
    }
}

fn disequalityTermIndex(eq: &TNode) -> Option<usize> {
    let constant = boolConstantIndex(eq)?;
    (eq[1 - constant].getKind() == Kind::EQUAL && !*eq[constant].getConst::<bool>())
        .then_some(1 - constant)
}

fn cleanReflPremises(premises: &mut Vec<Node>) {
    premises.retain(|eq| eq[0] != eq[1]);
}

/// Searches premises in their existing order and orients the chosen links.
fn buildTransitivityChain(conclusion: &TNode, premises: &[Node]) -> Option<Vec<Node>> {
    fn search(
        from: &TNode,
        to: &TNode,
        premises: &[Node],
        path: &mut Vec<Node>,
        used: &mut [bool],
    ) -> bool {
        for (i, premise) in premises.iter().enumerate() {
            if used[i] {
                continue;
            }
            let (next, oriented) = if premise[0] == *from {
                (&premise[1], premise.clone())
            } else if premise[1] == *from {
                (&premise[0], from.eqNode(&premise[0]))
            } else {
                continue;
            };
            path.push(oriented);
            used[i] = true;
            if next == to || search(next, to, premises, path, used) {
                return true;
            }
            used[i] = false;
            path.pop();
        }
        false
    }

    let mut path = Vec::new();
    let mut used = vec![false; premises.len()];
    search(
        &conclusion[0],
        &conclusion[1],
        premises,
        &mut path,
        &mut used,
    )
    .then_some(path)
}

impl EqProofConversion<'_> {
    fn step(
        &self,
        conclusion: &Node,
        rule: ProofRule,
        children: &[Node],
        args: &[Node],
        ensureChildren: bool,
    ) -> Option<()> {
        self.d_proof
            .addStep(
                conclusion,
                rule,
                children,
                args,
                ensureChildren,
                CDPOverwrite::ASSUME_ONLY,
            )
            .then_some(())
    }

    fn refl(&self, eq: &Node) -> Option<()> {
        self.step(eq, REFL, &[], &[Node::from(&eq[0])], true)
    }

    fn congruence(&self, eq: &Node, children: &[Node]) -> Option<()> {
        let mut args = Vec::new();
        let rule = getCongRule(&Node::from(&eq[0]), &mut args);
        self.step(eq, rule, children, &args, true)
    }

    fn addToProof(&mut self, proof: &EqProof) -> Option<Node> {
        let node = &proof.d_node;
        if let Some(previous) = self.d_visited.get(node) {
            return Some(previous.clone());
        }
        let conclusion = match proof.d_id {
            MERGED_THROUGH_EQUALITY => self.addAssumption(node)?,
            _ if node.isNull() => return None,
            _ if proof.d_id == MERGED_THROUGH_REFLEXIVITY
                || (node.getKind() == Kind::EQUAL && node[0] == node[1]) =>
            {
                let eq = if node.getKind() == Kind::EQUAL {
                    node.clone()
                } else {
                    node.eqNode(node)
                };
                self.refl(&eq)?;
                eq
            }
            MERGED_THROUGH_CONSTANTS => self.addConstantProof(proof)?,
            MERGED_THROUGH_TRANS => self.addTransitivityProof(proof)?,
            MERGED_THROUGH_CONGRUENCE => self.addCongruenceProof(proof)?,
            MERGED_THROUGH_REFLEXIVITY => unreachable!(),
        };
        self.d_visited.insert(node.clone(), conclusion.clone());
        Some(conclusion)
    }

    fn trackAssumption(&mut self, fact: &Node) {
        self.d_assumptions.insert(fact.clone());
        let symmetric = CDProof::getSymmFact(fact);
        if !symmetric.isNull() {
            self.d_assumptions.insert(symmetric);
        }
    }

    fn addAssumption(&mut self, fact: &Node) -> Option<Node> {
        if let Some(constant) = boolConstantIndex(fact) {
            let atom = &fact[1 - constant];
            let (rule, premise) = if *fact[constant].getConst::<bool>() {
                (TRUE_INTRO, Node::from(atom))
            } else {
                (FALSE_INTRO, atom.notNode())
            };
            self.trackAssumption(&premise);
            self.step(&atom.eqNode(&fact[constant]), rule, &[premise], &[], false)?;
            self.trackAssumption(fact);
            return Some(fact.clone());
        }

        self.step(fact, ASSUME, &[], std::slice::from_ref(fact), true)?;
        self.trackAssumption(fact);
        if fact.getKind() == Kind::EQUAL {
            return Some(fact.clone());
        }
        let (atom, polarity, rule) = if fact.getKind() == Kind::NOT {
            (&fact[0], false, FALSE_INTRO)
        } else {
            (fact.as_ref(), true, TRUE_INTRO)
        };
        let conclusion = atom.eqNode(&fact.getNodeManager().mkConst(&polarity));
        self.step(&conclusion, rule, std::slice::from_ref(fact), &[], true)?;
        self.trackAssumption(&conclusion);
        Some(conclusion)
    }

    fn addConstantProof(&mut self, proof: &EqProof) -> Option<Node> {
        let fact = &proof.d_node;
        let nm = fact.getNodeManager();
        if proof.d_children.is_empty() {
            self.step(
                fact,
                MACRO_SR_PRED_INTRO,
                &[],
                std::slice::from_ref(fact),
                true,
            )?;
            // Inside transitivity the engine can supply the constant
            // disequality already expressed as an equality to false.
            if fact.getKind() == Kind::EQUAL {
                return Some(fact.clone());
            }
            let eq = fact[0].eqNode(&nm.mkConst(&false));
            self.step(&eq, FALSE_INTRO, std::slice::from_ref(fact), &[], true)?;
            return Some(eq);
        }
        let premises: Vec<_> = proof
            .d_children
            .iter()
            .map(|child| self.addToProof(child))
            .collect::<Option<_>>()?;
        let term = &fact[0];
        let mut subChildren = Vec::new();
        let mut constChildren = Vec::new();
        if term.getMetaKind() == metakind::PARAMETERIZED {
            constChildren.push(term.getOperator());
        }
        for child in term.begin() {
            let constant = if child.isConst() {
                self.refl(&child.eqNode(child))?;
                child
            } else {
                premises.iter().find_map(|eq| {
                    (0..2)
                        .find_map(|i| (eq[i] == *child && eq[1 - i].isConst()).then(|| &eq[1 - i]))
                })?
            };
            subChildren.push(child.eqNode(constant));
            constChildren.push(Node::from(constant));
        }
        let app = nm.mkNode(term.getKind(), constChildren);
        self.addEvaluatedCongruence(fact, &app, &subChildren)?;
        Some(fact.clone())
    }

    fn addEvaluatedCongruence(&self, eq: &Node, app: &Node, children: &[Node]) -> Option<()> {
        let evaluated = app.eqNode(&eq[1]);
        self.step(
            &evaluated,
            MACRO_SR_PRED_INTRO,
            &[],
            std::slice::from_ref(&evaluated),
            true,
        )?;
        let congruent = eq[0].eqNode(app);
        self.congruence(&congruent, children)?;
        self.step(eq, TRANS, &[congruent, evaluated], &[], true)
    }

    fn addTransitivityProof(&mut self, proof: &EqProof) -> Option<Node> {
        let fact = &proof.d_node;
        let conclusion = if fact.getKind() == Kind::NOT {
            fact[0].eqNode(&fact.getNodeManager().mkConst(&false))
        } else {
            fact.clone()
        };
        if self.d_assumptions.contains(&conclusion) {
            return Some(conclusion);
        }
        let mut children = Vec::new();
        for child in &proof.d_children {
            if child.d_id == MERGED_THROUGH_CONGRUENCE && child.d_node.isNull() {
                for premise in &child.d_children {
                    children.push(self.addToProof(premise)?);
                }
            } else {
                children.push(self.addToProof(child)?);
            }
        }
        cleanReflPremises(&mut children);
        // Premise reconstruction can discover the conclusion as an assumption.
        if self.d_assumptions.contains(&conclusion) {
            return Some(conclusion);
        }
        if let Some((i, term)) = children
            .iter()
            .enumerate()
            .find_map(|(i, eq)| disequalityTermIndex(eq).map(|term| (i, term)))
        {
            let disequality = children.remove(i);
            self.expandTransitivityForDisequalities(&conclusion, &disequality, term, &children)?;
        } else if !self.expandTransitivityForTheoryDisequalities(&conclusion, &children)? {
            let chain = buildTransitivityChain(&conclusion, &children)?;
            if chain.len() > 1 {
                self.step(&conclusion, TRANS, &chain, &[], true)?;
            }
        }
        Some(conclusion)
    }

    fn expandTransitivityForDisequalities(
        &self,
        conclusion: &Node,
        disequality: &Node,
        term: usize,
        premises: &[Node],
    ) -> Option<()> {
        let from = &disequality[term];
        let Some(constant) = boolConstantIndex(conclusion) else {
            // The equality and its negation give a chain between true and false.
            let eq = Node::from(from);
            self.proveTransitivity(&eq, premises)?;
            let positive = eq.eqNode(&conclusion.getNodeManager().mkConst(&true));
            self.step(&positive, TRUE_INTRO, &[eq], &[], true)?;
            let chain = buildTransitivityChain(conclusion, &[disequality.clone(), positive])?;
            return self.step(conclusion, TRANS, &chain, &[], true);
        };
        let to = &conclusion[1 - constant];
        let falsity = &conclusion[constant];
        let targets = self.disequalitySubstitution(from, to, premises)?;
        let substitutions = [targets[0].eqNode(&from[0]), targets[1].eqNode(&from[1])];
        let congruent = targets[0].eqNode(targets[1]).eqNode(from);
        self.congruence(&congruent, &substitutions)?;
        let original = from.eqNode(falsity);
        let transported = congruent[0].eqNode(falsity);
        if !self.d_assumptions.contains(&transported) {
            self.step(&transported, TRANS, &[congruent, original], &[], true)?;
        }
        let expected = to.eqNode(falsity);
        // Compare the built substitution with the requested orientation. See
        // "Reversed disequality substitution builds a mismatched TRANS step".
        if expected != transported {
            self.step(
                &expected,
                MACRO_SR_PRED_TRANSFORM,
                &[transported],
                std::slice::from_ref(&expected),
                true,
            )?;
        }
        Some(())
    }

    fn disequalitySubstitution<'a>(
        &self,
        from: &TNode,
        to: &'a TNode,
        premises: &[Node],
    ) -> Option<[&'a TNode; 2]> {
        for targets in [[&to[0], &to[1]], [&to[1], &to[0]]] {
            let equalities = [from[0].eqNode(targets[0]), from[1].eqNode(targets[1])];
            let chains: Option<Vec<_>> = equalities
                .iter()
                .map(|eq| {
                    if eq[0] == eq[1] || self.d_assumptions.contains(eq) {
                        Some(Vec::new())
                    } else {
                        buildTransitivityChain(eq, premises)
                    }
                })
                .collect();
            let Some(chains) = chains else {
                continue;
            };
            for (eq, chain) in equalities.iter().zip(chains) {
                if eq[0] == eq[1] {
                    self.refl(eq)?;
                } else if chain.len() > 1 {
                    self.step(eq, TRANS, &chain, &[], true)?;
                }
            }
            return Some(targets);
        }
        None
    }

    fn proveTransitivity(&self, conclusion: &Node, premises: &[Node]) -> Option<()> {
        if self.d_assumptions.contains(conclusion) {
            return Some(());
        }
        let chain = buildTransitivityChain(conclusion, premises)?;
        if chain.len() > 1 {
            self.step(conclusion, TRANS, &chain, &[], true)?;
        }
        Some(())
    }

    fn expandTransitivityForTheoryDisequalities(
        &self,
        conclusion: &Node,
        premises: &[Node],
    ) -> Option<bool> {
        // Pinned cvc5 misses false on the left. See "Theory disequality
        // expansion misses false on the left".
        let Some(i) = disequalityTermIndex(conclusion) else {
            return Some(false);
        };
        let terms = &conclusion[i];
        let constants = [0, 1].map(|j| {
            premises.iter().find_map(|premise| {
                (0..2).find_map(|k| {
                    (premise[k] == terms[j] && premise[1 - k].isConst()).then(|| &premise[1 - k])
                })
            })
        });
        let [Some(a), Some(b)] = constants else {
            return Some(false);
        };
        let termsFirst = terms.eqNode(&conclusion[1 - i]);
        self.addEvaluatedCongruence(
            &termsFirst,
            &a.eqNode(b),
            &[terms[0].eqNode(a), terms[1].eqNode(b)],
        )?;
        Some(true)
    }

    fn reduceNestedCongruence(
        &mut self,
        proof: &EqProof,
        i: usize,
        rows: &mut [Vec<Node>],
        isNary: bool,
    ) -> Option<()> {
        match proof.d_id {
            MERGED_THROUGH_CONGRUENCE => {
                let [prefix, last] = proof.d_children.as_slice() else {
                    return None;
                };
                rows[i].push(self.addToProof(last)?);
                if i > 1 {
                    self.reduceNestedCongruence(prefix, i - 1, rows, isNary)?;
                } else if prefix.d_id != MERGED_THROUGH_REFLEXIVITY {
                    rows[0].push(self.addToProof(prefix)?);
                }
            }
            MERGED_THROUGH_TRANS => {
                if isNary && !proof.d_node.isNull() {
                    // A concrete n-ary prefix may cover several argument positions.
                    rows[i].push(self.addToProof(proof)?);
                } else {
                    for child in &proof.d_children {
                        if child.d_id == MERGED_THROUGH_CONGRUENCE {
                            self.reduceNestedCongruence(child, i, rows, isNary)?;
                        } else {
                            rows[i].push(self.addToProof(child)?);
                        }
                    }
                }
            }
            _ => return None,
        }
        Some(())
    }

    fn addCongruenceProof(&mut self, proof: &EqProof) -> Option<Node> {
        let fact = &proof.d_node;
        let nm = fact.getNodeManager();
        let kind = fact[0].getKind();
        let isNary = NodeManager::isNAryKind(kind);
        let arity = fact[0].getNumChildren().max(fact[1].getNumChildren());
        let mut rows = vec![Vec::new(); arity + 1];
        self.reduceNestedCongruence(proof, arity, &mut rows, isNary)?;
        if self.d_assumptions.contains(fact) {
            return Some(fact.clone());
        }
        let mut conclusion = fact.clone();
        if isNary {
            let empty = rows[1..].iter().take_while(|row| row.is_empty()).count();
            if empty > 0 {
                rows.drain(1..=empty);
                let regroup = |app: &TNode| {
                    let prefix = (empty + 1).checked_sub(arity - app.getNumChildren())?;
                    let head = nm.mkNode(kind, app.begin().take(prefix).collect::<Vec<_>>());
                    let args = std::iter::once(head)
                        .chain(app.begin().skip(prefix).map(Node::from))
                        .collect::<Vec<_>>();
                    Some(nm.mkNode(kind, args))
                };
                let left = regroup(&fact[0])?;
                let right = regroup(&fact[1])?;
                conclusion = left.eqNode(&right);
            }
        }
        let hasOperatorEquality = !rows[0].is_empty();
        let mut children = Vec::new();
        for (i, row) in rows
            .iter_mut()
            .enumerate()
            .skip(usize::from(!hasOperatorEquality))
        {
            let eq = if i == 0 {
                conclusion[0]
                    .getOperator()
                    .eqNode(&conclusion[1].getOperator())
            } else {
                conclusion[0][i - 1].eqNode(&conclusion[1][i - 1])
            };
            if eq[0] == eq[1] {
                self.refl(&eq)?;
            } else {
                cleanReflPremises(row);
                if !self.d_proof.hasFact(&eq)
                    && !row.iter().any(|child| CDProof::isSame(child, &eq))
                {
                    self.proveTransitivity(&eq, row)?;
                }
            }
            children.push(eq);
        }
        if hasOperatorEquality {
            let kind = <dyn ProofRuleChecker>::mkKindNode(&nm, Kind::APPLY_UF);
            self.step(&conclusion, HO_CONG, &children, &[kind], true)?;
        } else {
            self.congruence(&conclusion, &children)?;
        }
        if !CDProof::isSame(&conclusion, fact) {
            let child = std::slice::from_ref(&conclusion);
            let arg = std::slice::from_ref(fact);
            let checker = self.d_proof.getManager().getChecker();
            if checker
                .checkDebug(MACRO_SR_PRED_TRANSFORM, child, arg, &Node::null())
                .isNull()
            {
                let bridge = conclusion.eqNode(fact);
                self.d_proof
                    .addTrustedStep(
                        &bridge,
                        TrustId::FLATTENING_REWRITE,
                        &[],
                        &[],
                        true,
                        CDPOverwrite::ASSUME_ONLY,
                    )
                    .then_some(())?;
                self.step(fact, EQ_RESOLVE, &[conclusion, bridge], &[], true)?;
            } else {
                self.step(fact, MACRO_SR_PRED_TRANSFORM, child, arg, true)?;
            }
        }
        Some(fact.clone())
    }
}
