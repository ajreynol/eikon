//! Port of src/theory/quantifiers/proof_checker.{h,cpp}.
//! SKOLEMIZE and EXISTS_STRING_LENGTH await their generators.

use std::rc::Rc;

use crate::expr::node_algorithm::{getFreeVariables, hasBoundVar_fvs};
use crate::proof::proof_checker::ProofChecker;
use crate::proof::proof_rule_checker::{ProofRuleChecker, ProofRuleChecker_data};
use crate::util::hash::HashSet;
use crate::{Kind, Node, NodeManager, ProofRule, SkolemManager};

pub struct QuantifiersProofRuleChecker {
    base: ProofRuleChecker_data,
}

impl QuantifiersProofRuleChecker {
    pub fn new(nm: &NodeManager) -> Self {
        Self {
            base: ProofRuleChecker_data::new(nm),
        }
    }
}

impl ProofRuleChecker for QuantifiersProofRuleChecker {
    fn ProofRuleChecker_data(&self) -> &ProofRuleChecker_data {
        &self.base
    }

    fn registerTo(self: Rc<Self>, pc: &ProofChecker) {
        for id in [
            ProofRule::SKOLEM_INTRO,
            ProofRule::INSTANTIATE,
            ProofRule::ALPHA_EQUIV,
            ProofRule::QUANT_VAR_REORDERING,
        ] {
            pc.registerChecker(id, Some(self.clone()));
        }
    }

    fn checkInternal(&self, id: ProofRule, children: &[Node], args: &[Node]) -> Node {
        match (id, children, args) {
            (ProofRule::SKOLEM_INTRO, [], [k]) => k.eqNode(&SkolemManager::getUnpurifiedForm(k)),
            (ProofRule::INSTANTIATE, [q], [terms, ..]) => {
                if q.getKind() != Kind::FORALL
                    || q.getTypeOrNull(Some(true)).isNull()
                    || terms.getKind() != Kind::SEXPR
                    || terms.getNumChildren() != q[0].getNumChildren()
                {
                    return Node::null();
                }
                let vars: Vec<_> = q[0].begin().cloned().collect();
                let subs: Vec<_> = terms.begin().cloned().collect();
                // The raw simultaneous substitution ignores binders. Check
                // its sorts and scoping before using it on the body.
                let mut free = HashSet::default();
                for (v, t) in vars.iter().zip(&subs) {
                    if v.getType(None) != t.getTypeOrNull(Some(true)) {
                        return Node::null();
                    }
                    getFreeVariables(t, &mut free);
                }
                let body = &q[1];
                let domain = vars.iter().map(Node::from).collect();
                if hasBoundVar_fvs(body, &domain) || hasBoundVar_fvs(body, &free) {
                    return Node::null();
                }
                body.substitute_iter(&vars, &subs, None)
            }
            (ProofRule::ALPHA_EQUIV, [], [formula, vars, replacements]) => {
                if vars.getKind() != Kind::SEXPR
                    || replacements.getKind() != Kind::SEXPR
                    || vars.getNumChildren() != replacements.getNumChildren()
                {
                    return Node::null();
                }
                let mut domain = HashSet::default();
                let mut range = HashSet::default();
                let mut renames = Vec::new();
                for (v, w) in vars.begin().zip(replacements.begin()) {
                    if v.getKind() != Kind::BOUND_VARIABLE
                        || w.getKind() != Kind::BOUND_VARIABLE
                        || v.getType(None) != w.getType(None)
                        || !domain.insert(Node::from(v))
                        || !range.insert(Node::from(w))
                    {
                        return Node::null();
                    }
                    if v != w {
                        renames.push((v, w));
                    }
                }
                // CPC requires a renaming of bound occurrences with fresh
                // names. See docs/cvc5-changes.md, "Quantifier proof steps
                // can capture variables".
                let mut free = HashSet::default();
                getFreeVariables(formula, &mut free);
                if renames
                    .iter()
                    .any(|&(v, w)| free.contains(v) || free.contains(w))
                {
                    return Node::null();
                }
                let targets = renames.iter().map(|&(_, w)| Node::from(w)).collect();
                if hasBoundVar_fvs(formula, &targets) {
                    return Node::null();
                }
                formula.eqNode(&formula.substitute_pairs(&renames, None))
            }
            (ProofRule::QUANT_VAR_REORDERING, [], [eq]) => {
                if eq.getKind() != Kind::EQUAL
                    || eq[0].getKind() != Kind::FORALL
                    || eq[1].getKind() != Kind::FORALL
                    || eq[0][1] != eq[1][1]
                {
                    return Node::null();
                }
                let vars1: HashSet<_> = eq[0][0].begin().map(Node::from).collect();
                let vars2: HashSet<_> = eq[1][0].begin().map(Node::from).collect();
                if vars1.len() != eq[0][0].getNumChildren()
                    || vars2.len() != eq[1][0].getNumChildren()
                    || vars1 != vars2
                {
                    return Node::null();
                }
                eq.clone()
            }
            _ => Node::null(),
        }
    }
}
