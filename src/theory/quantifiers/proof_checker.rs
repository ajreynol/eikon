//! Port of src/theory/quantifiers/proof_checker.{h,cpp}.

use std::rc::Rc;

use crate::expr::node_algorithm::{getFreeVariables, hasBoundVar_fvs};
use crate::proof::proof_checker::ProofChecker;
use crate::proof::proof_rule_checker::{ProofRuleChecker, ProofRuleChecker_data};
use crate::proof::valid_witness_proof_generator::ValidWitnessProofGenerator;
use crate::theory::quantifiers::skolemize::Skolemize;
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
            ProofRule::SKOLEMIZE,
            ProofRule::INSTANTIATE,
            ProofRule::ALPHA_EQUIV,
            ProofRule::QUANT_VAR_REORDERING,
            ProofRule::EXISTS_STRING_LENGTH,
        ] {
            pc.registerChecker(id, Some(self.clone()));
        }
    }

    fn checkInternal(&self, id: ProofRule, children: &[Node], args: &[Node]) -> Node {
        match (id, children, args) {
            (ProofRule::SKOLEM_INTRO, [], [k]) => k.eqNode(&SkolemManager::getUnpurifiedForm(k)),
            (ProofRule::SKOLEMIZE, [c], []) => {
                // must use negated FORALL
                if c.getKind() != Kind::NOT || c[0].getKind() != Kind::FORALL {
                    return Node::null();
                }
                let q = Node::from(&c[0]);
                let vars: Vec<Node> = q[0].begin().map(Node::from).collect();
                let skolems = Skolemize::getSkolemConstants(&q);
                let res = Node::from(&q[1]).substitute_iter(&vars, &skolems, None);
                res.notNode()
            }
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
            (ProofRule::EXISTS_STRING_LENGTH, _, [_, _, _]) => {
                let k = ValidWitnessProofGenerator::mkSkolem(self.nodeManager(), id, args);
                ValidWitnessProofGenerator::mkAxiom(self.nodeManager(), &k, id, args)
            }
            _ => Node::null(),
        }
    }
}
