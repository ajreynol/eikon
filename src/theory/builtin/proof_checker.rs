//! Port of src/theory/builtin/proof_checker.{h,cpp}.
//!
//! The rules for scope, evaluation, normalization, and rewriting by a named
//! theory rule. The predicate macros support the rewrite-only forms used by
//! EqProof and ProofEqEngine. Substitution forms wait for SubstitutionMap,
//! ITE_EQ waits for RemoveTermFormulas, and the encoding, annotation and DSL
//! rules wait for their converters, identifiers and rewrite database.

use std::rc::Rc;

use crate::expr::aci_norm::{getZeroElement, isACINorm};
use crate::expr::skolem_manager::SkolemManager;
use crate::proof::method_id::{MethodId, getMethodId};
use crate::proof::proof_checker::ProofChecker;
use crate::proof::proof_rule_checker::{ProofRuleChecker, ProofRuleChecker_data};
use crate::rewriter::rewrites::getRewriteRule;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::{Kind, Node, ProofRewriteRule, ProofRule};

pub struct BuiltinProofRuleChecker {
    base: ProofRuleChecker_data,
    d_env: EnvObj,
}

impl BuiltinProofRuleChecker {
    pub fn new(env: &Rc<Env>) -> Self {
        Self {
            base: ProofRuleChecker_data::new(&env.getNodeManager()),
            d_env: EnvObj::new(env),
        }
    }
}

impl ProofRuleChecker for BuiltinProofRuleChecker {
    fn ProofRuleChecker_data(&self) -> &ProofRuleChecker_data {
        &self.base
    }

    fn registerTo(self: Rc<Self>, pc: &ProofChecker) {
        use ProofRule::*;
        for id in [
            ASSUME,
            SCOPE,
            EVALUATE,
            DISTINCT_VALUES,
            ACI_NORM,
            ABSORB,
            THEORY_REWRITE,
        ] {
            pc.registerChecker(id, Some(self.clone()));
        }
        for id in [
            MACRO_REWRITE,
            MACRO_SR_PRED_INTRO,
            MACRO_SR_PRED_ELIM,
            MACRO_SR_PRED_TRANSFORM,
            TRUST_THEORY_REWRITE,
        ] {
            pc.registerTrustedChecker(id, Some(self.clone()), 4);
        }
        pc.registerTrustedChecker(TRUST, Some(self), 1);
    }

    fn checkInternal(&self, id: ProofRule, children: &[Node], args: &[Node]) -> Node {
        use ProofRule::*;
        let nm = self.nodeManager();
        match (id, children, args) {
            (ASSUME, [], [fact]) if fact.getType(None).isBoolean() => fact.clone(),
            (SCOPE, [fact], []) => fact.clone(),
            (SCOPE, [fact], assumps) => {
                let ant = nm.mkAnd(assumps);
                if fact.getKind() == Kind::CONST_BOOLEAN && !*fact.getConst::<bool>() {
                    ant.notNode()
                } else {
                    nm.mkNode(Kind::IMPLIES, (&ant, fact))
                }
            }
            (MACRO_REWRITE, [], [term]) => self.rewriteEquality(term, MethodId::RW_REWRITE),
            (MACRO_REWRITE, [], [term, method]) => {
                getMethodId(method).map_or_else(Node::null, |idr| self.rewriteEquality(term, idr))
            }
            (EVALUATE, [], [term]) => self.rewriteEquality(term, MethodId::RW_EVALUATE),
            (MACRO_SR_PRED_INTRO, [], [fact]) if fact.getType(None).isBoolean() => {
                let rewriter = self.d_env.env().getRewriter();
                let result = rewriter.rewrite(fact);
                let result = rewriter.rewrite(&SkolemManager::getOriginalForm(&result));
                if *result == nm.mkConst(&true) {
                    fact.clone()
                } else {
                    Node::null()
                }
            }
            (MACRO_SR_PRED_TRANSFORM, [source], [target]) if target.getType(None).isBoolean() => {
                let rewriter = self.d_env.env().getRewriter();
                let lhs = rewriter.rewrite(source);
                let rhs = rewriter.rewrite(target);
                if lhs == rhs
                    || rewriter.rewrite(&SkolemManager::getOriginalForm(&lhs))
                        == rewriter.rewrite(&SkolemManager::getOriginalForm(&rhs))
                {
                    target.clone()
                } else {
                    Node::null()
                }
            }
            (MACRO_SR_PRED_ELIM, [fact], []) if fact.getType(None).isBoolean() => {
                self.d_env.env().getRewriter().rewrite(fact)
            }
            (DISTINCT_VALUES, [], [a, b]) => {
                if a.isConst() && b.isConst() && a != b && a.getType(None) == b.getType(None) {
                    a.eqNode(b).notNode()
                } else {
                    Node::null()
                }
            }
            (ACI_NORM, [], [eq]) if eq.getKind() == Kind::EQUAL => {
                if isACINorm(&Node::from(&eq[0]), &Node::from(&eq[1])) {
                    eq.clone()
                } else {
                    Node::null()
                }
            }
            (ABSORB, [], [eq]) if eq.getKind() == Kind::EQUAL => {
                let lhs = Node::from(&eq[0]);
                let rhs = Node::from(&eq[1]);
                let zero = getZeroElement(nm, lhs.getKind(), &lhs.getType(None));
                if zero == rhs && lhs.isAbsorb(&rhs) {
                    eq.clone()
                } else {
                    Node::null()
                }
            }
            (TRUST, _, [_, conclusion, ..]) => conclusion.clone(),
            (TRUST_THEORY_REWRITE, _, [conclusion, ..]) if conclusion.getType(None).isBoolean() => {
                conclusion.clone()
            }
            (THEORY_REWRITE, _, [rule, eq]) if eq.getKind() == Kind::EQUAL => {
                let mut id = ProofRewriteRule::NONE;
                if !getRewriteRule(rule, &mut id) {
                    return Node::null();
                }
                let rhs = self
                    .d_env
                    .env()
                    .getRewriter()
                    .rewriteViaRule(id, &Node::from(&eq[0]));
                if !rhs.isNull() && *rhs == eq[1] {
                    eq.clone()
                } else {
                    Node::null()
                }
            }
            _ => Node::null(),
        }
    }
}

impl BuiltinProofRuleChecker {
    fn rewriteEquality(&self, term: &Node, method: MethodId) -> Node {
        let rhs = self.d_env.env().rewriteViaMethod(term, method);
        if rhs.isNull() { rhs } else { term.eqNode(&rhs) }
    }
}
