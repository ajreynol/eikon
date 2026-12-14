//! Port of src/theory/booleans/theory_bool.{h,cpp}.

use std::rc::Rc;

use crate::Assert;
use crate::expr::kind::Kind;
use crate::proof::proof_rule_checker::ProofRuleChecker;
use crate::proof::trust_node::{TrustNode, TrustNodeKind};
use crate::smt::env::Env;
use crate::theory::booleans::proof_checker::BoolProofRuleChecker;
use crate::theory::booleans::theory_bool_rewriter::TheoryBoolRewriter;
use crate::theory::output_channel::OutputChannel;
use crate::theory::theory::{Theory, Theory_data, Theory_ppAssert};
use crate::theory::theory_engine::TheoryClass;
use crate::theory::theory_id::THEORY_BOOL;
use crate::theory::theory_rewriter::TheoryRewriter;
use crate::theory::trust_substitutions::TrustSubstitutionMap;
use crate::theory::valuation::Valuation;

pub struct TheoryBool {
    base: Theory_data,
    /// The theory rewriter for this theory.
    d_rewriter: Rc<TheoryBoolRewriter>,
    /// Proof rule checker
    d_checker: Rc<BoolProofRuleChecker>,
}

impl TheoryBool {
    pub fn new(env: &Rc<Env>, out: &Rc<dyn OutputChannel>, valuation: Valuation) -> Rc<Self> {
        let base = Theory_data::new(THEORY_BOOL, env, out, &valuation, None);
        let nm = base.base.nodeManager();
        Rc::new(Self {
            d_rewriter: Rc::new(TheoryBoolRewriter::new(&nm)),
            d_checker: Rc::new(BoolProofRuleChecker::new(&nm)),
            base,
        })
    }
}

/// eikon: the constructor that `TheoryEngine::addTheory` calls.
impl TheoryClass for TheoryBool {
    fn new(env: &Rc<Env>, out: &Rc<dyn OutputChannel>, valuation: Valuation) -> Rc<Self> {
        TheoryBool::new(env, out, valuation)
    }
}

impl Theory for TheoryBool {
    fn Theory_data(&self) -> &Theory_data {
        &self.base
    }

    /// get the official theory rewriter of this theory
    fn getTheoryRewriter(&self) -> Option<Rc<dyn TheoryRewriter>> {
        Some(self.d_rewriter.clone())
    }

    /// get the proof checker of this theory
    fn getProofChecker(&self) -> Option<Rc<dyn ProofRuleChecker>> {
        Some(self.d_checker.clone())
    }

    fn ppAssert(&self, tin: &TrustNode, outSubstitutions: &TrustSubstitutionMap) -> bool {
        Assert!(tin.getKind() == TrustNodeKind::LEMMA);
        let inNode = tin.getNode();
        let nm = self.base.base.nodeManager();
        if inNode.getKind() == Kind::CONST_BOOLEAN {
            if *inNode.getConst::<bool>() {
                return true;
            }
            // should not be a false literal, which should be caught by preprocessing
            Assert!(*inNode.getConst::<bool>());
        }

        // Add the substitution from the variable to its value
        if inNode.getKind() == Kind::NOT {
            if inNode[0].isVar() {
                outSubstitutions.addSubstitutionSolved(&inNode[0], &nm.mkConst(&false), tin);
                return true;
            } else if inNode[0].getKind() == Kind::EQUAL && inNode[0][0].getType(None).isBoolean() {
                let eq = inNode[0].clone();
                if eq[0].isVar() && self.base.d_valuation.isLegalElimination(&eq[0], &eq[1]) {
                    outSubstitutions.addSubstitutionSolved(&eq[0], &eq[1].notNode(), tin);
                    return true;
                } else if eq[1].isVar() && self.base.d_valuation.isLegalElimination(&eq[1], &eq[0])
                {
                    outSubstitutions.addSubstitutionSolved(&eq[1], &eq[0].notNode(), tin);
                    return true;
                }
            }
        } else if inNode.isVar() {
            outSubstitutions.addSubstitutionSolved(&inNode, &nm.mkConst(&true), tin);
            return true;
        }

        // the positive Boolean equality case is handled in the default way
        Theory_ppAssert(self, tin, outSubstitutions)
    }

    fn identify(&self) -> String {
        String::from("TheoryBool")
    }
}
