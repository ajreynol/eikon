//! Port of src/smt/witness_form.{h,cpp}. The unused rewriter pointer and
//! purification proof store are omitted (docs/cvc5-changes.md).

use std::cell::RefCell;
use std::fmt;
use std::rc::Rc;

use crate::expr::skolem_manager::SkolemManager;
use crate::proof::conv_proof_generator::{TConvCachePolicy, TConvPolicy, TConvProofGenerator};
use crate::proof::lazy_proof::LazyCDProof;
use crate::proof::method_id::MethodId;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::Pf;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::util::hash::HashSet;
use crate::{Assert, Kind, Node, ProofRule};

/// Which steps are needed after rewriting with the requested method.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum WitnessReq {
    WITNESS_AND_REWRITE,
    WITNESS,
    REWRITE,
    NONE,
}

impl fmt::Display for WitnessReq {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out, "{self:?}")
    }
}

/// Justifies replacing purification skolems with their original terms.
/// The steps survive user-context pops, as do the forms in SkolemManager.
pub struct WitnessFormGenerator {
    base: EnvObj,
    d_wintroPf: Rc<LazyCDProof>,
    d_eqs: RefCell<HashSet<Node>>,
    d_visited: RefCell<HashSet<Node>>,
    d_tcpg: TConvProofGenerator,
    d_true: Node,
}

impl WitnessFormGenerator {
    pub fn new(env: &Rc<Env>) -> Self {
        let pnm = env
            .getProofNodeManager()
            .expect("WitnessFormGenerator requires a ProofNodeManager");
        Self {
            base: EnvObj::new(env),
            d_true: env.getNodeManager().mkConst(&true),
            d_tcpg: TConvProofGenerator::new(
                env,
                None,
                Some(TConvPolicy::FIXPOINT),
                Some(TConvCachePolicy::NEVER),
                Some("WfGenerator::TConvProofGenerator"),
                None,
                Some(true),
            ),
            d_visited: RefCell::default(),
            d_eqs: RefCell::default(),
            d_wintroPf: Rc::new(LazyCDProof::new(
                &pnm,
                None,
                None,
                "WfGenerator::LazyCDProof",
                true,
                true,
            )),
        }
    }
}

impl ProofGenerator for WitnessFormGenerator {
    /// Prove an equality whose right-hand side is the original form of its left-hand side.
    fn getProofFor(&self, eq: &Node) -> Option<Pf> {
        if eq.getKind() != Kind::EQUAL || self.convertToWitnessForm(&Node::from(&eq[0])) != eq[1] {
            return None;
        }
        let pn = self.d_tcpg.getProofFor(eq);
        Assert!(pn.is_some());
        pn
    }

    fn identify(&self) -> String {
        "WitnessFormGenerator".to_owned()
    }
}

impl WitnessFormGenerator {
    fn convertToWitnessForm(&self, t: &Node) -> Node {
        let tw = SkolemManager::getOriginalForm(t);
        if *t == tw {
            return tw;
        }

        let pg: Rc<dyn ProofGenerator> = self.d_wintroPf.clone();
        let mut visit = vec![t.clone()];
        while let Some(cur) = visit.pop() {
            if !self.d_visited.borrow_mut().insert(cur.clone())
                || cur == SkolemManager::getOriginalForm(&cur)
            {
                continue;
            }
            if cur.isVar() {
                let curw = SkolemManager::getUnpurifiedForm(&cur);
                let eq = cur.eqNode(&curw);
                self.d_eqs.borrow_mut().insert(eq.clone());
                self.d_wintroPf.addStep(
                    &eq,
                    ProofRule::SKOLEM_INTRO,
                    &[],
                    std::slice::from_ref(&cur),
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                self.d_tcpg.addRewriteStep(
                    &cur,
                    &curw,
                    Some(&pg),
                    Some(true),
                    None,
                    Some(true),
                    None,
                );
                visit.push(curw);
            } else {
                Assert!(cur.getNumChildren() > 0);
                if cur.hasOperator() {
                    visit.push(cur.getOperator());
                }
                visit.extend(cur.begin().map(Node::from));
            }
        }
        tw
    }

    /// Classify the steps needed to prove `MACRO_SR_PRED_TRANSFORM`.
    /// The original forms of the terms must agree after standard rewriting.
    pub fn requiresWitnessFormTransform(&self, t: &Node, s: &Node, idr: MethodId) -> WitnessReq {
        let env = self.base.env();
        let tr = env.rewriteViaMethod(t, idr);
        let sr = env.rewriteViaMethod(s, idr);
        if tr == sr {
            WitnessReq::NONE
        } else if self.base.rewrite(&tr) == self.base.rewrite(&sr) {
            WitnessReq::REWRITE
        } else if SkolemManager::getOriginalForm(&tr) == SkolemManager::getOriginalForm(&sr) {
            WitnessReq::WITNESS
        } else {
            WitnessReq::WITNESS_AND_REWRITE
        }
    }

    /// Classify the steps needed to prove `MACRO_SR_PRED_INTRO` for `t`.
    pub fn requiresWitnessFormIntro(&self, t: &Node, idr: MethodId) -> WitnessReq {
        self.requiresWitnessFormTransform(t, &self.d_true, idr)
    }

    /// Return the immediate skolem equalities recorded over the generator's lifetime.
    pub fn getWitnessFormEqs(&self) -> HashSet<Node> {
        self.d_eqs.borrow().clone()
    }
}
