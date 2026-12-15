//! Port of src/theory/quantifiers/theory_quantifiers.{h,cpp}.
//!
//! Implementation of the theory of quantifiers.
//!
//! TheoryQuantifiers owns its rewriter, proof checker, state, registries,
//! inference manager and quantifiers engine, as in cvc5; they are in `Rc`s,
//! so that Theory, the utilities and the engine can point to them
//! (docs/porting.md, "Inheritance and virtual methods").
//!
//! Left out, for an option that safe mode refuses and never sets: the
//! quantifier macros (`d_qmacros`; `--macros-quant` cannot be set in safe
//! mode, and set_defaults only sets it to false), so `ppAssert` returns false.
//! Trace output is omitted, as in the safe build.

use std::collections::BTreeSet;
use std::rc::{Rc, Weak};

use crate::Kind;
use crate::Unhandled;
use crate::expr::node::{Node, TNode};
use crate::proof::proof_rule_checker::ProofRuleChecker;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::theory::ee_setup_info::EeSetupInfo;
use crate::theory::output_channel::OutputChannel;
use crate::theory::quantifiers::proof_checker::QuantifiersProofRuleChecker;
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_registry::QuantifiersRegistry;
use crate::theory::quantifiers::quantifiers_rewriter::QuantifiersRewriter;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::quantifiers_engine::QuantifiersEngine;
use crate::theory::theory::{Effort, Theory, Theory_data};
use crate::theory::theory_engine::TheoryClass;
use crate::theory::theory_id::THEORY_QUANTIFIERS;
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::theory::theory_model::TheoryModel;
use crate::theory::theory_rewriter::TheoryRewriter;
use crate::theory::theory_state::TheoryState;
use crate::theory::trust_substitutions::TrustSubstitutionMap;
use crate::theory::valuation::Valuation;

/// The theory of quantifiers.
pub struct TheoryQuantifiers {
    base: Theory_data,
    /// The theory rewriter for this theory.
    d_rewriter: Rc<QuantifiersRewriter>,
    /// The proof rule checker
    d_checker: Rc<QuantifiersProofRuleChecker>,
    /// The state of the quantifiers engine, which persists over the lifetime
    /// of SMT engine.
    // eikon: owned here, and read through the `Weak`s of the utilities.
    #[allow(dead_code)]
    d_qstate: Rc<QuantifiersState>,
    /// The quantifiers registry, which manages basic information about
    /// quantified formulas
    #[allow(dead_code)]
    d_qreg: Rc<QuantifiersRegistry>,
    /// The term registry, which manages notifying modules within quantifiers
    /// about (ground) terms that exist in the current context.
    #[allow(dead_code)]
    d_treg: Rc<TermRegistry>,
    /// The quantifiers inference manager
    #[allow(dead_code)]
    d_qim: Rc<QuantifiersInferenceManager>,
    /// The quantifiers engine, which lives here
    #[allow(dead_code)]
    d_qengine: Rc<QuantifiersEngine>,
}

impl TheoryQuantifiers {
    pub fn new(env: &Rc<Env>, out: &Rc<dyn OutputChannel>, valuation: Valuation) -> Rc<Self> {
        Rc::new_cyclic(|this: &Weak<TheoryQuantifiers>| {
            let base = Theory_data::new(THEORY_QUANTIFIERS, env, out, &valuation, None);
            let nm = env.getNodeManager();
            let d_rewriter = Rc::new(QuantifiersRewriter::new(&nm, &env.getOptions()));
            let d_checker = Rc::new(QuantifiersProofRuleChecker::new(&nm));
            let d_qstate = Rc::new(QuantifiersState::new(env, &valuation, &env.getLogicInfo()));
            let d_qreg = Rc::new(QuantifiersRegistry::new(env));
            let qs = Rc::downgrade(&d_qstate);
            let qr = Rc::downgrade(&d_qreg);
            let d_treg = Rc::new(TermRegistry::new(env, &qs, &qr));
            let tr = Rc::downgrade(&d_treg);
            let theory: Weak<dyn Theory> = this.clone();
            let d_qim = QuantifiersInferenceManager::new(env, &theory, &qs, &qr, &tr);
            // construct the quantifiers engine
            let d_qengine = Rc::new(QuantifiersEngine::new(
                env,
                &qs,
                &qr,
                &tr,
                &Rc::downgrade(&d_qim),
            ));

            // indicate we are using the quantifiers theory state object
            base.setTheoryState(qs.clone() as Weak<dyn TheoryState>);
            // use the inference manager as the official inference manager
            base.setInferenceManager(Rc::downgrade(&d_qim) as Weak<dyn TheoryInferenceManager>);
            // Set the pointer to the quantifiers engine, which this theory owns. This
            // pointer will be retreived by TheoryEngine and set to all theories
            // post-construction.
            *base.d_quantEngine.borrow_mut() = Some(Rc::downgrade(&d_qengine));

            // eikon: the quantifier macros (--macros-quant) are left out (see the
            // header).
            Self {
                base,
                d_rewriter,
                d_checker,
                d_qstate,
                d_qreg,
                d_treg,
                d_qim,
                d_qengine,
            }
        })
    }
}

/// eikon: the constructor that `TheoryEngine::addTheory` calls.
impl TheoryClass for TheoryQuantifiers {
    fn new(env: &Rc<Env>, out: &Rc<dyn OutputChannel>, valuation: Valuation) -> Rc<Self> {
        TheoryQuantifiers::new(env, out, valuation)
    }
}

impl Theory for TheoryQuantifiers {
    fn Theory_data(&self) -> &Theory_data {
        &self.base
    }

    //--------------------------------- initialization
    fn getTheoryRewriter(&self) -> Option<Rc<dyn TheoryRewriter>> {
        Some(self.d_rewriter.clone())
    }

    fn getProofChecker(&self) -> Option<Rc<dyn ProofRuleChecker>> {
        Some(self.d_checker.clone())
    }

    fn finishInit(&self) {
        let valuation = self.getValuation();
        // quantifiers are not evaluated in getModelValue
        valuation.setUnevaluatedKind(Kind::EXISTS);
        valuation.setUnevaluatedKind(Kind::FORALL);
        // witness is used in several instantiation strategies
        valuation.setUnevaluatedKind(Kind::WITNESS);
    }

    fn needsEqualityEngine(&self, esi: &mut EeSetupInfo) -> bool {
        // use the master equality engine
        esi.d_useMaster = true;
        true
    }
    //--------------------------------- end initialization

    fn preRegisterTerm(&self, n: &TNode) {
        if n.getKind() != Kind::FORALL {
            return;
        }
        // Preregister the quantified formula.
        // This initializes the modules used for handling n in this user context.
        self.getQuantifiersEngine()
            .expect("a quantifiers engine")
            .preRegisterQuantifier(&Node::from(n));
    }

    fn presolve(&self) {
        if let Some(qe) = self.getQuantifiersEngine() {
            qe.presolve();
        }
    }

    fn ppAssert(&self, _tin: &TrustNode, _outSubstitutions: &TrustSubstitutionMap) -> bool {
        // eikon: the quantifier macros, which would solve tin, are left out
        // (see the header).
        false
    }

    fn ppNotifyAssertions(&self, assertions: &[Node]) {
        if let Some(qe) = self.getQuantifiersEngine() {
            qe.ppNotifyAssertions(assertions);
        }
    }

    //--------------------------------- standard check
    fn postCheck(&self, level: Effort) {
        // call the quantifiers engine to check
        self.getQuantifiersEngine()
            .expect("a quantifiers engine")
            .check(level);
    }

    fn preNotifyFact(
        &self,
        atom: &TNode,
        polarity: bool,
        fact: &TNode,
        _isPrereg: bool,
        _isInternal: bool,
    ) -> bool {
        let k = atom.getKind();
        if k == Kind::FORALL {
            self.getQuantifiersEngine()
                .expect("a quantifiers engine")
                .assertQuantifier(&Node::from(atom), polarity);
        } else {
            Unhandled!("Unexpected fact {}", fact.toString());
        }
        // don't use equality engine, always return true
        true
    }
    //--------------------------------- end standard check

    fn collectModelValues(&self, m: &dyn TheoryModel, _termSet: &BTreeSet<Node>) -> bool {
        let facts: Vec<Node> = self.facts_begin().map(|a| a.d_assertion.clone()).collect();
        for a in &facts {
            if a.getKind() == Kind::NOT {
                if !m.assertPredicate(&a[0], false) {
                    return false;
                }
            } else if !m.assertPredicate(&TNode::from(a), true) {
                return false;
            }
        }
        true
    }

    fn identify(&self) -> String {
        "TheoryQuantifiers".to_owned()
    }
}
