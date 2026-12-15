//! Port of src/theory/quantifiers/ematching/instantiation_engine.{h,cpp}.
//!
//! Instantiation Engine classes
//!
//! eikon: the engine passes itself to the quantifiers registry as the owner
//! of a quantified formula, so `new` makes it with `Rc::new_cyclic`, and it
//! keeps a `Weak` to itself (docs/porting.md, "Mutual references"). It owns
//! the trigger database and the relevance module in `Rc`s, of which the
//! strategies hold `Weak`s, and the strategies in `Rc<RefCell<..>>`s, which
//! `d_instStrategies` shares with `d_isup` and `d_i_ag`; the formulas it
//! processes (`d_quants`) are in a `RefCell`. Trace output is omitted.

use std::cell::RefCell;
use std::rc::{Rc, Weak};

use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::options::quantifiers_options::UserPatMode;
use crate::smt::env::Env;
use crate::theory::inference_manager_buffered::InferenceManagerBuffered;
use crate::theory::quantifiers::ematching::inst_strategy::{InstStrategy, InstStrategyStatus};
use crate::theory::quantifiers::ematching::inst_strategy_e_matching::InstStrategyAutoGenTriggers;
use crate::theory::quantifiers::ematching::inst_strategy_e_matching_user::InstStrategyUserPatterns;
use crate::theory::quantifiers::ematching::trigger_database::TriggerDatabase;
use crate::theory::quantifiers::quant_module::{
    QEFFORT_STANDARD, QEffort, QuantifiersModule, QuantifiersModule_data,
};
use crate::theory::quantifiers::quant_relevance::QuantRelevance;
use crate::theory::quantifiers::quant_util::QuantifiersUtil;
use crate::theory::quantifiers::quantifiers_attributes::QuantAttributes;
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_registry::QuantifiersRegistry;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::theory::{EFFORT_LAST_CALL, Effort};
use crate::theory::theory_state::TheoryState;
use crate::util::statistics_stats::CodeTimer;

pub struct InstantiationEngine {
    base: QuantifiersModule_data,
    /// eikon: this module, as cvc5's `this`
    d_this: Weak<InstantiationEngine>,
    /// instantiation strategies
    d_instStrategies: Vec<Rc<RefCell<dyn InstStrategy>>>,
    /// user-pattern instantiation strategy
    d_isup: Option<Rc<RefCell<InstStrategyUserPatterns>>>,
    /// auto gen triggers; only kept for destructor cleanup
    d_i_ag: Option<Rc<RefCell<InstStrategyAutoGenTriggers>>>,
    /// current processing quantified formulas
    d_quants: RefCell<Vec<Node>>,
    /// all triggers will be stored in this database
    #[allow(dead_code)]
    d_trdb: Rc<TriggerDatabase>,
    /// for computing relevance of quantifiers
    d_quant_rel: Option<Rc<QuantRelevance>>,
}

impl InstantiationEngine {
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        qim: &Weak<QuantifiersInferenceManager>,
        qr: &Weak<QuantifiersRegistry>,
        tr: &Weak<TermRegistry>,
    ) -> Rc<Self> {
        let base = QuantifiersModule_data::new(env, qs, qim, qr, tr);
        let d_trdb = Rc::new(TriggerDatabase::new(env, qs, qim, qr, tr));
        let td = Rc::downgrade(&d_trdb);
        let mut d_quant_rel: Option<Rc<QuantRelevance>> = None;
        let mut d_instStrategies: Vec<Rc<RefCell<dyn InstStrategy>>> = Vec::new();
        let mut d_isup: Option<Rc<RefCell<InstStrategyUserPatterns>>> = None;
        let mut d_i_ag: Option<Rc<RefCell<InstStrategyAutoGenTriggers>>> = None;
        {
            let opts = base.base.options();
            let opts = opts.borrow();
            if opts.quantifiers().relevantTriggers {
                d_quant_rel = Some(Rc::new(QuantRelevance::new(env)));
            }
            if opts.quantifiers().eMatching {
                // these are the instantiation strategies for E-matching
                // user-provided patterns
                if opts.quantifiers().userPatternsQuant != UserPatMode::IGNORE {
                    let isup = Rc::new(RefCell::new(InstStrategyUserPatterns::new(
                        env, &td, qs, qim, qr, tr,
                    )));
                    d_instStrategies.push(isup.clone());
                    d_isup = Some(isup);
                }

                // auto-generated patterns
                let iag = Rc::new(RefCell::new(InstStrategyAutoGenTriggers::new(
                    env,
                    &td,
                    qs,
                    qim,
                    qr,
                    tr,
                    d_quant_rel.as_ref().map(Rc::downgrade),
                )));
                d_instStrategies.push(iag.clone());
                d_i_ag = Some(iag);
            }
        }
        Rc::new_cyclic(|this| Self {
            base,
            d_this: this.clone(),
            d_instStrategies,
            d_isup,
            d_i_ag,
            d_quants: RefCell::new(Vec::new()),
            d_trdb,
            d_quant_rel,
        })
    }

    /// add user pattern
    pub fn addUserPattern(&self, q: &Node, pat: &Node) {
        if let Some(isup) = &self.d_isup {
            isup.borrow_mut().addUserPattern(q, pat);
        }
    }

    pub fn addUserNoPattern(&self, q: &Node, pat: &Node) {
        if let Some(iag) = &self.d_i_ag {
            iag.borrow_mut().addUserNoPattern(q, pat);
        }
    }

    /// do instantiation round
    fn doInstantiationRound(&self, effort: Effort) {
        let qim = self.getInferenceManager();
        let qstate = self.getState();
        let lastWaiting = qim.numPendingLemmas();
        // iterate over an internal effort level e
        let mut e: i32 = 0;
        let eLimit = if effort == EFFORT_LAST_CALL { 10 } else { 2 };
        let mut finished = false;
        let quants = self.d_quants.borrow().clone();
        // while unfinished, try effort level=0,1,2....
        while !finished && e <= eLimit {
            finished = true;
            // instantiate each quantifier
            for q in &quants {
                // int e_use = d_quantEngine->getRelevance( q )==-1 ? e - 1 : e;
                let e_use = e;
                if e_use >= 0 {
                    // check each instantiation strategy
                    for is in &self.d_instStrategies {
                        let quantStatus = is.borrow_mut().process(q, effort, e_use);
                        if qstate.isInConflict() {
                            return;
                        } else if quantStatus == InstStrategyStatus::STATUS_UNFINISHED {
                            finished = false;
                        }
                    }
                }
            }
            // do not consider another level if already added lemma at this level
            if qim.numPendingLemmas() > lastWaiting {
                finished = true;
            }
            e += 1;
        }
    }

    /// Return true if this module should process quantified formula q
    fn shouldProcess(&self, q: &Node) -> bool {
        let qreg = self.getQuantifiersRegistry();
        if !qreg.hasOwnership(q, self) {
            return false;
        }
        // also ignore internal quantifiers
        let qattr = qreg.getQuantAttributes();
        if qattr.isQuantBounded(q) {
            return false;
        }
        true
    }
}

impl QuantifiersModule for InstantiationEngine {
    fn QuantifiersModule_data(&self) -> &QuantifiersModule_data {
        &self.base
    }

    fn presolve(&self) {
        for is in &self.d_instStrategies {
            is.borrow_mut().presolve();
        }
    }

    fn needsCheck(&self, e: Effort) -> bool {
        self.getState().getInstWhenNeedsCheck(e)
    }

    fn reset_round(&self, e: Effort) {
        // if not, proceed to instantiation round
        // reset the instantiation strategies
        for is in &self.d_instStrategies {
            is.borrow_mut().processResetInstantiationRound(e);
        }
    }

    fn check(&self, e: Effort, quant_e: QEffort) {
        let qstate = self.getState();
        let _codeTimer = CodeTimer::new(&qstate.getStats().d_ematching_time, None);
        if quant_e != QEFFORT_STANDARD {
            return;
        }
        self.beginCallDebug();
        // collect all active quantified formulas belonging to this
        let mut quantActive = false;
        self.d_quants.borrow_mut().clear();
        let m = self.getTermRegistry().getModel();
        let nquant = m.getNumAssertedQuantifiers();
        for i in 0..nquant {
            let q = m.getAssertedQuantifier(i, Some(true));
            if self.shouldProcess(&q) && m.isQuantifierActive(&TNode::from(&q)) {
                quantActive = true;
                self.d_quants.borrow_mut().push(q);
            }
        }
        if quantActive {
            self.doInstantiationRound(e);
        } else {
            self.d_quants.borrow_mut().clear();
        }
        self.endCallDebug();
    }

    fn checkCompleteFor(&self, _q: &Node) -> bool {
        // TODO?
        false
    }

    fn checkOwnership(&self, q: &Node) {
        if self
            .base
            .base
            .options()
            .borrow()
            .quantifiers()
            .userPatternsQuant
            == UserPatMode::STRICT
            && q.getNumChildren() == 3
        {
            // if strict triggers, take ownership of this quantified formula
            if QuantAttributes::hasPattern(q) {
                let this: Weak<dyn QuantifiersModule> = self.d_this.clone();
                self.getQuantifiersRegistry().setOwner(q, &this, Some(1));
            }
        }
    }

    fn registerQuantifier(&self, q: &Node) {
        if !self.shouldProcess(q) {
            return;
        }
        if let Some(qr) = &self.d_quant_rel {
            qr.registerQuantifier(q);
        }
        // take into account user patterns
        if q.getNumChildren() == 3 {
            let subsPat = self
                .getQuantifiersRegistry()
                .substituteBoundVariablesToInstConstants(&Node::from(&q[2]), q);
            // add patterns
            for p in subsPat.begin() {
                let p = Node::from(p);
                if p.getKind() == Kind::INST_PATTERN {
                    self.addUserPattern(q, &p);
                } else if p.getKind() == Kind::INST_NO_PATTERN {
                    self.addUserNoPattern(q, &p);
                }
            }
        }
    }

    /// Identify this module
    fn identify(&self) -> String {
        "ematching".to_string()
    }
}
