//! Port of src/theory/quantifiers/ieval/inst_evaluator_manager.{h,cpp}.
//!
//! Inst evaluator manager class.
//!
//! The evaluators are in `Rc`s, which getEvaluator lends; the quantifiers
//! state and term database are `Weak`s.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::expr::node::Node;
use crate::options::IevalMode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::quantifiers::ieval::inst_evaluator::InstEvaluator;
use crate::theory::quantifiers::ieval::term_evaluator::TermEvaluatorMode;
use crate::theory::quantifiers::quant_util::QuantifiersUtil;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::term_database::TermDb;
use crate::theory::theory::{EFFORT_STANDARD, Effort};

type QuantEvPair = (Node, TermEvaluatorMode);

/// Inst evaluator manager, used for allocating InstEvaluators.
/// It ensures that all allocated inst evaluators that are allocated are
/// hard-reset during the beginning of each instantiation round. This is to
/// ensure that the evaluation of terms based on the term database is correct.
pub struct InstEvaluatorManager {
    base: EnvObj,
    /// Reference to quantifiers state
    d_qstate: Weak<QuantifiersState>,
    /// Reference to term database
    d_tdb: Weak<TermDb>,
    /// Maps to the evaluators
    d_evals: RefCell<BTreeMap<QuantEvPair, Rc<InstEvaluator>>>,
}

impl InstEvaluatorManager {
    pub fn new(env: &Rc<Env>, qs: &Weak<QuantifiersState>, tdb: &Weak<TermDb>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_qstate: qs.clone(),
            d_tdb: tdb.clone(),
            d_evals: RefCell::new(BTreeMap::new()),
        }
    }

    /// Get evaluator for quantified formula q in evaluation mode tev
    pub fn getEvaluator(&self, q: &Node, tev: TermEvaluatorMode) -> Option<Rc<InstEvaluator>> {
        if tev == TermEvaluatorMode::NONE {
            // no evaluation specified
            return None;
        }
        let mode = self.base.options().borrow().quantifiers().ievalMode;
        if mode == IevalMode::OFF {
            // not using instantiation evaluation, don't construct
            return None;
        }
        let key: QuantEvPair = (q.clone(), tev);
        if let Some(e) = self.d_evals.borrow().get(&key) {
            // already constructed
            return Some(e.clone());
        }
        // don't use canonization or trackAssignments, use generalized
        // learning if option specifies it
        let genLearning = mode == IevalMode::USE_LEARN;
        let ret = Rc::new(InstEvaluator::new(
            &self.base.env(),
            &self.d_qstate,
            &self.d_tdb,
            tev,
            Some(genLearning),
        ));
        self.d_evals.borrow_mut().insert(key, ret.clone());
        // set that we are watching quantified formula q
        ret.watch(q);
        // return
        Some(ret)
    }
}

impl QuantifiersUtil for InstEvaluatorManager {
    /// reset (calculate which terms are active)
    fn reset(&self, effort: Effort) -> bool {
        if effort == EFFORT_STANDARD {
            // not used at standard effort
            return true;
        }
        let evals: Vec<Rc<InstEvaluator>> = self.d_evals.borrow().values().cloned().collect();
        for e in evals {
            // ensure the information is completely cleared
            e.resetAll(Some(false));
        }
        true
    }

    /// identify
    fn identify(&self) -> String {
        "InstEvaluatorManager".to_string()
    }
}
