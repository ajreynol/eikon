//! Port of src/theory/quantifiers/ematching/inst_strategy_e_matching_user.{h,cpp}.
//!
//! Ematching user defined
//!
//! eikon: the triggers are `Rc`s, which the trigger database also owns.
//! Trace output, and with it the trigger's `debugPrint`, is omitted.

use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::base::pointer::Pointer;
use crate::expr::kind::Kind;
use crate::expr::node::Node;
use crate::options::quantifiers_options::{TriggerSelMode, UserPatMode};
use crate::smt::env::Env;
use crate::theory::quantifiers::ematching::inst_strategy::{
    InstStrategy, InstStrategy_data, InstStrategyStatus,
};
use crate::theory::quantifiers::ematching::pattern_term_selector::PatternTermSelector;
use crate::theory::quantifiers::ematching::trigger::Trigger;
use crate::theory::quantifiers::ematching::trigger_database::TriggerDatabase;
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_registry::QuantifiersRegistry;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::theory::Effort;
use crate::theory::theory_state::TheoryState;

/// This class is responsible for adding instantiations based on user-provided
/// triggers.
pub struct InstStrategyUserPatterns {
    base: InstStrategy_data,
    /// explicitly provided patterns
    d_user_gen: BTreeMap<Node, Vec<Rc<Trigger>>>,
    /// waiting to be generated patterns
    d_user_gen_wait: BTreeMap<Node, Vec<Vec<Node>>>,
    /// counter for quantifiers
    d_counter: BTreeMap<Node, i32>,
}

impl InstStrategyUserPatterns {
    pub fn new(
        env: &Rc<Env>,
        td: &Weak<TriggerDatabase>,
        qs: &Weak<QuantifiersState>,
        qim: &Weak<QuantifiersInferenceManager>,
        qr: &Weak<QuantifiersRegistry>,
        tr: &Weak<TermRegistry>,
    ) -> Self {
        Self {
            base: InstStrategy_data::new(env, td, qs, qim, qr, tr),
            d_user_gen: BTreeMap::new(),
            d_user_gen_wait: BTreeMap::new(),
            d_counter: BTreeMap::new(),
        }
    }

    /// add pattern
    pub fn addUserPattern(&mut self, q: &Node, pat: &Node) {
        Assert!(pat.getKind() == Kind::INST_PATTERN);
        // add to generators
        let mut nodes: Vec<Node> = Vec::new();
        let pts = {
            let opts = self.base.base.options();
            let opts = opts.borrow();
            PatternTermSelector::new(&opts, q, TriggerSelMode::ALL, None, None)
        };
        // for each pattern in the list
        for p in pat.begin() {
            // check if usable
            let pat_use = pts.getIsUsableTrigger(&Node::from(p), q);
            if pat_use.isNull() {
                // this may be part of a multi-pattern, where we terminate now
                return;
            }
            // Skip duplicate pattern terms. Note that we must check this for the
            // usable form of the term, since e.g. applications of testers are
            // modified by getIsUsableTrigger, and multi-triggers cannot contain the
            // same term twice.
            if nodes.contains(&pat_use) {
                continue;
            }
            nodes.push(pat_use);
        }
        // check match option
        if self.getInstUserPatMode() == UserPatMode::RESORT {
            self.d_user_gen_wait
                .entry(q.clone())
                .or_default()
                .push(nodes);
            return;
        }
        let t = self.base.d_td.get().mkTrigger(
            q,
            &nodes,
            Some(true),
            Some(TriggerDatabase::TR_MAKE_NEW),
            Some(0),
            Some(true),
        );
        if let Some(t) = t {
            self.d_user_gen.entry(q.clone()).or_default().push(t);
        }
    }
}

impl InstStrategy for InstStrategyUserPatterns {
    fn InstStrategy_data(&self) -> &InstStrategy_data {
        &self.base
    }

    /// identify
    fn identify(&self) -> String {
        "UserPatterns".to_string()
    }

    /// reset instantiation round for the given effort
    fn processResetInstantiationRound(&mut self, _effort: Effort) {
        // reset triggers
        for ts in self.d_user_gen.values() {
            for t in ts {
                t.resetInstantiationRound();
                t.reset(&Node::null());
            }
        }
    }

    /// Process quantified formula q at the given effort
    fn process(&mut self, q: &Node, _effort: Effort, e: i32) -> InstStrategyStatus {
        if e == 0 {
            return InstStrategyStatus::STATUS_UNFINISHED;
        }
        let upm = self.getInstUserPatMode();
        let peffort = if upm == UserPatMode::RESORT { 2 } else { 1 };
        if e < peffort {
            return InstStrategyStatus::STATUS_UNFINISHED;
        }
        if e != peffort {
            return InstStrategyStatus::STATUS_UNKNOWN;
        }
        *self.d_counter.entry(q.clone()).or_insert(0) += 1;

        if upm == UserPatMode::RESORT {
            let ugw = std::mem::take(self.d_user_gen_wait.entry(q.clone()).or_default());
            for nodes in &ugw {
                let t = self.base.d_td.get().mkTrigger(
                    q,
                    nodes,
                    Some(true),
                    Some(TriggerDatabase::TR_RETURN_NULL),
                    Some(0),
                    Some(true),
                );
                if let Some(t) = t {
                    self.d_user_gen.entry(q.clone()).or_default().push(t);
                }
            }
        }

        let ug = self.d_user_gen.entry(q.clone()).or_default().clone();
        let qstate = self.base.d_qstate.get();
        for t in &ug {
            let _numInst = t.addInstantiations();
            if qstate.isInConflict() {
                // we are already in conflict
                break;
            }
        }
        InstStrategyStatus::STATUS_UNKNOWN
    }
}
