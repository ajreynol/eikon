//! Port of src/theory/quantifiers/ematching/inst_strategy_e_matching.{h,cpp}.
//!
//! E matching instantiation strategies
//!
//! eikon: a `TriggerMap`, which cvc5 keys by the trigger and orders by
//! trigger node (`TriggerLess`), is keyed by the trigger node, and maps it to
//! the trigger and the flag; as in cvc5, a trigger whose trigger node is
//! already a key leaves the trigger there. The relevance module, which the
//! instantiation engine owns, is a `Weak`. The anonymous enum `RELEVANCE_*`,
//! which nothing uses, `d_patReqPol`, which nothing reads or writes, and
//! `getAutoGenTrigger`, which cvc5 declares but does not define, are left
//! out (docs/cvc5-changes.md, "Code that nothing reaches"). Trace output, and
//! with it the trigger's `debugPrint`, is omitted. `std::sort`, which is not
//! stable, is a stable sort here: the order of terms that the relevance
//! comparison ties is not specified by cvc5.
//!
//! Simplified, as safe mode fixes the options, which are expert:
//! `--increment-triggers` is on, so the constructor sets regeneration
//! without testing it; `--trigger-active-sel` is `all`, so `process` does
//! not select the most active trigger (and `sortTriggers` is left out);
//! `--relational-triggers` is off, so `generatePatternTerms` neither sorts
//! the pattern terms by weight nor excludes expendable ones;
//! `--quant-fun-wd` is off, so it does not take the head of a function
//! definition as its pattern; `--partial-triggers` is off, so it gives up
//! when the pattern terms do not contain every variable, `addPatternToPool`
//! counts every variable, and `addTrigger` makes no partial trigger (and
//! `d_vc_partition` is left out); `--literal-matching` is `use`, so
//! `generatePatternTerms` matches a Boolean term with a required polarity by
//! its disequality from the other polarity, and a term required to be
//! disequal from a term by that disequality.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::base::ostream::endl;
use crate::base::pointer::Pointer;
use crate::base::std_random::shuffle;
use crate::expr::kind::Kind;
use crate::expr::node::Node;
use crate::options::base_options::OutputTag;
use crate::options::quantifiers_options::{TriggerSelMode, UserPatMode};
use crate::smt::env::Env;
use crate::stream;
use crate::theory::quantifiers::ematching::inst_strategy::{
    InstStrategy, InstStrategy_data, InstStrategyStatus,
};
use crate::theory::quantifiers::ematching::pattern_term_selector::PatternTermSelector;
use crate::theory::quantifiers::ematching::trigger::Trigger;
use crate::theory::quantifiers::ematching::trigger_database::TriggerDatabase;
use crate::theory::quantifiers::ematching::trigger_term_info::TriggerTermInfo;
use crate::theory::quantifiers::quant_relevance::QuantRelevance;
use crate::theory::quantifiers::quantifiers_attributes::QuantAttributes;
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_registry::QuantifiersRegistry;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::theory::Effort;
use crate::theory::theory_state::TheoryState;
use crate::util::random::Random;

// priority levels :
// 1 : user patterns (when user-pat!={resort,ignore}), auto-gen patterns (for
// non-user pattern quantifiers, or when user-pat={resort,ignore}) 2 : user
// patterns (when user-pat=resort), auto gen patterns (for user pattern
// quantifiers when user-pat=use)

// user-pat=interleave alternates between use/resort

/// A map from the triggers of a quantified formula, ordered by their trigger
/// nodes. Two triggers of the same quantified formula have the same trigger
/// node only if their terms are the same after their ground subterms are
/// preprocessed. They then match the same instances, so it does not matter
/// which of them the map keeps.
type TriggerMap = BTreeMap<Node, (Rc<Trigger>, bool)>;

/// This class is responsible for instantiating quantifiers based on
/// automatically generated triggers. It selects pattern terms, generates
/// and manages triggers, and uses a strategy for processing them.
pub struct InstStrategyAutoGenTriggers {
    base: InstStrategy_data,
    /// trigger generation strategy
    d_tr_strategy: TriggerSelMode,
    /// regeneration
    d_regenerate: bool,
    d_regenerate_frequency: i32,
    /// (single,multi) triggers for each quantifier
    d_auto_gen_trigger: [BTreeMap<Node, TriggerMap>; 2],
    d_counter: BTreeMap<Node, i32>,
    /// single, multi triggers for each quantifier
    d_patTerms: [BTreeMap<Node, Vec<Node>>; 2],
    /// The set of quantified formulas we have already made triggers for
    d_madeTriggers: BTreeSet<Node>,
    // processed trigger this round
    d_processed_trigger: BTreeMap<Node, BTreeMap<Node, bool>>,
    // instantiation no patterns
    d_user_no_gen: BTreeMap<Node, Vec<Node>>,
    // number of trigger variables per quantifier
    d_num_trigger_vars: BTreeMap<Node, u32>,
    d_pat_to_mpat: BTreeMap<Node, Node>,
    /// has user patterns
    d_hasUserPatterns: BTreeMap<Node, bool>,
    /// Pointer to the module that computes relevance of quantifiers, which is
    /// owned by the instantiation engine that owns this class.
    d_quant_rel: Option<Weak<QuantRelevance>>,
}

impl InstStrategyAutoGenTriggers {
    pub fn new(
        env: &Rc<Env>,
        td: &Weak<TriggerDatabase>,
        qs: &Weak<QuantifiersState>,
        qim: &Weak<QuantifiersInferenceManager>,
        qr: &Weak<QuantifiersRegistry>,
        tr: &Weak<TermRegistry>,
        qrlv: Option<Weak<QuantRelevance>>,
    ) -> Self {
        let base = InstStrategy_data::new(env, td, qs, qim, qr, tr);
        // how to select trigger terms
        let d_tr_strategy = base.base.options().borrow().quantifiers().triggerSelMode;
        // whether to select new triggers during the search
        //
        // eikon: --increment-triggers is on (see the header).
        let d_regenerate_frequency = 3;
        let d_regenerate = true;
        Self {
            base,
            d_tr_strategy,
            d_regenerate,
            d_regenerate_frequency,
            d_auto_gen_trigger: [BTreeMap::new(), BTreeMap::new()],
            d_counter: BTreeMap::new(),
            d_patTerms: [BTreeMap::new(), BTreeMap::new()],
            d_madeTriggers: BTreeSet::new(),
            d_processed_trigger: BTreeMap::new(),
            d_user_no_gen: BTreeMap::new(),
            d_num_trigger_vars: BTreeMap::new(),
            d_pat_to_mpat: BTreeMap::new(),
            d_hasUserPatterns: BTreeMap::new(),
            d_quant_rel: qrlv,
        }
    }

    /// Generate triggers for quantified formula q.
    fn generateTriggers(&mut self, q: &Node) {
        // first, generate the set of pattern terms
        if !self.generatePatternTerms(q) {
            return;
        }
        // note that making triggers again may generate new ones, e.g. for
        // multi-triggers where the selection is nondeterministic.
        let mut alreadyMadeTriggers = true;
        if !self.d_madeTriggers.contains(q) {
            alreadyMadeTriggers = false;
            self.d_madeTriggers.insert(q.clone());
        }
        let relevantTriggers = self
            .base
            .base
            .options()
            .borrow()
            .quantifiers()
            .relevantTriggers;
        let multiTriggerWhenSingle = self
            .base
            .base
            .options()
            .borrow()
            .quantifiers()
            .multiTriggerWhenSingle;
        // first, generate single triggers
        let mut patTermsSingle = self.d_patTerms[0].entry(q.clone()).or_default().clone();
        // Generating single triggers is deterministic. Only do this the first time
        // (when alreadyMadeTriggers is false), since this code will generate no
        // new triggers on subsequent calls.
        if !alreadyMadeTriggers && !patTermsSingle.is_empty() {
            let mut numSingleTriggersToUse = patTermsSingle.len();
            if relevantTriggers {
                self.sortPatTermsByRelevance(&mut patTermsSingle);
                self.d_patTerms[0].insert(q.clone(), patTermsSingle.clone());
                // consider only those that have the same score as the best
                numSingleTriggersToUse = 1;
                let qrel = self.quantRel();
                let nqfs_curr =
                    qrel.getNumQuantifiersForSymbol(&patTermsSingle[0].getOperator()) as u32;
                while numSingleTriggersToUse < patTermsSingle.len()
                    && qrel.getNumQuantifiersForSymbol(
                        &patTermsSingle[numSingleTriggersToUse].getOperator(),
                    ) as u32
                        <= nqfs_curr
                {
                    numSingleTriggersToUse += 1;
                }
            }
            // add all considered single triggers
            for pat in patTermsSingle.iter().take(numSingleTriggersToUse) {
                let ntv = *self.d_num_trigger_vars.entry(q.clone()).or_default() as usize;
                let tr = self.base.d_td.get().mkTrigger_node(
                    q,
                    pat,
                    Some(false),
                    Some(TriggerDatabase::TR_RETURN_NULL),
                    Some(ntv),
                    Some(false),
                );
                self.addTrigger(tr, q);
            }
            if !multiTriggerWhenSingle {
                return;
            }
        }
        // now consider multi-triggers
        let mut patTermsMulti = self.d_patTerms[1].entry(q.clone()).or_default().clone();
        if patTermsMulti.is_empty() {
            return;
        }
        if alreadyMadeTriggers {
            // shuffle randomly if we've already made a multi trigger
            shuffle(&mut patTermsMulti, &*Random::getRandom());
        } else {
            // otherwise, the default ordering may incorporate relevance
            self.sortPatTermsByRelevance(&mut patTermsMulti);
        }
        self.d_patTerms[1].insert(q.clone(), patTermsMulti.clone());
        // will possibly want to get an old trigger
        let ntv = *self.d_num_trigger_vars.entry(q.clone()).or_default() as usize;
        let tr = self.base.d_td.get().mkTrigger(
            q,
            &patTermsMulti,
            Some(false),
            Some(TriggerDatabase::TR_GET_OLD),
            Some(ntv),
            Some(false),
        );
        self.addTrigger(tr, q);
        // we only add a single multi-trigger
    }

    /// Generate pattern terms for quantified formula q.
    fn generatePatternTerms(&mut self, f: &Node) -> bool {
        if self.d_patTerms[0].contains_key(f) {
            // already generated
            return true;
        }
        // determine all possible pattern terms based on trigger term selection
        // strategy d_tr_strategy
        self.d_patTerms[0].insert(f.clone(), Vec::new());
        self.d_patTerms[1].insert(f.clone(), Vec::new());
        let mut patTermsF: Vec<Node> = Vec::new();
        let mut tinfo: BTreeMap<Node, TriggerTermInfo> = BTreeMap::new();
        let nm = self.base.base.nodeManager();
        // well-defined function: can assume LHS is only pattern
        //
        // eikon: --quant-fun-wd is off (see the header).
        // otherwise, use algorithm for collecting pattern terms
        if patTermsF.is_empty() {
            let bd = self.base.d_qreg.get().getInstConstantBody(f);
            let ung = self.d_user_no_gen.entry(f.clone()).or_default().clone();
            let pts = {
                let opts = self.base.base.options();
                let opts = opts.borrow();
                PatternTermSelector::new(&opts, f, self.d_tr_strategy, Some(&ung), Some(true))
            };
            pts.collect(&bd, &mut patTermsF, &mut tinfo);
            // eikon: --relational-triggers is off (see the header).
        }
        // sort into single/multi triggers, calculate which terms should not be
        // considered
        let mut vcMap: BTreeMap<Node, bool> = BTreeMap::new();
        for p in &patTermsF {
            Assert!(p.getKind() != Kind::NOT);
            let tip = tinfo.entry(p.clone()).or_default();
            for v in &tip.d_fv {
                vcMap.entry(v.clone()).or_insert(true);
            }
            // eikon: no trigger is expendable without --relational-triggers
            // (see the header).
        }
        self.d_num_trigger_vars
            .insert(f.clone(), vcMap.len() as u32);
        let ntv = vcMap.len();
        if ntv > 0 && ntv < f[0].getNumChildren() {
            // Invoke partial trigger strategy: partition variables of quantified
            // formula into (X,Y) where X are contained in a trigger and Y are not.
            // We then force a split of the quantified formula so that it becomes:
            //   forall X. forall Y. P( X, Y )
            // and hence is treatable by E-matching. We only do this for "standard"
            // quantified formulas (those with only two children), since this
            // technique should not be used for e.g. quantifiers marked for
            // quantifier elimination.
            //
            // eikon: --partial-triggers is off (see the header).
            return false;
        }
        for patf in &patTermsF {
            let mut pat = patf.clone();
            let mpat = pat.clone();
            // process the pattern: if it has a required polarity, consider it
            Assert!(tinfo.contains_key(&pat));
            let (rpol, rpoleq, num_fv) = {
                let ti = &tinfo[&pat];
                (ti.d_reqPol, ti.d_reqPolEq.clone(), ti.d_fv.len() as u32)
            };
            // Currently, we have ad-hoc treatment for relational triggers that
            // are not handled by RelationalMatchGen.
            let isAdHocRelationalTrigger = TriggerTermInfo::isRelationalTrigger(&pat)
                && !TriggerTermInfo::isUsableRelationTrigger(&pat);
            if rpol != 0 {
                Assert!(rpol == 1 || rpol == -1);
                if isAdHocRelationalTrigger {
                    pat = if rpol == -1 { pat.negate() } else { pat };
                } else {
                    Assert!(
                        TriggerTermInfo::isAtomicTrigger(&pat)
                            || TriggerTermInfo::isUsableRelationTrigger(&pat)
                    );
                    // eikon: --literal-matching is use (see the header).
                    if pat.getType(None).isBoolean() && rpoleq.isNull() {
                        pat = pat.eqNode(&nm.mkConst(&(rpol == -1))).negate();
                    } else {
                        Assert!(!rpoleq.isNull());
                        if rpol == -1 {
                            // all equivalence classes except rpoleq
                            pat = pat.eqNode(&rpoleq).negate();
                        }
                    }
                }
            } else if isAdHocRelationalTrigger {
                // consider both polarities
                self.addPatternToPool(f, &pat.negate(), num_fv, &mpat);
            }
            self.addPatternToPool(f, &pat, num_fv, &mpat);
        }
        // tinfo not used below this point
        true
    }

    fn addPatternToPool(&mut self, q: &Node, pat: &Node, num_fv: u32, mpat: &Node) {
        self.d_pat_to_mpat.insert(pat.clone(), mpat.clone());
        // eikon: --partial-triggers is off (see the header).
        let num_vars = q[0].getNumChildren() as u32;
        if num_fv == num_vars {
            self.d_patTerms[0]
                .entry(q.clone())
                .or_default()
                .push(pat.clone());
        } else {
            self.d_patTerms[1]
                .entry(q.clone())
                .or_default()
                .push(pat.clone());
        }
    }

    fn addTrigger(&mut self, tr: Option<Rc<Trigger>>, q: &Node) {
        let Some(tr) = tr else {
            return;
        };
        // eikon: there are no partial triggers (see the header).
        Assert!(
            *self.d_num_trigger_vars.entry(q.clone()).or_default() as usize
                >= q[0].getNumChildren()
        );
        let tindex: usize;
        if tr.isMultiTrigger() {
            // disable all other multi triggers
            let agt = self.d_auto_gen_trigger[1].entry(q.clone()).or_default();
            for v in agt.values_mut() {
                v.1 = false;
            }
            tindex = 1;
        } else {
            tindex = 0;
        }
        // making it during an instantiation round, so must reset
        let agt = self.d_auto_gen_trigger[tindex]
            .entry(q.clone())
            .or_default();
        match agt.get_mut(tr.getTriggerNode()) {
            None => {
                tr.resetInstantiationRound();
                tr.reset(&Node::null());
                agt.insert(tr.getTriggerNode().clone(), (tr.clone(), true));
            }
            Some(v) => {
                v.1 = true;
            }
        }
    }

    /// has user patterns
    fn hasUserPatterns(&mut self, q: &Node) -> bool {
        if q.getNumChildren() != 3 {
            return false;
        }
        if let Some(it) = self.d_hasUserPatterns.get(q) {
            return *it;
        }
        let hasPat = q[2].begin().any(|ip| ip.getKind() == Kind::INST_PATTERN);
        self.d_hasUserPatterns.insert(q.clone(), hasPat);
        hasPat
    }

    /// add pattern
    pub fn addUserNoPattern(&mut self, q: &Node, pat: &Node) {
        Assert!(pat.getKind() == Kind::INST_NO_PATTERN && pat.getNumChildren() == 1);
        let ung = self.d_user_no_gen.entry(q.clone()).or_default();
        let p0 = Node::from(&pat[0]);
        if !ung.contains(&p0) {
            ung.push(p0);
        }
    }

    /// eikon: the relevance module, which is given with --relevant-triggers.
    fn quantRel(&self) -> Rc<QuantRelevance> {
        self.d_quant_rel.as_ref().expect("a relevance module").get()
    }

    /// If relevant triggers is enabled, sort terms in patTerms based on how often
    /// they occur.
    fn sortPatTermsByRelevance(&self, patTerms: &mut [Node]) {
        if !self
            .base
            .base
            .options()
            .borrow()
            .quantifiers()
            .relevantTriggers
        {
            return;
        }
        let qrel = self.quantRel();
        let mut d_op_map: BTreeMap<Node, Node> = BTreeMap::new();
        for p in patTerms.iter() {
            Assert!(self.d_pat_to_mpat.contains_key(p));
            Assert!(self.d_pat_to_mpat[p].hasOperator());
            d_op_map.insert(p.clone(), self.d_pat_to_mpat[p].getOperator());
        }
        // sort based on # occurrences (this will cause Trigger to select rarer
        // symbols)
        patTerms.sort_by_key(|p| qrel.getNumQuantifiersForSymbol(&d_op_map[p]));
    }
}

impl InstStrategy for InstStrategyAutoGenTriggers {
    fn InstStrategy_data(&self) -> &InstStrategy_data {
        &self.base
    }

    /// identify
    fn identify(&self) -> String {
        "AutoGenTriggers".to_string()
    }

    /// process functions
    fn processResetInstantiationRound(&mut self, _effort: Effort) {
        // reset triggers
        for agts in &self.d_auto_gen_trigger {
            for agt in agts.values() {
                for (t, _) in agt.values() {
                    t.resetInstantiationRound();
                    t.reset(&Node::null());
                }
            }
        }
        self.d_processed_trigger.clear();
    }

    /// Process
    fn process(&mut self, f: &Node, _effort: Effort, e: i32) -> InstStrategyStatus {
        let upMode = self.getInstUserPatMode();
        // we don't auto-generate triggers if the mode is trust or strict
        if self.hasUserPatterns(f)
            && (upMode == UserPatMode::TRUST || upMode == UserPatMode::STRICT)
        {
            return InstStrategyStatus::STATUS_UNKNOWN;
        }
        let peffort = if self.hasUserPatterns(f)
            && upMode != UserPatMode::IGNORE
            && upMode != UserPatMode::RESORT
        {
            2
        } else {
            1
        };
        if e < peffort {
            return InstStrategyStatus::STATUS_UNFINISHED;
        }
        let r#gen: bool;
        if e == peffort {
            match self.d_counter.get_mut(f) {
                None => {
                    self.d_counter.insert(f.clone(), 0);
                    r#gen = true;
                }
                Some(c) => {
                    *c += 1;
                    r#gen = self.d_regenerate && *c % self.d_regenerate_frequency == 0;
                }
            }
        } else {
            r#gen = true;
        }
        if r#gen {
            self.generateTriggers(f);
            if *self.d_counter.entry(f.clone()).or_default() == 0
                && self.d_auto_gen_trigger[0]
                    .entry(f.clone())
                    .or_default()
                    .is_empty()
                && self.d_auto_gen_trigger[1]
                    .entry(f.clone())
                    .or_default()
                    .is_empty()
                && !QuantAttributes::hasPattern(f)
                && self.base.base.isOutputOn(OutputTag::TRIGGER)
            {
                let out = self.base.base.output(OutputTag::TRIGGER);
                let out = &mut *out.borrow_mut();
                stream!(out, "(no-trigger ", f, ")", endl);
            }
        }
        // eikon: --trigger-active-sel is all (see the header).

        let qstate = self.base.d_qstate.get();
        let multiTriggerPriority = self
            .base
            .base
            .options()
            .borrow()
            .quantifiers()
            .multiTriggerPriority;
        let mut hasInst = false;
        for r in 0..2 {
            let agt: Vec<(Node, Rc<Trigger>, bool)> = self.d_auto_gen_trigger[r]
                .entry(f.clone())
                .or_default()
                .iter()
                .map(|(k, (t, b))| (k.clone(), t.clone(), *b))
                .collect();
            for (key, tr, active) in &agt {
                if !*active {
                    // trigger is null or currently disabled
                    continue;
                }
                let processed = self.d_processed_trigger.entry(f.clone()).or_default();
                if processed.contains_key(key) {
                    // trigger is already processed this round
                    continue;
                }
                processed.insert(key.clone(), true);
                let numInst = tr.addInstantiations();
                hasInst = numInst > 0 || hasInst;
                if qstate.isInConflict() {
                    break;
                }
            }
            if qstate.isInConflict() || (hasInst && multiTriggerPriority) {
                break;
            }
        }
        InstStrategyStatus::STATUS_UNKNOWN
    }
}
