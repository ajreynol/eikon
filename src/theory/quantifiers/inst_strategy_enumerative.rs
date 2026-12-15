//! Port of src/theory/quantifiers/inst_strategy_enumerative.{h,cpp}.
//!
//! An enumerative instantiation strategy.
//!
//! The relevant domain, which the quantifiers modules own, is a `Weak`.
//!
//! Simplified, as safe mode fixes the options: `--enum-inst-limit`,
//! `--enum-inst-rd` and `--enum-inst-stratify` are expert and never set, so
//! they keep their defaults, no limit, true and false. The limit on the
//! number of rounds (`d_enumInstLimit`) and `presolve`, which sets it, are
//! left out, and so are its tests; `check` always starts with the relevant
//! domain (effort level 0), and does not stratify effort levels. cvc5's test
//! that the relevant domain exists is left out too: the quantifiers modules
//! always make it with this strategy.

use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::base::pointer::Pointer;
use crate::expr::node::{Node, TNode};
use crate::smt::env::Env;
use crate::theory::inference_id::InferenceId;
use crate::theory::inference_manager_buffered::InferenceManagerBuffered;
use crate::theory::quantifiers::quant_module::{
    QEffort, QuantifiersModule, QuantifiersModule_data,
};
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_registry::QuantifiersRegistry;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::relevant_domain::RelevantDomain;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::quantifiers::term_tuple_enumerator::{
    TermTupleEnumeratorEnv, mkTermTupleEnumerator, mkTermTupleEnumeratorRd,
};
use crate::theory::theory::{EFFORT_LAST_CALL, Effort};
use crate::theory::theory_state::TheoryState;

/// Enumerative instantiation
///
/// This class implements enumerative instantiation described
/// in Reynolds et al., "Revisiting Enumerative Instantiation".
///
/// It is an instance of QuantifiersModule, whose main
/// task is to make calls to QuantifiersEngine during
/// calls to QuantifiersModule::check(...).
///
/// This class adds instantiations based on enumerating
/// well-typed terms that occur in the current context
/// based on a heuristically determined ordering on
/// tuples of terms. This ordering incorporates
/// reasoning about the relevant domain of quantified
/// formulas (see theory/quantifiers/relevant_domain.h).
/// We consider only ground terms that occur in the
/// context due to Theorem 1 of "Revisiting Enumerative
/// Instantiation". Notice this theorem holds only for theories
/// with compactness. For theories such as arithmetic,
/// this class may introduce "default" terms that are
/// used in instantiations, say 0 for arithmetic, even
/// when the term 0 does not occur in the context.
///
/// This strategy is not enabled by default, and
/// is enabled by the option:
///   --full-saturate-quant
///
/// It is generally called with lower priority than
/// other instantiation strategies, although this
/// option interleaves it with other strategies
/// during quantifier effort level QEFFORT_STANDARD:
///   --fs-interleave
pub struct InstStrategyEnum {
    base: QuantifiersModule_data,
    /// Pointer to the relevant domain utility of quantifiers engine
    d_rd: Weak<RelevantDomain>,
}

impl InstStrategyEnum {
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        qim: &Weak<QuantifiersInferenceManager>,
        qr: &Weak<QuantifiersRegistry>,
        tr: &Weak<TermRegistry>,
        rd: &Weak<RelevantDomain>,
    ) -> Rc<Self> {
        Rc::new(Self {
            base: QuantifiersModule_data::new(env, qs, qim, qr, tr),
            d_rd: rd.clone(),
        })
    }

    /// process quantified formula
    ///
    /// q is the quantified formula we are constructing instances for.
    /// fullEffort is whether we are called at full effort.
    ///
    /// If this function returns true, then one instantiation
    /// (determined by an enumeration) was added via a successful
    /// call to QuantifiersEngine::addInstantiation(...).
    ///
    /// If fullEffort is true, then we may introduce a "default"
    /// well-typed term *not* occurring in the current context.
    /// This handles corner cases where there are no well-typed
    /// ground terms in the current context to instantiate with.
    ///
    /// The flag isRd indicates whether we are trying relevant domain
    /// instantiations. If this flag is false, we are trying arbitrary ground
    /// term instantiations.
    fn process(&self, quantifier: &Node, fullEffort: bool, isRd: bool) -> bool {
        // ignore if constant true (rare case of non-standard quantifier whose body
        // is rewritten to true)
        if quantifier[1].isConst() && *quantifier[1].getConst::<bool>() {
            return false;
        }

        let ie = self.getInferenceManager().getInstantiate();
        let ttec = TermTupleEnumeratorEnv {
            d_fullEffort: fullEffort,
            d_increaseSum: self.base.base.options().borrow().quantifiers().enumInstSum,
            d_tr: self.base.d_treg.clone(),
        };
        // make the enumerator, which is either relevant domain or term database
        // based on the flag isRd.
        let mut enumerator = if isRd {
            mkTermTupleEnumeratorRd(quantifier, &ttec, &self.d_rd)
        } else {
            mkTermTupleEnumerator(quantifier, &ttec, &self.base.d_qstate)
        };
        let mut terms: Vec<Node> = Vec::new();
        let mut failMask: Vec<bool> = Vec::new();
        enumerator.init();
        while enumerator.hasNext() {
            if self.getState().isInConflict() {
                // could be conflicting for an internal reason
                return false;
            }
            enumerator.next(&mut terms);
            // try instantiation
            failMask.clear();
            if ie.addInstantiationExpFail(
                quantifier,
                &mut terms,
                &mut failMask,
                InferenceId::QUANTIFIERS_INST_ENUM,
                None,
                None,
                None,
            ) {
                return true;
            } else {
                enumerator.failureReason(&failMask);
            }
        }
        false
        // TODO : term enumerator instantiation?
    }
}

impl QuantifiersModule for InstStrategyEnum {
    fn QuantifiersModule_data(&self) -> &QuantifiersModule_data {
        &self.base
    }

    /// Needs check.
    fn needsCheck(&self, e: Effort) -> bool {
        let options = self.base.base.options();
        let options = options.borrow();
        // if interleaved, we run at the same time as E-matching
        if options.quantifiers().enumInstInterleave && self.getState().getInstWhenNeedsCheck(e) {
            return true;
        }
        if options.quantifiers().enumInst && e >= EFFORT_LAST_CALL {
            return true;
        }
        false
    }

    /// Reset round.
    fn reset_round(&self, _e: Effort) {}

    /// Check.
    /// Adds instantiations for all currently asserted
    /// quantified formulas via calls to process(...)
    fn check(&self, _e: Effort, quant_e: QEffort) {
        let mut doCheck = false;
        let mut fullEffort = false;
        let (enumInstInterleave, enumInst) = {
            let options = self.base.base.options();
            let options = options.borrow();
            (
                options.quantifiers().enumInstInterleave,
                options.quantifiers().enumInst,
            )
        };
        if enumInstInterleave {
            // we only add when interleaved with other strategies
            doCheck = quant_e == QEffort::QEFFORT_STANDARD
                && self.getInferenceManager().hasPendingLemma();
        }
        if enumInst && !doCheck && !self.getState().getValuation().needCheck() {
            doCheck = quant_e == QEffort::QEFFORT_LAST_CALL;
            fullEffort = true;
        }
        if !doCheck {
            return;
        }
        Assert!(!self.getState().isInConflict());
        self.beginCallDebug();
        // eikon: rstart is 0, as --enum-inst-rd is true (see the header)
        let rstart: u32 = 0;
        let rend: u32 = if fullEffort { 1 } else { rstart };
        // eikon: cvc5 counts the lemmas added (addedLemmas), which only the
        // stratification of effort levels reads (see the header)
        // First try in relevant domain of all quantified formulas, if no
        // instantiations exist, try arbitrary ground terms.
        // Notice that this stratification of effort levels makes it so that some
        // quantified formulas may not be instantiated (if they have no instances
        // at effort level r=0 but another quantified formula does). We prefer
        // this stratification since effort level r=1 may be highly expensive in the
        // case where we have a quantified formula with many entailed instances.
        let fm = self.getTermRegistry().getModel();
        let nquant = fm.getNumAssertedQuantifiers();
        let mut alreadyProc: BTreeMap<Node, bool> = BTreeMap::new();
        for r in rstart..=rend {
            if r == 0 {
                self.d_rd.get().compute();
            }
            for i in 0..nquant {
                let q = fm.getAssertedQuantifier(i, Some(true));
                let doProcess = self.getQuantifiersRegistry().hasOwnership(&q, self)
                    && fm.isQuantifierActive(&TNode::from(&q))
                    && !alreadyProc.contains_key(&q);
                if doProcess {
                    if self.process(&q, fullEffort, r == 0) {
                        // don't need to mark this if we are not stratifying
                        // eikon: --enum-inst-stratify is false (see the header)
                        alreadyProc.insert(q.clone(), true);
                    }
                    if self.getState().isInConflict() {
                        break;
                    }
                }
            }
            if self.getState().isInConflict() {
                // we break if we are in conflict, or if we added any lemma at this
                // effort level and we stratify effort levels.
                // eikon: we do not stratify (see the header)
                break;
            }
        }
        self.endCallDebug();
    }

    /// Identify.
    fn identify(&self) -> String {
        "enum-inst".to_string()
    }
}
