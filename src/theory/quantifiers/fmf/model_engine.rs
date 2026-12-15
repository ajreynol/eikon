//! Port of src/theory/quantifiers/fmf/model_engine.{h,cpp}.
//!
//! Model Engine class.
//!
//! eikon: ModelEngine is a QuantifiersModule, so it implements that trait,
//! holding `QuantifiersModule_data` as `base` (docs/porting.md, "Inheritance
//! and virtual methods"); what its methods change is in `Cell`s and
//! `RefCell`s. Its model builder, which the quantifiers engine owns, is a
//! `Weak`. The fallback of `exhaustiveInstantiate` iterates over the set of
//! the theory model (see the header of rep_set_iterator). The methods that
//! only trace (`debugPrint`) or return nothing (`explain`) are omitted, and
//! `registerQuantifier`, which only traces, does nothing. In `checkModel`,
//! the loop over uninterpreted sorts, which cvc5 calls a debugging setup, is
//! kept without its traces: finding no internal representative for a
//! representative makes the check incomplete, and the model basis term of
//! each sort is made there.
//!
//! Left out, for option values that safe mode never has: the instantiation
//! at standard effort (`--mbqi-interleave` is expert, and nothing sets it),
//! and the branch of `checkModel` for `--fmf-mbqi=trust` (`--fmf-mbqi` is
//! expert, and safe mode sets it to nothing else than its default `fmc` or
//! `none`). Left out, as nothing reaches them (docs/cvc5-changes.md, "Code
//! that nothing reaches"): `d_triedLemmas` and `d_totalLemmas`, which only
//! tracing reads, with the loop of `checkModel` that computes the latter.

use std::cell::{Cell, RefCell};
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::base::pointer::Pointer;
use crate::expr::node::{Node, TNode};
use crate::expr::type_node::TypeNode;
use crate::options::FmfMbqiMode;
use crate::smt::env::Env;
use crate::theory::incomplete_id::IncompleteId;
use crate::theory::inference_id::InferenceId;
use crate::theory::quantifiers::fmf::model_builder::QModelBuilder;
use crate::theory::quantifiers::quant_module::{
    QEFFORT_MODEL, QEffort, QuantifiersModule, QuantifiersModule_data,
};
use crate::theory::quantifiers::quant_rep_bound_ext::QRepBoundExt;
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_registry::QuantifiersRegistry;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::rep_set_iterator::RepSetIterator;
use crate::theory::theory::{EFFORT_LAST_CALL, Effort};
use crate::theory::theory_state::TheoryState;
use crate::util::hash::HashSet;

pub struct ModelEngine {
    base: QuantifiersModule_data,
    // temporary statistics
    // is the exhaustive instantiation incomplete?
    d_incomplete_check: Cell<bool>,
    d_addedLemmas: Cell<i32>,
    /// Pointer to the model builder of quantifiers engine
    d_builder: Weak<dyn QModelBuilder>,
    /// set of quantified formulas for which check was incomplete
    d_incompleteQuants: RefCell<HashSet<Node>>,
}

impl ModelEngine {
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        qim: &Weak<QuantifiersInferenceManager>,
        qr: &Weak<QuantifiersRegistry>,
        tr: &Weak<TermRegistry>,
        builder: &Weak<dyn QModelBuilder>,
    ) -> Rc<Self> {
        Rc::new(Self {
            base: QuantifiersModule_data::new(env, qs, qim, qr, tr),
            d_incomplete_check: Cell::new(true),
            d_addedLemmas: Cell::new(0),
            d_builder: builder.clone(),
            d_incompleteQuants: RefCell::new(HashSet::default()),
        })
    }
}

impl QuantifiersModule for ModelEngine {
    fn QuantifiersModule_data(&self) -> &QuantifiersModule_data {
        &self.base
    }

    /// Identify this module
    fn identify(&self) -> String {
        "fmf-inst".to_string()
    }

    fn needsCheck(&self, e: Effort) -> bool {
        e == EFFORT_LAST_CALL
    }

    /// eikon: `--mbqi-interleave` is expert, so it is off (see the header).
    fn needsModel(&self, _e: Effort) -> QEffort {
        QEFFORT_MODEL
    }

    fn reset_round(&self, _e: Effort) {
        self.d_incomplete_check.set(true);
    }

    fn check(&self, _e: Effort, quant_e: QEffort) {
        // eikon: `--mbqi-interleave` is expert, so it is off (see the header).
        if quant_e == QEFFORT_MODEL {
            Assert!(!self.getState().isInConflict());

            // the following will test that the model satisfies all asserted universal
            // quantifiers by
            //  (model-based) exhaustive instantiation.
            self.beginCallDebug();
            self.d_incomplete_check.set(false);
            // successfully built an acceptable model, now check it
            self.checkModel();

            self.endCallDebug();
        }
    }

    fn checkComplete(&self, incId: &mut IncompleteId) -> bool {
        if self.d_incomplete_check.get() {
            *incId = IncompleteId::QUANTIFIERS_FMF;
            return false;
        }
        true
    }

    fn checkCompleteFor(&self, q: &Node) -> bool {
        !self.d_incompleteQuants.borrow().contains(q)
    }

    /// eikon: cvc5's only traces (see the header).
    fn registerQuantifier(&self, _f: &Node) {}
}

impl ModelEngine {
    // check model
    fn checkModel(&self) -> i32 {
        let fm = self.getTermRegistry().getModel();

        // for debugging, setup
        let types: Vec<(TypeNode, Vec<Node>)> = fm
            .getRepSetPtr()
            .d_type_reps
            .iter()
            .filter(|(tn, _)| tn.isUninterpretedSort())
            .map(|(tn, reps)| (tn.clone(), reps.clone()))
            .collect();
        for (tn, reps) in &types {
            for rep in reps {
                let r = fm.getInternalRepresentative(rep, &Node::null(), 0);
                if r.isNull() {
                    // there was an invalid equivalence class
                    self.d_incomplete_check.set(true);
                }
            }
            fm.getModelBasisTerm(tn);
        }

        self.d_addedLemmas.set(0);

        // FMC uses two sub-effort levels.
        // eikon: the trust mode is left out (see the header).
        let mode = self.base.base.options().borrow().quantifiers().fmfMbqiMode;
        let e_max = if mode == FmfMbqiMode::FMC { 2 } else { 1 };
        let qstate = self.getState();
        for e in 0..e_max {
            self.d_incompleteQuants.borrow_mut().clear();
            for i in 0..fm.getNumAssertedQuantifiers() {
                let q = fm.getAssertedQuantifier(i, Some(true));
                // determine if we should check this quantifier
                if !fm.isQuantifierActive(&TNode::from(&q)) {
                    continue;
                }
                if !self.shouldProcess(&q) {
                    self.d_incompleteQuants.borrow_mut().insert(q);
                    continue;
                }
                self.exhaustiveInstantiate(&q, e);
                if qstate.isInConflict() {
                    break;
                }
            }
            if self.d_addedLemmas.get() > 0 {
                break;
            } else {
                Assert!(!qstate.isInConflict());
            }
        }

        self.d_addedLemmas.get()
    }

    // exhaustively instantiate quantifier (possibly using mbqi)
    fn exhaustiveInstantiate(&self, q: &Node, effort: i32) {
        // first check if the builder can do the exhaustive instantiation
        let builder = self.d_builder.get();
        let prev_alem = builder.getNumAddedLemmas();
        let fm = self.getTermRegistry().getModel();
        let retEi = builder.doExhaustiveInstantiation(&*fm, q, effort);
        if retEi != 0 {
            if retEi < 0 {
                self.d_incompleteQuants.borrow_mut().insert(q.clone());
            }
            self.d_addedLemmas
                .set(self.d_addedLemmas.get() + (builder.getNumAddedLemmas() - prev_alem) as i32);
        } else {
            let qbi = self
                .getQuantifiersRegistry()
                .getQuantifiersBoundInference()
                .clone();
            // create a rep set iterator and iterate over the (relevant) domain of the
            // quantifier
            let qrbe = QRepBoundExt::new(&qbi, &self.getTermRegistry());
            // eikon: fm->getRepSet(), the set of the theory model (see the
            // header of rep_set_iterator).
            let tm = fm.getTheoryModel();
            let mut riter = RepSetIterator::new(&tm.TheoryModel_data().d_rep_set, Some(&qrbe));
            if riter.setQuantifier(q) && !riter.isIncomplete() {
                let mut addedLemmas = 0;
                let inst = self.getInferenceManager().getInstantiate();
                let fmfOneInstPerRound = self
                    .base
                    .base
                    .options()
                    .borrow()
                    .quantifiers()
                    .fmfOneInstPerRound;
                let qstate = self.getState();
                while !riter.isFinished() && (addedLemmas == 0 || !fmfOneInstPerRound) {
                    // instantiation was not shown to be true, construct the term vector
                    let mut terms: Vec<Node> = Vec::new();
                    riter.getCurrentTerms(&mut terms);
                    // add as instantiation
                    inst.processInstantiationRep(q, &mut terms);
                    if inst.addInstantiation(
                        q,
                        &mut terms,
                        InferenceId::QUANTIFIERS_INST_FMF_EXH,
                        None,
                        None,
                    ) {
                        addedLemmas += 1;
                        if qstate.isInConflict() {
                            break;
                        }
                    }
                    riter.increment();
                }
                self.d_addedLemmas
                    .set(self.d_addedLemmas.get() + addedLemmas);
            }
            // if the iterator is incomplete, we will return unknown instead of sat if
            // no instantiations are added this round
            if riter.isIncomplete() {
                self.d_incompleteQuants.borrow_mut().insert(q.clone());
            }
        }
    }

    /// Should we process quantified formula q?
    fn shouldProcess(&self, q: &Node) -> bool {
        if !self.getQuantifiersRegistry().hasOwnership(q, self) {
            return false;
        }
        // if finite model finding or fmf bound is on, we process everything
        {
            let opts = self.base.base.options();
            let opts = opts.borrow();
            if opts.quantifiers().finiteModelFind || opts.quantifiers().fmfBound {
                return true;
            }
        }
        // otherwise, we are only using model-based instantiation for internal
        // quantified formulas
        let qattr = self.getQuantifiersRegistry();
        let qattr = qattr.getQuantAttributes();
        qattr.isQuantBounded(q)
    }
}
