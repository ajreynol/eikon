//! Port of src/theory/quantifiers/sygus/synth_engine.{h,cpp}.
//!
//! The quantifiers module for SyGuS instantiation.
//!
//! eikon: SynthEngine is a QuantifiersModule, so it implements that trait,
//! holding `QuantifiersModule_data` as `base` (docs/porting.md, "Inheritance
//! and virtual methods"). It gives the quantifiers registry a `Weak` to
//! itself when it takes ownership of a formula, so it is made by
//! `Rc::new_cyclic` and keeps that `Weak` (`d_this`). Its conjectures are
//! `Rc`s, as they point back to themselves; `d_conj`, which cvc5 keeps as a
//! pointer to the first one, is read from `d_conjs`. The statistics, which
//! the conjectures share, are an `Rc`. The `Trace` statements, and the code
//! under `TraceIsOn`, are not ported.
//!
//! Simplified, as safe mode fixes the option: `--sygus-rec-fun-infer` is
//! expert and on, and cvc5 never sets it, so `checkOwnership` tests every
//! formula for a recursive function definition when `--sygus-rec-fun` is on
//! (which it is, except in the subsolver that checks synthesis solutions).

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::expr::node::Node;
use crate::smt::env::Env;
use crate::theory::inference_manager_buffered::InferenceManagerBuffered;
use crate::theory::quantifiers::quant_module::{
    QEFFORT_MODEL, QEffort, QuantifiersModule, QuantifiersModule_data,
};
use crate::theory::quantifiers::quantifiers_attributes::QuantAttributes;
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_registry::QuantifiersRegistry;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::sygus::sygus_stats::SygusStatistics;
use crate::theory::quantifiers::sygus::synth_conjecture::SynthConjecture;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::theory::{EFFORT_LAST_CALL, Effort};
use crate::theory::theory_state::TheoryState;
use crate::util::resource_manager::Resource;

/// Synth Engine
///
/// This is the quantifiers module for SyGuS instantiation. It manages the
/// conjectures, each a SynthConjecture.
pub struct SynthEngine {
    base: QuantifiersModule_data,
    /// eikon: this engine, for the quantifiers registry.
    d_this: Weak<SynthEngine>,
    /// the conjecture formula(s) we are waiting to assign
    d_conjs: RefCell<Vec<Rc<SynthConjecture>>>,
    /// The statistics
    d_statistics: Rc<SygusStatistics>,
}

impl SynthEngine {
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        qim: &Weak<QuantifiersInferenceManager>,
        qr: &Weak<QuantifiersRegistry>,
        tr: &Weak<TermRegistry>,
    ) -> Rc<Self> {
        Rc::new_cyclic(|this| {
            let base = QuantifiersModule_data::new(env, qs, qim, qr, tr);
            let d_statistics = Rc::new(SygusStatistics::new(&base.base.statisticsRegistry()));
            let conj = SynthConjecture::new(env, qs, qim, qr, tr, &d_statistics);
            SynthEngine {
                base,
                d_this: this.clone(),
                d_conjs: RefCell::new(vec![conj]),
                d_statistics,
            }
        })
    }

    /// get synthesis solutions
    ///
    /// This function adds entries to sol_map that map functions-to-synthesize
    /// with their solutions, for all active conjectures. This should be
    /// called immediately after the solver answers unsat for sygus input.
    ///
    /// For details on what is added to sol_map, see
    /// SynthConjecture::getSynthSolutions.
    pub fn getSynthSolutions(&self, sol_map: &mut BTreeMap<Node, BTreeMap<Node, Node>>) -> bool {
        // Note that d_conjs should be size one. If it has not been assigned,
        // by convention we return true for this method, which may correspond
        // to a case where all functions-to-synthesize were unconstrained.
        let conjs = self.d_conjs.borrow().clone();
        for c in &conjs {
            if c.isAssigned() && !c.getSynthSolutions(sol_map) {
                // if one conjecture fails, we fail overall
                return false;
            }
        }
        true
    }

    /// assign quantified formula q as a conjecture
    ///
    /// This method either assigns q to a synthesis conjecture object in
    /// d_conjs, or otherwise reduces q to an equivalent form. This method
    /// does the latter if this class determines that it would rather rewrite
    /// q to an equivalent form r (in the case of single invocation
    /// conjectures, as determined by CegSingleInv::preRegisterConjecture,
    /// which is preferred over q).
    fn assignConjecture(&self, q: &Node) {
        // allocate a new synthesis conjecture if not assigned
        let last = self.d_conjs.borrow().last().cloned().expect("a conjecture");
        let conj = if last.isAssigned() {
            let d = &self.base;
            let c = SynthConjecture::new(
                &d.base.env(),
                &d.d_qstate,
                &d.d_qim,
                &d.d_qreg,
                &d.d_treg,
                &self.d_statistics,
            );
            self.d_conjs.borrow_mut().push(Rc::clone(&c));
            c
        } else {
            last
        };
        conj.assign(q);
    }

    /// check conjecture
    ///
    /// This method returns true if the conjecture is finished processing
    /// solutions for this call to SynthEngine::check().
    fn checkConjecture(&self, conj: &SynthConjecture) -> bool {
        let qim = self.getInferenceManager();
        let prevPending = qim.numPendingLemmas();
        let ret = conj.doCheck();
        // if we added a lemma, return true
        if qim.numPendingLemmas() > prevPending {
            return true;
        }
        ret
    }
}

impl QuantifiersModule for SynthEngine {
    fn QuantifiersModule_data(&self) -> &QuantifiersModule_data {
        &self.base
    }

    /// presolve
    ///
    /// Called at the beginning of each call to solve a synthesis problem,
    /// which may be e.g. a check-synth or get-abduct call.
    fn presolve(&self) {
        let conjs = self.d_conjs.borrow().clone();
        for c in &conjs {
            c.presolve();
        }
    }

    /// needs check, return true if e is last call
    fn needsCheck(&self, e: Effort) -> bool {
        e >= EFFORT_LAST_CALL
    }

    /// needs model, which we require a model for
    fn needsModel(&self, _e: Effort) -> QEffort {
        QEFFORT_MODEL
    }

    /// Call during quantifier engine's check
    fn check(&self, _e: Effort, quant_e: QEffort) {
        // are we at the proper effort level?
        if quant_e != QEFFORT_MODEL {
            return;
        }
        let qstate = self.getState();
        let valuation = qstate.getValuation();
        let mut activeCheckConj: Vec<Rc<SynthConjecture>> = Vec::new();
        let conjs = self.d_conjs.borrow().clone();
        for sc in &conjs {
            let mut active = false;
            let mut value = false;
            if valuation.hasSatValue(
                &crate::expr::node::TNode::from(&sc.getConjecture()),
                Some(&mut value),
            ) {
                active = value;
            }
            if active && sc.needsCheck() {
                activeCheckConj.push(Rc::clone(sc));
            }
        }
        let rm = self.base.base.env().getResourceManager();
        loop {
            rm.spendResource(Resource::SygusCheckStep);
            let mut acnext: Vec<Rc<SynthConjecture>> = Vec::new();
            for sc in &activeCheckConj {
                if !self.checkConjecture(sc) {
                    acnext.push(Rc::clone(sc));
                }
            }
            activeCheckConj = acnext;
            if activeCheckConj.is_empty() || self.getState().getValuation().needCheck() || rm.out()
            {
                break;
            }
        }
    }

    /// check ownership
    fn checkOwnership(&self, q: &Node) {
        // take ownership of quantified formulas with sygus attribute, and
        // function definitions when the sygusRecFun option is true.
        let qreg = self.getQuantifiersRegistry();
        let isSygus = qreg.getQuantAttributes().isSygus(q);
        if isSygus {
            let m: Weak<dyn QuantifiersModule> = self.d_this.clone();
            qreg.setOwner(q, &m, Some(2));
            return;
        }
        let sygusRecFun = self.base.base.options().borrow().quantifiers().sygusRecFun;
        if sygusRecFun {
            // see if we should try to infer that it is a recursive function
            // eikon: --sygus-rec-fun-infer is always on (see the header).
            let tds = self
                .getTermRegistry()
                .getTermDatabaseSygus()
                .expect("the sygus term database");
            let fde = tds.getFunDefEvaluator();
            // if it can be inferred as a recursive function definition, we
            // take ownership
            if fde.isDefinition(q) {
                let m: Weak<dyn QuantifiersModule> = self.d_this.clone();
                qreg.setOwner(q, &m, Some(2));
            }
        }
    }

    /// Called for new quantifiers
    fn registerQuantifier(&self, q: &Node) {
        // if we did not take ownership above, ignore
        let qreg = self.getQuantifiersRegistry();
        let isOwner = match qreg.getOwner(q) {
            Some(mo) => std::ptr::addr_eq(Rc::as_ptr(&mo), self as *const SynthEngine),
            None => false,
        };
        if !isOwner {
            return;
        }
        let isSygus = qreg.getQuantAttributes().isSygus(q);
        if isSygus {
            // assign it now
            self.assignConjecture(q);
            return;
        }
        // otherwise it should be a recursive function definition
        Assert!(self.base.base.options().borrow().quantifiers().sygusRecFun);
        // If it is a recursive function definition, add it to the function
        // definition evaluator class.
        let tds = self
            .getTermRegistry()
            .getTermDatabaseSygus()
            .expect("the sygus term database");
        tds.getFunDefEvaluator().assertDefinition(q);
    }

    /// Pre-register assertions. This is used as a heuristic for solution
    /// reconstruction, so that we remember expressions in the conjecture
    /// before preprocessing, since they may be helpful during solution
    /// reconstruction (Figure 5 of Reynolds et al CAV 2015)
    fn ppNotifyAssertions(&self, assertions: &[Node]) {
        let conj = self.d_conjs.borrow()[0].clone();
        for n in assertions {
            // check if it sygus conjecture
            if QuantAttributes::checkSygusConjecture(n) {
                // this is a sygus conjecture
                conj.ppNotifyConjecture(n);
            }
        }
    }

    /// Identify this module (for debugging, dynamic configuration, etc..)
    fn identify(&self) -> String {
        "SynthEngine".to_owned()
    }
}
