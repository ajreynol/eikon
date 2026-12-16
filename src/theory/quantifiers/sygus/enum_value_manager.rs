//! Port of src/theory/quantifiers/sygus/enum_value_manager.{h,cpp}.
//!
//! Management of current value for an enumerator
//!
//! eikon: the term registry and the inference manager, which the quantifiers
//! theory owns, are `Weak`s; the statistics, which the synthesis engine owns,
//! are an `Rc`. The value generator and the callback are `Rc`s, since
//! `SygusEnumerator` keeps its callback by a `Weak`; the example evaluation
//! cache is an `Rc`, since the conjecture hands it out. What `getEnumeratedValue`
//! changes is in `RefCell`s, so that it takes `&self`. The `Trace`
//! statements, and the code under `TraceIsOn`, are not ported.
//!
//! Left out: `d_samplerRrV`, which nothing uses (cvc5-changes.md, "Code that
//! nothing reaches").

use std::cell::RefCell;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::node::Node;
use crate::expr::sygus_term_enumerator::SygusTermEnumeratorCallback;
use crate::options::{SygusEnumMode, SygusRewriterMode};
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::datatypes::sygus_datatype_utils::SygusSymBreakOkAttribute;
use crate::theory::inference_id::InferenceId;
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::sygus::enum_stream_substitution::EnumStreamConcrete;
use crate::theory::quantifiers::sygus::enum_val_generator::EnumValGenerator;
use crate::theory::quantifiers::sygus::example_eval_cache::ExampleEvalCache;
use crate::theory::quantifiers::sygus::sygus_enumerator::SygusEnumerator;
use crate::theory::quantifiers::sygus::sygus_enumerator_callback::SygusEnumeratorCallback_data;
use crate::theory::quantifiers::sygus::sygus_random_enumerator::SygusRandomEnumerator;
use crate::theory::quantifiers::sygus::sygus_stats::SygusStatistics;
use crate::theory::quantifiers::sygus::term_database_sygus::TermDbSygus;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::{Assert, DebugUnhandled, Kind};

/// A class for managing enumerated values. In particular, this class
/// is responsible for returning the next value for an enumerator. It
/// is generally the case that this is the value the enumerator has
/// in the current model, although it is possible that this class may
/// also generate values based on active generation, e.g. via the
/// fast enumerator.
pub struct EnumValueManager {
    base: EnvObj,
    /// The enumerator
    d_enum: Node,
    /// Reference to the quantifiers inference manager
    d_qim: Weak<QuantifiersInferenceManager>,
    /// Reference to the quantifiers term registry
    d_treg: Weak<TermRegistry>,
    /// reference to the statistics of parent
    d_stats: Rc<SygusStatistics>,
    /// term database sygus of d_qe
    d_tds: Rc<TermDbSygus>,
    /// The enumerator callback for this enumerator (if it exists)
    d_secd: RefCell<Option<Rc<dyn SygusTermEnumeratorCallback>>>,
    /// if the enumerator e is actively-generated, this stores the generator
    /// for it.
    d_evg: RefCell<Option<Rc<dyn EnumValGenerator>>>,
    /// Example evaluation cache utility, if this enumerator is a
    /// function-to-synthesize that has examples.
    d_eec: Option<Rc<ExampleEvalCache>>,
    /// the current abstract value of an actively-generated enumerator
    d_ev_curr_active_gen: RefCell<Node>,
    /// the current concrete value of an actively-generated enumerator,
    /// which we have not yet sent to the module that requested it
    d_evActiveGenWaiting: RefCell<Node>,
    /// the first value enumerated for an actively-generated enumerator
    d_evActiveGenFirstVal: RefCell<Node>,
}

impl EnumValueManager {
    pub fn new(
        env: &Rc<Env>,
        qim: &Weak<QuantifiersInferenceManager>,
        tr: &Weak<TermRegistry>,
        s: &Rc<SygusStatistics>,
        e: &Node,
        hasExamples: bool,
    ) -> Self {
        let d_tds = tr
            .get()
            .getTermDatabaseSygus()
            .expect("the sygus term database");
        let d_eec = if hasExamples {
            Some(Rc::new(ExampleEvalCache::new(&d_tds, e)))
        } else {
            None
        };
        EnumValueManager {
            base: EnvObj::new(env),
            d_enum: e.clone(),
            d_qim: qim.clone(),
            d_treg: tr.clone(),
            d_stats: Rc::clone(s),
            d_tds,
            d_secd: RefCell::new(None),
            d_evg: RefCell::new(None),
            d_eec,
            d_ev_curr_active_gen: RefCell::new(Node::null()),
            d_evActiveGenWaiting: RefCell::new(Node::null()),
            d_evActiveGenFirstVal: RefCell::new(Node::null()),
        }
    }

    /// Get model value for term n. If n has a value that was excluded by
    /// datatypes sygus symmetry breaking, this method returns null. It sets
    /// activeIncomplete to true if there is an actively-generated enumerator
    /// whose current value is null but it has not finished generating values.
    pub fn getEnumeratedValue(&self, activeIncomplete: &mut bool) -> Node {
        let e = &self.d_enum;
        let isEnum = self.d_tds.isEnumerator(e);

        if isEnum && !e.getAttribute(SygusSymBreakOkAttribute) {
            // if the current model value of e was not registered by the
            // datatypes sygus solver, or was excluded by symmetry breaking,
            // then it does not have a proper model value that we should
            // consider, thus we return null.
            return Node::null();
        }

        if !isEnum || self.d_tds.isPassiveEnumerator(e) {
            return self.getModelValue(e);
        }

        // management of actively generated enumerators goes here

        // initialize the enumerated value generator for e
        if self.d_evg.borrow().is_none() {
            let evg: Rc<dyn EnumValGenerator> = if self.d_tds.isVariableAgnosticEnumerator(e) {
                Rc::new(EnumStreamConcrete::new(&self.base.env(), &self.d_tds))
            } else {
                // Actively-generated enumerators are currently either
                // variable agnostic or basic. The auto mode always prefers
                // the optimized enumerator over the basic one.
                Assert!(self.d_tds.isBasicEnumerator(e));
                let (enumMode, rewriterMode, repairConst) = {
                    let opts = self.base.options();
                    let opts = opts.borrow();
                    (
                        opts.quantifiers().sygusEnumMode,
                        opts.datatypes().sygusRewriter,
                        opts.quantifiers().sygusRepairConst,
                    )
                };
                // eikon: --sygus-enum-fast-num-consts is expert, so its value
                // is its default.
                let numConsts: usize = 5;
                if enumMode == SygusEnumMode::RANDOM {
                    Rc::new(SygusRandomEnumerator::new(&self.base.env(), &self.d_tds))
                } else {
                    Assert!(enumMode == SygusEnumMode::FAST || enumMode == SygusEnumMode::AUTO);
                    // create the enumerator callback
                    if rewriterMode != SygusRewriterMode::NONE {
                        let secd: Rc<dyn SygusTermEnumeratorCallback> =
                            Rc::new(SygusEnumeratorCallback_data::new(
                                &self.base.env(),
                                Some(&self.d_tds),
                                Some(&self.d_stats),
                                self.d_eec.as_ref(),
                            ));
                        *self.d_secd.borrow_mut() = Some(secd);
                    }
                    // if sygus repair const is enabled, we enumerate terms
                    // with free variables as arguments to any-constant
                    // constructors.
                    SygusEnumerator::new(
                        &self.base.env(),
                        Some(&self.d_tds),
                        self.d_secd.borrow().as_ref(),
                        Some(&self.d_stats),
                        Some(false),
                        Some(repairConst),
                        Some(numConsts),
                    )
                }
            };
            evg.initialize(e);
            *self.d_evg.borrow_mut() = Some(evg);
            *self.d_ev_curr_active_gen.borrow_mut() = Node::null();
        }
        let evg = self.d_evg.borrow().clone().expect("the value generator");
        // if we have a waiting value, return it
        if !self.d_evActiveGenWaiting.borrow().isNull() {
            return self.d_evActiveGenWaiting.borrow().clone();
        }
        // Check if there is an (abstract) value absE we were actively
        // generating values based on.
        let mut absE = self.d_ev_curr_active_gen.borrow().clone();
        let mut firstTime = false;
        if absE.isNull() {
            // None currently exist. The next abstract value is the model
            // value for e.
            absE = self.getModelValue(e);
            *self.d_ev_curr_active_gen.borrow_mut() = absE.clone();
            evg.addValue(&absE);
            firstTime = true;
        }
        let mut inc = true;
        if !firstTime {
            inc = evg.increment();
        }
        let mut v = Node::null();
        if inc {
            v = evg.getCurrent();
        }
        if !inc {
            // No more concrete values generated from absE.
            let nm = self.base.nodeManager();
            *self.d_ev_curr_active_gen.borrow_mut() = Node::null();
            let mut exp: Vec<Node> = Vec::new();
            // If we are a basic enumerator, a single abstract value maps to
            // *all* concrete values of its type, thus we don't depend on the
            // current solution.
            if !self.d_tds.isBasicEnumerator(e) {
                // We must block e = absE
                self.d_tds
                    .getExplain()
                    .getExplanationForEquality(e, &absE, &mut exp, None);
                for x in exp.iter_mut() {
                    *x = x.negate();
                }
            }
            let g = self.d_tds.getActiveGuardForEnumerator(e);
            if !g.isNull() {
                if self.d_evActiveGenFirstVal.borrow().isNull() {
                    exp.push(g.negate());
                    *self.d_evActiveGenFirstVal.borrow_mut() = absE.clone();
                }
            } else {
                DebugUnhandled!();
            }
            let lem = if exp.len() == 1 {
                exp[0].clone()
            } else {
                nm.mkNode(Kind::OR, &exp)
            };
            self.d_qim.get().lemma(
                &lem,
                InferenceId::QUANTIFIERS_SYGUS_ACTIVE_GEN_EXCLUDE_CURRENT,
                None,
            );
        } else {
            // We are waiting to send e -> v to the module that requested it.
            if v.isNull() {
                *activeIncomplete = true;
            } else {
                *self.d_evActiveGenWaiting.borrow_mut() = v.clone();
            }
        }

        v
    }

    /// Notify that a synthesis candidate was tried, which clears the value
    /// of d_evActiveGenWaiting.
    pub fn notifyCandidate(&self, modelSuccess: bool) {
        *self.d_evActiveGenWaiting.borrow_mut() = Node::null();
        // clear evaluation
        if modelSuccess && let Some(eec) = &self.d_eec {
            eec.clearEvaluationAll();
        }
    }

    /// Get the example evaluation cache
    pub fn getExampleEvalCache(&self) -> Option<Rc<ExampleEvalCache>> {
        self.d_eec.clone()
    }

    /// Get model value for term n
    fn getModelValue(&self, n: &Node) -> Node {
        self.d_treg.get().getModel().getValue(n)
    }
}
