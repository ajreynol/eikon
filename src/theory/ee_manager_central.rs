//! Port of src/theory/ee_manager_central.{h,cpp}.
//!
//! In safe mode every theory that needs an equality engine can use the
//! central one. In particular, SetDefaults sets `arithEqSolver` in central
//! mode and the user cannot override it (`--arith-eq-solver` is expert).
//! Quantifiers therefore use the central engine as their master. We omit
//! the separate master and per-theory allocations, and the first pass over
//! the theories that decides whether to make them. We also omit the unused
//! `d_theoryNotify` table (docs/cvc5-changes.md, "Code that nothing reaches").
//!
//! The manager owns the central engine, its proof engine and its notification
//! objects. The engine points back to CentralNotifyClass and that class to
//! the manager with `Weak`s. The lists of listeners are filled once during
//! initializeTheories, before any theory registers terms. A `OnceCell` lets
//! callbacks re-enter the engine without holding a `RefCell` borrow.

use std::cell::OnceCell;
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::ostream::endl;
use crate::base::pointer::Pointer;
use crate::options::base_options::OutputTag;
use crate::options::theory_options::EqEngineMode;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::theory::ee_manager::{EeTheoryInfo, EqEngineManager, EqEngineManager_data};
use crate::theory::ee_setup_info::EeSetupInfo;
use crate::theory::inference_id::InferenceId;
use crate::theory::quantifiers::master_eq_notify::MasterNotifyClass;
use crate::theory::shared_solver::SharedSolver;
use crate::theory::theory_engine::TheoryEngine;
use crate::theory::theory_id::{
    THEORY_ARITH, THEORY_ARRAYS, THEORY_BUILTIN, THEORY_BV, THEORY_DATATYPES, THEORY_FIRST,
    THEORY_LAST, THEORY_QUANTIFIERS, THEORY_SETS, THEORY_STRINGS, THEORY_UF, TheoryId,
};
use crate::theory::uf::equality_engine::EqualityEngine;
use crate::theory::uf::equality_engine_notify::EqualityEngineNotify;
use crate::theory::uf::proof_equality_engine::ProofEqEngine;
use crate::{Assert, Options, TNode, Unreachable, stream};

/// The central equality engine manager. TheoryEngine queries getEeTheoryInfo
/// to install the engine in each theory during finishInit.
pub struct EqEngineManagerCentral {
    base: EqEngineManager_data,
    d_masterEENotify: OnceCell<Rc<dyn EqualityEngineNotify>>,
    d_centralEENotify: Rc<CentralNotifyClass>,
    d_centralEqualityEngine: Rc<EqualityEngine>,
    d_centralPfee: Option<Rc<ProofEqEngine>>,
}

impl EqEngineManagerCentral {
    pub fn new(env: &Rc<Env>, te: &Rc<TheoryEngine>, shs: &Rc<dyn SharedSolver>) -> Rc<Self> {
        Rc::new_cyclic(|this| {
            let base = EqEngineManager_data::new(env, te, shs);
            let d_centralEENotify = Rc::new(CentralNotifyClass::new(this));
            let notify: Rc<dyn EqualityEngineNotify> = d_centralEENotify.clone();
            let d_centralEqualityEngine = EqualityEngine::new(
                env,
                &base.base.context(),
                "central::ee",
                Some(&notify),
                true,
                true,
            );
            let d_centralPfee = env.isTheoryProofProducing().then(|| {
                let pfee = Rc::new(ProofEqEngine::new(env, &d_centralEqualityEngine));
                d_centralEqualityEngine.setProofEqualityEngine(Some(&pfee));
                pfee
            });
            Self {
                base,
                d_masterEENotify: OnceCell::new(),
                d_centralEENotify,
                d_centralEqualityEngine,
                d_centralPfee,
            }
        })
    }
}

impl EqEngineManager for EqEngineManagerCentral {
    fn EqEngineManager_data(&self) -> &EqEngineManager_data {
        &self.base
    }

    fn initializeTheories(&self) {
        let sharedSolver = self.base.sharedSolver();
        if !sharedSolver.needsEqualityEngine(&mut EeSetupInfo::default()) {
            Unreachable!("Expected shared solver to use equality engine");
        }
        sharedSolver.setEqualityEngine(&self.d_centralEqualityEngine);

        let te = self.base.te();
        let linfo = self.base.base.logicInfo();
        let mut listeners = NotifyLists::default();
        if linfo.isQuantified() {
            // Notify the quantifiers engine of new classes before the theories.
            let qe = te.getQuantifiersEngine().expect("a quantifiers engine");
            let master = self
                .d_masterEENotify
                .get_or_init(|| Rc::new(MasterNotifyClass::new(&Rc::downgrade(&qe))));
            listeners.d_newClassNotify.push(Rc::downgrade(master));
        }

        let mut einfo = BTreeMap::<TheoryId, EeTheoryInfo>::new();
        for theoryId in THEORY_FIRST.0..THEORY_LAST.0 {
            let theoryId = TheoryId(theoryId);
            let eet = einfo.entry(theoryId).or_default();
            let Some(t) = te.theoryOf_id(theoryId) else {
                continue;
            };
            let mut esi = EeSetupInfo::default();
            if !t.needsEqualityEngine(&mut esi) {
                continue;
            }
            if esi.d_useMaster {
                Assert!(theoryId == THEORY_QUANTIFIERS);
                if linfo.isQuantified() {
                    eet.d_usedEe = Some(Rc::downgrade(&self.d_centralEqualityEngine));
                }
                continue;
            }
            Assert!(Self::usesCentralEqualityEngine(
                &self.base.base.options().borrow(),
                theoryId
            ));
            eet.d_usedEe = Some(Rc::downgrade(&self.d_centralEqualityEngine));
            if !linfo.isTheoryEnabled(theoryId) {
                continue;
            }
            // Each theory requests just the notifications it needs.
            let notify = || Rc::downgrade(esi.d_notify.as_ref().expect("a theory listener"));
            if esi.needsNotifyNewClass() {
                listeners.d_newClassNotify.push(notify());
            }
            if esi.needsNotifyMerge() {
                listeners.d_mergeNotify.push(notify());
            }
            if esi.needsNotifyDisequal() {
                listeners.d_disequalNotify.push(notify());
            }
        }
        self.base.d_einfo.replace(einfo);
        self.d_centralEENotify
            .d_listeners
            .set(listeners)
            .expect("central equality engine initialized twice");
    }
}

impl EqEngineManagerCentral {
    pub fn usesCentralEqualityEngine(opts: &Options, id: TheoryId) -> bool {
        Assert!(opts.theory().eeMode == EqEngineMode::CENTRAL);
        if id == THEORY_ARITH {
            return opts.arith().arithEqSolver;
        }
        matches!(
            id,
            THEORY_BUILTIN
                | THEORY_UF
                | THEORY_DATATYPES
                | THEORY_SETS
                | THEORY_STRINGS
                | THEORY_ARRAYS
                | THEORY_BV
        )
    }
}

/// Dispatch notifications from the central equality engine to the theories.
struct CentralNotifyClass {
    d_eemc: Weak<EqEngineManagerCentral>,
    d_listeners: OnceCell<NotifyLists>,
}

#[derive(Debug, Default)]
struct NotifyLists {
    d_newClassNotify: Vec<Weak<dyn EqualityEngineNotify>>,
    d_mergeNotify: Vec<Weak<dyn EqualityEngineNotify>>,
    d_disequalNotify: Vec<Weak<dyn EqualityEngineNotify>>,
}

impl CentralNotifyClass {
    fn new(eemc: &Weak<EqEngineManagerCentral>) -> Self {
        Self {
            d_eemc: eemc.clone(),
            d_listeners: OnceCell::new(),
        }
    }

    fn listeners(&self) -> &NotifyLists {
        self.d_listeners
            .get()
            .expect("central equality engine initialized")
    }
}

impl EqualityEngineNotify for CentralNotifyClass {
    fn eqNotifyTriggerPredicate(&self, predicate: &TNode, value: bool) -> bool {
        self.d_eemc.get().eqNotifyTriggerPredicate(predicate, value)
    }

    fn eqNotifyTriggerTermEquality(
        &self,
        tag: TheoryId,
        t1: &TNode,
        t2: &TNode,
        value: bool,
    ) -> bool {
        self.d_eemc
            .get()
            .eqNotifyTriggerTermEquality(tag, t1, t2, value)
    }

    fn eqNotifyConstantTermMerge(&self, t1: &TNode, t2: &TNode) {
        self.d_eemc.get().eqNotifyConstantTermMerge(t1, t2);
    }

    fn eqNotifyNewClass(&self, t: &TNode) {
        let eemc = self.d_eemc.get();
        let env = &eemc.base.base;
        if env.isOutputOn(OutputTag::THEORY_EVENTS_EE) {
            let out = env.output(OutputTag::THEORY_EVENTS_EE);
            let out = &mut *out.borrow_mut();
            stream!(
                out,
                "(ee-new-class ",
                env.context().getLevel(),
                " ",
                t,
                ")",
                endl
            );
        }
        // notify all theories that have new equivalence class notifications
        for notify in &self.listeners().d_newClassNotify {
            notify.get().eqNotifyNewClass(t);
        }
    }

    fn eqNotifyMerge(&self, t1: &TNode, t2: &TNode) {
        let eemc = self.d_eemc.get();
        let env = &eemc.base.base;
        if env.isOutputOn(OutputTag::THEORY_EVENTS_EE) {
            let out = env.output(OutputTag::THEORY_EVENTS_EE);
            let out = &mut *out.borrow_mut();
            stream!(
                out,
                "(ee-merge ",
                env.context().getLevel(),
                " ",
                t1,
                " ",
                t2,
                ")",
                endl
            );
        }
        // notify all theories that have merge notifications
        for notify in &self.listeners().d_mergeNotify {
            notify.get().eqNotifyMerge(t1, t2);
        }
    }

    fn eqNotifyDisequal(&self, t1: &TNode, t2: &TNode, reason: &TNode) {
        let eemc = self.d_eemc.get();
        let env = &eemc.base.base;
        if env.isOutputOn(OutputTag::THEORY_EVENTS_EE) {
            let out = env.output(OutputTag::THEORY_EVENTS_EE);
            let out = &mut *out.borrow_mut();
            stream!(
                out,
                "(ee-diseq ",
                env.context().getLevel(),
                " ",
                t1,
                " ",
                t2,
                " ",
                reason,
                ")",
                endl
            );
        }
        // notify all theories that have disequal notifications
        for notify in &self.listeners().d_disequalNotify {
            notify.get().eqNotifyDisequal(t1, t2, reason);
        }
    }
}

impl EqEngineManagerCentral {
    fn eqNotifyTriggerPredicate(&self, predicate: &TNode, value: bool) -> bool {
        self.base.sharedSolver().propagateLit(predicate, value)
    }

    fn eqNotifyTriggerTermEquality(
        &self,
        tag: TheoryId,
        a: &TNode,
        b: &TNode,
        value: bool,
    ) -> bool {
        let sharedSolver = self.base.sharedSolver();
        if !sharedSolver.propagateLit(&a.eqNode(b), value) {
            return false;
        }
        // No need to propagate shared term equalities to the UF theory.
        if tag == THEORY_UF {
            return true;
        }
        sharedSolver.propagateSharedEquality(tag, a, b, value)
    }

    fn eqNotifyConstantTermMerge(&self, t1: &TNode, t2: &TNode) {
        let lit = t1.eqNode(t2);
        let conflict = if let Some(pfee) = &self.d_centralPfee {
            pfee.assertConflict(&lit)
        } else {
            let conf = self.d_centralEqualityEngine.mkExplainLit(&lit);
            TrustNode::mkTrustConflict(&conf, None)
        };
        self.base
            .sharedSolver()
            .sendConflict(&conflict, InferenceId::EQ_CONSTANT_MERGE);
    }
}
