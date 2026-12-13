//! Partial port of src/prop/theory_proxy.{h,cpp}. Connects the CNF registrar,
//! decision engine and skolem definitions. Theory checks await their port.

use std::cell::OnceCell;
use std::rc::{Rc, Weak};

use crate::decision::decision_engine::{DecisionEngine, DecisionEngineEmpty};
use crate::decision::justification_strategy::JustificationStrategy;
use crate::options::decision_options::DecisionMode;
use crate::prop::cnf_stream::CnfStream;
use crate::prop::registrar::Registrar;
use crate::prop::sat_solver::SatSolver;
use crate::prop::skolem_def_manager::SkolemDefManager;
use crate::prop::theory_preregistrar::TheoryPreregistrar;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::util::hash::{HashMap, HashSet};
use crate::{Assert, Node, TNode};

pub struct TheoryProxy {
    base: EnvObj,
    d_decisionEngine: OnceCell<Rc<dyn DecisionEngine>>,
    d_skdm: Weak<SkolemDefManager>,
    d_prr: Rc<TheoryPreregistrar>,
}

impl TheoryProxy {
    pub fn new(
        env: &Rc<Env>,
        theoryEngine: &Rc<dyn Registrar>,
        skdm: &Rc<SkolemDefManager>,
    ) -> Rc<Self> {
        Rc::new(Self {
            base: EnvObj::new(env),
            d_decisionEngine: OnceCell::new(),
            d_skdm: Rc::downgrade(skdm),
            d_prr: TheoryPreregistrar::new(env, theoryEngine),
        })
    }

    pub fn finishInit(&self, ss: &Rc<dyn SatSolver>, cs: &Rc<CnfStream>) {
        let env = self.base.env();
        let mode = env.getOptions().borrow().decision().decisionMode;
        let engine: Rc<dyn DecisionEngine> = match mode {
            DecisionMode::INTERNAL => Rc::new(DecisionEngineEmpty::new(&env)),
            DecisionMode::JUSTIFICATION | DecisionMode::STOPONLY => {
                Rc::new(JustificationStrategy::new(&env, ss, cs))
            }
        };
        assert!(self.d_decisionEngine.set(engine).is_ok());
    }

    /// Notify the proxy before clausification can trigger preregistration lemmas.
    pub fn notifyInputFormulas(&self, assertions: &[Node], skolemMap: &HashMap<usize, Node>) {
        for (i, assertion) in assertions.iter().enumerate() {
            let skolem = skolemMap.get(&i).filter(|s| !s.isNull()).map(|s| &**s);
            if let Some(skolem) = skolem {
                self.notifySkolemDefinition(assertion, skolem);
            }
            self.notifyAssertion(assertion, skolem, false);
        }
    }

    pub fn notifySkolemDefinition(&self, assertion: &Node, skolem: &TNode) {
        Assert!(!skolem.isNull());
        self.skolemDefManager()
            .notifySkolemDefinition(skolem, assertion);
    }

    pub fn notifyAssertion(&self, assertion: &TNode, skolem: Option<&TNode>, local: bool) {
        if assertion.isConst() {
            return;
        }
        let lemma = std::slice::from_ref(assertion);
        if local {
            self.getDecisionEngine().addLocalAssertions(lemma);
        } else if skolem.is_none() {
            // Safe mode uses jh-skolem-rlv=assert. Its decision strategies
            // consider a definition only after the skolem becomes active.
            self.getDecisionEngine().addAssertions(lemma);
        }
    }

    pub fn getSkolems(&self, node: &TNode, skAsserts: &mut Vec<Node>, sks: &mut Vec<Node>) {
        let skdm = self.skolemDefManager();
        let mut skolems = HashSet::default();
        skdm.getSkolems(node, &mut skolems, false);
        for skolem in skolems {
            skAsserts.push(Node::from(&skdm.getDefinitionForSkolem(&skolem)));
            sks.push(skolem);
        }
    }

    pub fn notifyBacktrack(&self) {
        self.d_prr.notifyBacktrack();
    }

    pub fn getDecisionEngine(&self) -> &Rc<dyn DecisionEngine> {
        self.d_decisionEngine
            .get()
            .expect("TheoryProxy::finishInit must set the decision engine")
    }

    fn skolemDefManager(&self) -> Rc<SkolemDefManager> {
        self.d_skdm
            .upgrade()
            .expect("the skolem definition manager must outlive the theory proxy")
    }
}

impl Registrar for TheoryProxy {
    fn notifySatLiteral(&self, n: &Node) {
        self.d_prr.notifySatLiteral(n);
    }
}
