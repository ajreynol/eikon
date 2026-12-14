//! Port of src/prop/theory_preregistrar.{h,cpp}. The theory engine's
//! preregistration entry point uses the existing `Registrar` trait. The hooks
//! that nothing overrides or calls are left out (docs/cvc5-changes.md, "Code
//! that nothing reaches").

use std::cell::RefCell;
use std::rc::{Rc, Weak};

use crate::context::context::ContextNotifyObj;
use crate::options::prop_options::PreRegisterMode;
use crate::prop::registrar::Registrar;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::{Kind, Node, TNode};

pub struct TheoryPreregistrar {
    base: EnvObj,
    d_theoryEngine: Weak<dyn Registrar>,
    d_sat_literals: RefCell<Vec<(Node, u32)>>,
}

impl TheoryPreregistrar {
    pub fn new(env: &Rc<Env>, theoryEngine: &Rc<dyn Registrar>) -> Rc<Self> {
        let preregistrar = Rc::new(Self {
            base: EnvObj::new(env),
            d_theoryEngine: Rc::downgrade(theoryEngine),
            d_sat_literals: RefCell::default(),
        });
        let notify: Rc<dyn ContextNotifyObj> = preregistrar.clone();
        env.getUserContext()
            .addNotifyObjPost(Rc::downgrade(&notify));
        preregistrar
    }

    /// Replay registrations undone by SAT backtracking in newest-first order.
    pub fn notifyBacktrack(&self) {
        let level = self.base.context().getLevel();
        let count = self.d_sat_literals.borrow().len();
        for i in (0..count).rev() {
            let node = {
                let mut lits = self.d_sat_literals.borrow_mut();
                let Some((node, registeredLevel)) = lits.get_mut(i) else {
                    break;
                };
                if *registeredLevel <= level {
                    break;
                }
                *registeredLevel = level;
                node.clone()
            };
            // Preregistration can allocate more literals at this SAT level.
            self.theoryEngine().notifySatLiteral(&node);
        }
    }

    /// Lazy preregistration sends the atom when a polarity is asserted.
    pub fn notifyAsserted(&self, n: &TNode) -> bool {
        if !self.isEager() {
            let atom = if n.getKind() == Kind::NOT { &n[0] } else { n };
            self.theoryEngine().notifySatLiteral(&Node::from(atom));
        }
        true
    }

    fn isEager(&self) -> bool {
        self.base.options().borrow().prop().preRegisterMode == PreRegisterMode::EAGER
    }

    fn theoryEngine(&self) -> Rc<dyn Registrar> {
        self.d_theoryEngine
            .upgrade()
            .expect("the theory engine must outlive its preregistrar")
    }
}

impl Registrar for TheoryPreregistrar {
    fn notifySatLiteral(&self, n: &Node) {
        if self.isEager() {
            self.theoryEngine().notifySatLiteral(n);
            let level = self.base.context().getLevel();
            self.d_sat_literals.borrow_mut().push((n.clone(), level));
        }
    }
}

impl ContextNotifyObj for TheoryPreregistrar {
    fn contextNotifyPop(&self) {
        self.d_sat_literals.borrow_mut().clear();
    }
}
