use std::cell::RefCell;
use std::rc::{Rc, Weak};

use eikon::options::prop_options::PreRegisterMode;
use eikon::prop::registrar::Registrar;
use eikon::prop::theory_preregistrar::TheoryPreregistrar;
use eikon::smt::env::Env;
use eikon::{Node, NodeManager};

#[derive(Default)]
struct TheoryRecorder {
    registered: RefCell<Vec<Node>>,
    preregistrar: RefCell<Weak<TheoryPreregistrar>>,
    pending: RefCell<Option<Node>>,
}

impl Registrar for TheoryRecorder {
    fn notifySatLiteral(&self, n: &Node) {
        self.registered.borrow_mut().push(n.clone());
        let pending = self.pending.borrow_mut().take();
        if let Some(node) = pending {
            self.preregistrar
                .borrow()
                .upgrade()
                .unwrap()
                .notifySatLiteral(&node);
        }
    }
}

#[test]
fn eager_preregistration_replays_the_undone_suffix_even_when_it_reenters() {
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    let sat = env.getContext();
    let user = env.getUserContext();
    let recorder = Rc::new(TheoryRecorder::default());
    let engine: Rc<dyn Registrar> = recorder.clone();
    let preregistrar = TheoryPreregistrar::new(&env, &engine);
    *recorder.preregistrar.borrow_mut() = Rc::downgrade(&preregistrar);
    let [a, b, c, d] =
        ["a", "b", "c", "d"].map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));

    preregistrar.notifySatLiteral(&a);
    sat.push();
    preregistrar.notifySatLiteral(&b);
    sat.push();
    preregistrar.notifySatLiteral(&c);
    assert_eq!(recorder.registered.take(), [a, b.clone(), c.clone()]);

    *recorder.pending.borrow_mut() = Some(d.clone());
    sat.pop();
    sat.pop();
    preregistrar.notifyBacktrack();
    assert_eq!(recorder.registered.take(), [c, d.clone(), b]);
    preregistrar.notifyBacktrack();
    assert!(recorder.registered.borrow().is_empty());

    user.push();
    sat.push();
    preregistrar.notifySatLiteral(&d);
    assert_eq!(recorder.registered.take(), [d]);
    sat.pop();
    user.pop();
    preregistrar.notifyBacktrack();
    assert!(recorder.registered.borrow().is_empty());
}

#[test]
fn lazy_preregistration_sends_the_atom_when_a_polarity_is_asserted() {
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    env.getOptions().borrow_mut().write_prop().preRegisterMode = PreRegisterMode::LAZY;
    let recorder = Rc::new(TheoryRecorder::default());
    let engine: Rc<dyn Registrar> = recorder.clone();
    let preregistrar = TheoryPreregistrar::new(&env, &engine);
    let p = NodeManager::mkDummySkolem("p", &nm.booleanType(), None);

    preregistrar.notifySatLiteral(&p);
    assert!(recorder.registered.borrow().is_empty());
    assert!(preregistrar.notifyAsserted(&p.notNode()));
    assert_eq!(recorder.registered.take(), [p]);
    preregistrar.notifyBacktrack();
    assert!(recorder.registered.borrow().is_empty());
}
