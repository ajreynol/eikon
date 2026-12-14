use std::cell::RefCell;
use std::rc::Rc;

use eikon::options::decision_options::DecisionMode;
use eikon::options::prop_options::PreRegisterMode;
use eikon::prop::registrar::Registrar;
use eikon::prop::theory_preregistrar::TheoryPreregistrar;
use eikon::{Node, NodeManager};

use super::theory_proxy::{Fixture, TheoryEvent};

/// The terms the theories preregistered since the last call.
fn registered(fixture: &Fixture) -> Vec<Node> {
    fixture
        .recorder
        .events
        .take()
        .into_iter()
        .filter_map(|event| match event {
            TheoryEvent::Register(n) => Some(n),
            _ => None,
        })
        .collect()
}

#[test]
fn eager_preregistration_replays_the_undone_suffix_even_when_it_reenters() {
    let nm = NodeManager::new();
    let fixture = Fixture::new(&nm, DecisionMode::INTERNAL, PreRegisterMode::EAGER);
    let env = &fixture.env;
    let sat = env.getContext();
    let user = env.getUserContext();
    let preregistrar = TheoryPreregistrar::new(env, &fixture.engine);
    // While a term is preregistered, the theory may make another literal.
    let pending: Rc<RefCell<Option<Node>>> = Rc::default();
    {
        let pending = pending.clone();
        let preregistrar = Rc::downgrade(&preregistrar);
        fixture
            .recorder
            .registerHook
            .replace(Some(Box::new(move |_| {
                let node = pending.borrow_mut().take();
                if let Some(node) = node {
                    preregistrar.upgrade().unwrap().notifySatLiteral(&node);
                }
            })));
    }
    fixture.recorder.events.take();
    let [a, b, c, d] =
        ["a", "b", "c", "d"].map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));

    preregistrar.notifySatLiteral(&a);
    sat.push();
    preregistrar.notifySatLiteral(&b);
    sat.push();
    preregistrar.notifySatLiteral(&c);
    assert_eq!(registered(&fixture), [a, b.clone(), c.clone()]);

    *pending.borrow_mut() = Some(d.clone());
    sat.pop();
    sat.pop();
    preregistrar.notifyBacktrack();
    assert_eq!(registered(&fixture), [c, d.clone(), b]);
    preregistrar.notifyBacktrack();
    assert!(registered(&fixture).is_empty());

    // d is preregistered at level 0 by now, which the engine remembers, so
    // the user scope registers a new literal.
    let e = NodeManager::mkDummySkolem("e", &nm.booleanType(), None);
    user.push();
    sat.push();
    preregistrar.notifySatLiteral(&d);
    preregistrar.notifySatLiteral(&e);
    assert_eq!(registered(&fixture), [e]);
    sat.pop();
    user.pop();
    preregistrar.notifyBacktrack();
    assert!(registered(&fixture).is_empty());
}

#[test]
fn lazy_preregistration_sends_the_atom_when_a_polarity_is_asserted() {
    let nm = NodeManager::new();
    let fixture = Fixture::new(&nm, DecisionMode::INTERNAL, PreRegisterMode::LAZY);
    let preregistrar = TheoryPreregistrar::new(&fixture.env, &fixture.engine);
    fixture.recorder.events.take();
    let p = NodeManager::mkDummySkolem("p", &nm.booleanType(), None);

    preregistrar.notifySatLiteral(&p);
    assert!(registered(&fixture).is_empty());
    assert!(preregistrar.notifyAsserted(&p.notNode()));
    assert_eq!(registered(&fixture), [p]);
    preregistrar.notifyBacktrack();
    assert!(registered(&fixture).is_empty());
}
