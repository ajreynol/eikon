use eikon::context::context::Context;
use eikon::decision::assertion_list::AssertionList;
use eikon::decision::justify_stack::JustifyStack;
use eikon::prop::sat_solver_types::{SAT_VALUE_FALSE, SAT_VALUE_TRUE};
use eikon::{NodeManager, TNode};

#[test]
fn assertion_list_restores_the_sat_cursor_and_the_user_assertions() {
    let nm = NodeManager::new();
    let user = Context::new();
    let sat = Context::new();
    let list = AssertionList::new(&user, &sat);
    let [p, q, r] =
        ["p", "q", "r"].map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    list.addAssertion(&p);
    list.addAssertion(&q);

    sat.push();
    assert_eq!(list.getNextAssertion(), p);
    user.push();
    list.addAssertion(&r);
    sat.push();
    assert_eq!(list.getNextAssertion(), q);
    assert_eq!(list.getNextAssertion(), r);
    assert!(list.getNextAssertion().isNull());

    sat.pop();
    user.pop();
    assert_eq!(list.size(), 2);
    assert_eq!(list.getNextAssertion(), q);
    assert!(list.getNextAssertion().isNull());
    sat.pop();
    assert_eq!(list.getNextAssertion(), p);
    list.presolve();
    assert_eq!(list.getNextAssertion(), p);
}

#[test]
fn justify_stack_restores_reused_frames_and_child_cursors() {
    let nm = NodeManager::new();
    let sat = Context::new();
    let stack = JustifyStack::new(&sat);
    let [p, q, r] =
        ["p", "q", "r"].map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    assert!(!stack.hasCurrentAssertion());
    stack.reset(&p);
    assert_eq!(stack.getCurrent().unwrap().getNextChildIndex(), 0);

    sat.push();
    let root = stack.getCurrent().unwrap();
    assert_eq!(root.getNextChildIndex(), 1);
    root.revertChildIndex();
    assert_eq!(root.getNextChildIndex(), 1);
    stack.pushToStack(&q, SAT_VALUE_FALSE);
    assert_eq!(stack.size(), 2);
    assert_eq!(
        stack.getCurrent().unwrap().getNode(),
        (TNode::from(&q), SAT_VALUE_FALSE)
    );
    stack.popStack();
    stack.reset(&r);
    assert_eq!(stack.getCurrentAssertion(), r);
    assert_eq!(stack.getCurrent().unwrap().getNextChildIndex(), 0);

    sat.pop();
    assert_eq!(stack.getCurrentAssertion(), p);
    assert_eq!(stack.size(), 1);
    let root = stack.getCurrent().unwrap();
    assert_eq!(root.getNode(), (TNode::from(&p), SAT_VALUE_TRUE));
    assert_eq!(root.getNextChildIndex(), 1);
    stack.clear();
    assert!(!stack.hasCurrentAssertion());
    assert!(stack.getCurrent().is_none());
}
