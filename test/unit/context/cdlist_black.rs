//! Port of test/unit/context/cdlist_black.cpp.
//!
//! eikon: `TestObject` holds an `Rc<Cell<bool>>` where cvc5's holds a
//! `bool*`, and `CDList<std::unique_ptr<int32_t>>` is a `CDList<Box<i32>>`.

use std::cell::Cell;
use std::rc::Rc;

use eikon::context::cdlist::{CDList, CleanUp};

use crate::test_context::TestContext;

#[derive(Clone)]
struct TestObject {
    // Test support for elements without default constructor
    d_cleanupCalled: Rc<Cell<bool>>,
}

impl TestObject {
    fn new(cleanupCalled: &Rc<Cell<bool>>) -> TestObject {
        TestObject {
            d_cleanupCalled: cleanupCalled.clone(),
        }
    }
}

#[derive(Default)]
struct TestCleanup;

impl CleanUp<TestObject> for TestCleanup {
    fn call(&self, o: &mut TestObject) {
        o.d_cleanupCalled.set(true);
    }
}

fn list_test(t: &TestContext, n: i32) {
    list_test_destructor(t, n, true);
    list_test_destructor(t, n, false);
}

fn list_test_destructor(t: &TestContext, n: i32, callDestructor: bool) {
    let list: CDList<i32> = CDList::new(t.context(), Some(callDestructor), None);

    assert!(list.empty());
    for i in 0..n {
        assert_eq!(list.size(), i as usize);
        list.push_back(&i);
        assert!(!list.empty());
        assert_eq!(*list.back(), i);
        for (i2, j) in list.begin().enumerate() {
            assert_eq!(*j, i2 as i32);
        }
    }
    assert_eq!(list.size(), n as usize);

    for i in 0..n {
        assert_eq!(*list.index(i as usize), i);
    }
}

#[test]
fn CDList10() {
    list_test(&TestContext::SetUp(), 10);
}

#[test]
fn CDList15() {
    list_test(&TestContext::SetUp(), 15);
}

#[test]
fn CDList20() {
    list_test(&TestContext::SetUp(), 20);
}

#[test]
fn CDList35() {
    list_test(&TestContext::SetUp(), 35);
}

#[test]
fn CDList50() {
    list_test(&TestContext::SetUp(), 50);
}

#[test]
fn CDList99() {
    list_test(&TestContext::SetUp(), 99);
}

#[test]
fn destructor_called() {
    let t = TestContext::SetUp();
    let d_context = t.context();
    let shouldRemainFalse = Rc::new(Cell::new(false));
    let shouldFlipToTrue = Rc::new(Cell::new(false));
    let alsoFlipToTrue = Rc::new(Cell::new(false));
    let shouldAlsoRemainFalse = Rc::new(Cell::new(false));
    let aThirdFalse = Rc::new(Cell::new(false));

    let listT: CDList<TestObject, TestCleanup> =
        CDList::new(d_context, Some(true), Some(TestCleanup));
    let listF: CDList<TestObject, TestCleanup> =
        CDList::new(d_context, Some(false), Some(TestCleanup));

    let shouldRemainFalseDSO = TestObject::new(&shouldRemainFalse);
    let shouldFlipToTrueDSO = TestObject::new(&shouldFlipToTrue);
    let alsoFlipToTrueDSO = TestObject::new(&alsoFlipToTrue);
    let shouldAlsoRemainFalseDSO = TestObject::new(&shouldAlsoRemainFalse);
    let aThirdFalseDSO = TestObject::new(&aThirdFalse);

    listT.push_back(&shouldAlsoRemainFalseDSO);
    listF.push_back(&shouldAlsoRemainFalseDSO);

    d_context.push();

    listT.push_back(&shouldFlipToTrueDSO);
    listT.push_back(&alsoFlipToTrueDSO);

    listF.push_back(&shouldRemainFalseDSO);
    listF.push_back(&shouldAlsoRemainFalseDSO);
    listF.push_back(&aThirdFalseDSO);

    assert!(!shouldRemainFalse.get());
    assert!(!shouldFlipToTrue.get());
    assert!(!alsoFlipToTrue.get());
    assert!(!shouldAlsoRemainFalse.get());
    assert!(!aThirdFalse.get());

    d_context.pop();

    assert!(!shouldRemainFalse.get());
    assert!(shouldFlipToTrue.get());
    assert!(alsoFlipToTrue.get());
    assert!(!shouldAlsoRemainFalse.get());
    assert!(!aThirdFalse.get());
}

#[test]
fn empty_iterator() {
    let t = TestContext::SetUp();
    let list: CDList<i32> = CDList::new(t.context(), None, None);
    assert!(list.begin().next().is_none());
}

#[test]
fn pop_below_level_created() {
    let t = TestContext::SetUp();
    let d_context = t.context();
    d_context.push();
    let list: CDList<i32> = CDList::new(d_context, None, None);
    d_context.popto(0);
    list.push_back(&42);
}

#[test]
fn emplace_back() {
    let t = TestContext::SetUp();
    let d_context = t.context();
    let n: i32 = 10;
    let start: i32 = 42;
    let list: CDList<Box<i32>> = CDList::new(d_context, None, None);

    for i in 0..n {
        list.emplace_back(Box::new(start + i));
    }
    for i in 0..n {
        assert_eq!(**list.index(i as usize), start + i);
    }
    assert_eq!(list.size(), n as usize);

    d_context.push();
    for i in 0..n {
        list.emplace_back(Box::new(start + n + i));
    }
    for i in 0..n * 2 {
        assert_eq!(**list.index(i as usize), start + i);
    }
    assert_eq!(list.size(), (n * 2) as usize);
    d_context.pop();

    for i in 0..n {
        assert_eq!(**list.index(i as usize), start + i);
    }
    assert_eq!(list.size(), n as usize);
}
