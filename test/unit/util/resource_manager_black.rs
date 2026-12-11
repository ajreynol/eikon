//! Tests of the resource manager, which are eikon's: cvc5's
//! resource_manager_white.cpp only tests `getRemainingTime`, which is not
//! ported (src/util/resource_manager.rs).

use std::cell::{Cell, RefCell};
use std::rc::{Rc, Weak};
use std::thread::sleep;
use std::time::Duration;

use eikon::base::listener::Listener;
use eikon::options::options::Options;
use eikon::theory::inference_id::InferenceId;
use eikon::util::resource_manager::{Resource, ResourceManager};
use eikon::util::statistics_registry::StatisticsRegistry;

#[derive(Default)]
struct Counter(Cell<usize>);

impl Listener for Counter {
    fn notify(&self) {
        self.0.set(self.0.get() + 1);
    }
}

struct Case {
    options: Rc<RefCell<Options>>,
    registry: StatisticsRegistry,
    manager: Rc<ResourceManager>,
    counter: Rc<Counter>,
}

fn case() -> Case {
    let options: Rc<RefCell<Options>> = Rc::default();
    let registry = StatisticsRegistry::new(Some(true), Some(false), Some(false));
    let manager = Rc::new(ResourceManager::new(&registry, &options));
    let counter = Rc::new(Counter::default());
    let listener: Weak<dyn Listener> = Rc::downgrade(&(Rc::clone(&counter) as Rc<dyn Listener>));
    manager.registerListener(listener);
    Case {
        options,
        registry,
        manager,
        counter,
    }
}

#[test]
fn unlimited() {
    let c = case();
    c.manager.beginCall();
    for _ in 0..1000 {
        c.manager.spendResource(Resource::RewriteStep);
    }
    c.manager.spendResource_id(InferenceId::STRINGS_LEN_SPLIT);
    assert!(!c.manager.limitOn());
    assert!(!c.manager.out());
    assert_eq!(c.counter.0.get(), 0);
    assert_eq!(c.manager.getResource(Resource::RewriteStep), 1000);
    assert_eq!(c.manager.getResource(Resource::CnfStep), 0);
    drop(c.manager);
    assert_eq!(
        c.registry.to_string(),
        "resource::resourceUnitsUsed = 1001\nresource::spendResourceCalls = 1001\n\
         resource::steps::inference-id = { STRINGS_LEN_SPLIT: 1 }\n\
         resource::steps::resource = { RewriteStep: 1000 }\n"
    );
}

/// `--rlimit` is spent across calls, `--rlimit-per` by each of them.
#[test]
fn limits() {
    let c = case();
    c.options.borrow_mut().write_base().perCallResourceLimit = 3;
    c.options.borrow_mut().write_base().cumulativeResourceLimit = 5;
    assert!(c.manager.limitOn());
    c.manager.beginCall();
    let spend = || c.manager.spendResource(Resource::CnfStep);
    spend();
    spend();
    assert!(!c.manager.outOfResources());
    spend();
    assert!(c.manager.outOfResources());
    assert_eq!(c.counter.0.get(), 1);
    // the next call has its own budget
    c.manager.refresh();
    c.manager.beginCall();
    assert!(!c.manager.out());
    spend();
    assert_eq!(c.counter.0.get(), 1);
    // until the cumulative one is used up
    spend();
    assert_eq!(c.counter.0.get(), 2);
    c.manager.refresh();
    assert!(c.manager.outOfResources());
    // which nothing reports when the manager is disabled
    c.manager.setEnabled(false);
    assert!(!c.manager.out());
    spend();
    assert_eq!(c.counter.0.get(), 2);
    assert_eq!(c.manager.getResource(Resource::CnfStep), 6);
}

#[test]
fn time() {
    let c = case();
    c.options.borrow_mut().write_base().perCallMillisecondLimit = 10;
    assert!(c.manager.limitOn());
    // no call has begun
    sleep(Duration::from_millis(15));
    assert!(!c.manager.outOfTime());
    c.manager.beginCall();
    sleep(Duration::from_millis(15));
    assert!(c.manager.outOfTime());
    c.manager.spendResource(Resource::RestartStep);
    assert_eq!(c.counter.0.get(), 1);
    c.manager.refresh();
    assert!(!c.manager.outOfTime());
}

/// The terminator is asked at the first check of a call and then at every
/// hundredth, until it says yes, which holds until the call ends.
#[test]
fn terminator() {
    let c = case();
    let polls = Rc::new(Cell::new(0));
    let stop = Rc::new(Cell::new(false));
    let (p, s) = (Rc::clone(&polls), Rc::clone(&stop));
    c.manager.setTerminator(Some(Rc::new(move || {
        p.set(p.get() + 1);
        s.get()
    })));
    assert!(!c.manager.terminationRequested());
    assert_eq!(polls.get(), 0);
    c.manager.beginCall();
    for _ in 0..100 {
        assert!(!c.manager.terminationRequested());
    }
    assert_eq!(polls.get(), 1);
    stop.set(true);
    assert!(c.manager.terminationRequested());
    assert_eq!(polls.get(), 2);
    stop.set(false);
    assert!(c.manager.terminationRequested());
    assert_eq!(polls.get(), 2);
    c.manager.refresh();
    assert!(!c.manager.terminationRequested());
    // disconnected
    c.manager.setTerminator(None);
    c.manager.beginCall();
    assert!(!c.manager.terminationRequested());
    assert_eq!(polls.get(), 2);
}

/// A subsolver stops when its parent is asked to.
#[test]
fn parent() {
    let (parent, child) = (case(), case());
    child
        .manager
        .setParent(Some(Rc::downgrade(&parent.manager)));
    parent.manager.setTerminator(Some(Rc::new(|| true)));
    child.manager.beginCall();
    assert!(!child.manager.out());
    parent.manager.beginCall();
    assert!(child.manager.out());
    // remembered during the child's call, also without the parent
    drop(parent);
    assert!(child.manager.out());
    child.manager.refresh();
    child.manager.beginCall();
    assert!(!child.manager.out());
}

/// A listener that is gone is not notified.
#[test]
fn listeners() {
    let mut c = case();
    c.options.borrow_mut().write_base().cumulativeResourceLimit = 1;
    c.manager.spendResource(Resource::DecisionStep);
    assert_eq!(c.counter.0.get(), 1);
    c.counter = Rc::default();
    c.manager.spendResource(Resource::DecisionStep);
    assert_eq!(c.counter.0.get(), 0);
}
