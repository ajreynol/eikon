//! Port of test/unit/context/context_black.cpp.
//!
//! eikon: `MyContextObj` keeps its notify object as an `Rc`, where cvc5's
//! keeps a reference, and the objects are made in `Rc`s, as
//! src/context/context.rs requires. The copy that `MyContextObj::save`
//! makes needs no members (its restore reads none), so it keeps none.

use std::cell::Cell;
use std::rc::{Rc, Weak};

use eikon::context::cdo::CDO;
use eikon::context::context::{
    Context, ContextNotifyObj, ContextNotifyObj_data, ContextObj, ContextObj_data,
};

#[cfg(feature = "assertions")]
use crate::ASSERT_DEATH;
use crate::test_context::TestContext;

struct MyContextNotifyObj {
    #[allow(dead_code)]
    base: ContextNotifyObj_data,
    d_ncalls: Cell<i32>,
}

impl MyContextNotifyObj {
    fn new(context: &Context, pre: bool) -> Rc<MyContextNotifyObj> {
        Rc::new_cyclic(|this: &Weak<MyContextNotifyObj>| MyContextNotifyObj {
            base: ContextNotifyObj_data::new(context, this.clone(), Some(pre)),
            d_ncalls: Cell::new(0),
        })
    }
}

impl ContextNotifyObj for MyContextNotifyObj {
    fn contextNotifyPop(&self) {
        self.d_ncalls.set(self.d_ncalls.get() + 1);
    }
}

struct MyContextObj {
    base: ContextObj_data,
    d_ncalls: Cell<i32>,
    d_nsaves: Cell<i32>,
    d_notify: Rc<MyContextNotifyObj>,
}

impl MyContextObj {
    fn new(context: &Context, n: &Rc<MyContextNotifyObj>) -> Rc<MyContextObj> {
        Rc::new_cyclic(|this: &Weak<MyContextObj>| MyContextObj {
            base: ContextObj_data::new(context, this.clone()),
            d_ncalls: Cell::new(0),
            d_nsaves: Cell::new(0),
            d_notify: n.clone(),
        })
    }
}

impl ContextObj for MyContextObj {
    fn ContextObj_data(&self) -> &ContextObj_data {
        &self.base
    }

    fn save(&self) {
        self.d_nsaves.set(self.d_nsaves.get() + 1);
    }

    fn restore(&self) {
        self.d_ncalls.set(self.d_notify.d_ncalls.get());
    }
}

impl Drop for MyContextObj {
    fn drop(&mut self) {
        self.destroy();
    }
}

#[test]
fn push_pop() {
    let t = TestContext::SetUp();
    let d_context = t.context();
    // Test what happens when the context is popped below 0
    // the interface doesn't declare any exceptions
    d_context.push();
    d_context.pop();
    #[cfg(feature = "assertions")]
    {
        ASSERT_DEATH!(1, d_context.pop(), "Cannot pop below level 0");
        ASSERT_DEATH!(2, d_context.pop(), "Cannot pop below level 0");
    }
}

#[test]
fn dtor() {
    let t = TestContext::SetUp();
    let d_context = t.context();
    // Destruction of ContextObj was broken in revision 324 (bug #45) when at
    // a higher context level with an intervening modification. (The
    // following caused a "pure virtual method called" error.)
    let i: CDO<i32> = CDO::new(d_context, None);
    d_context.push();
    i.set(&5);
}

#[test]
fn pre_post_notify() {
    let mut t = TestContext::SetUp();
    // This is tricky; we want to detect if pre- and post-notifies are done
    // correctly. For that, we have to use a special ContextObj, since that's
    // the only thing that runs between pre- and post-.

    let a = MyContextNotifyObj::new(t.context(), true);
    let b = MyContextNotifyObj::new(t.context(), false);

    {
        let d_context = t.context();
        let c = MyContextNotifyObj::new(d_context, true);
        let d = MyContextNotifyObj::new(d_context, false);

        assert_eq!(a.d_ncalls.get(), 0);
        assert_eq!(b.d_ncalls.get(), 0);
        assert_eq!(c.d_ncalls.get(), 0);
        assert_eq!(d.d_ncalls.get(), 0);

        let w = MyContextObj::new(d_context, &a);
        let x = MyContextObj::new(d_context, &b);
        let y = MyContextObj::new(d_context, &c);
        let z = MyContextObj::new(d_context, &d);

        d_context.push();

        w.makeCurrent();
        x.makeCurrent();
        y.makeCurrent();
        z.makeCurrent();

        assert_eq!(a.d_ncalls.get(), 0);
        assert_eq!(b.d_ncalls.get(), 0);
        assert_eq!(c.d_ncalls.get(), 0);
        assert_eq!(d.d_ncalls.get(), 0);

        assert_eq!(w.d_ncalls.get(), 0);
        assert_eq!(x.d_ncalls.get(), 0);
        assert_eq!(y.d_ncalls.get(), 0);
        assert_eq!(z.d_ncalls.get(), 0);

        d_context.push();

        w.makeCurrent();
        x.makeCurrent();
        y.makeCurrent();
        z.makeCurrent();

        assert_eq!(a.d_ncalls.get(), 0);
        assert_eq!(b.d_ncalls.get(), 0);
        assert_eq!(c.d_ncalls.get(), 0);
        assert_eq!(d.d_ncalls.get(), 0);

        assert_eq!(w.d_ncalls.get(), 0);
        assert_eq!(x.d_ncalls.get(), 0);
        assert_eq!(y.d_ncalls.get(), 0);
        assert_eq!(z.d_ncalls.get(), 0);

        d_context.pop();

        assert_eq!(a.d_ncalls.get(), 1);
        assert_eq!(b.d_ncalls.get(), 1);
        assert_eq!(c.d_ncalls.get(), 1);
        assert_eq!(d.d_ncalls.get(), 1);

        assert_eq!(w.d_ncalls.get(), 1);
        assert_eq!(x.d_ncalls.get(), 0);
        assert_eq!(y.d_ncalls.get(), 1);
        assert_eq!(z.d_ncalls.get(), 0);

        d_context.pop();

        assert_eq!(a.d_ncalls.get(), 2);
        assert_eq!(b.d_ncalls.get(), 2);
        assert_eq!(c.d_ncalls.get(), 2);
        assert_eq!(d.d_ncalls.get(), 2);

        assert_eq!(w.d_ncalls.get(), 2);
        assert_eq!(x.d_ncalls.get(), 1);
        assert_eq!(y.d_ncalls.get(), 2);
        assert_eq!(z.d_ncalls.get(), 1);

        // eikon: the saves, which cvc5 does not check
        assert_eq!(w.d_nsaves.get(), 2);
    }

    // we do this (together with the { } block above) to get full code
    // coverage of destruction paths; a and b haven't been destructed yet,
    // here.
    t.d_context = None;
    drop((a, b));
}

#[test]
fn detect_invalid_obj() {
    let t = TestContext::SetUp();
    let d_context = t.context();
    let n = MyContextNotifyObj::new(d_context, true);

    {
        // Objects allocated at the bottom scope are allowed to outlive the
        // scope that they have been allocated in.
        d_context.push();
        let x = MyContextObj::new(d_context, &n);
        d_context.pop();
        drop(x);
    }
}
