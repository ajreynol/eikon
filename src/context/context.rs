//! Port of src/context/context.h and src/context/context.cpp.
//!
//! Context class and context manager.
//!
//! eikon: cvc5's scopes and context-dependent objects point at one another,
//! and a pop writes through those pointers. Here (docs/porting.md,
//! "Context-dependent state"):
//!
//! - A `Context` lives in an `Rc`, as the NodeManager does. Its scopes are
//!   `Rc<Scope>`s, and each scope reaches its context through a `Weak`.
//! - `ContextObj` is a trait, whose virtual methods are `save` and
//!   `restore`. Its members are in `ContextObj_data`, which each derived
//!   class holds as `base`. An object of a derived class lives in an `Rc`,
//!   held by a handle that the class's user owns (`CDO`, `CDList`, ...). The
//!   scope in which the object changed holds a `Weak` to it, in the order of
//!   cvc5's chain, and restores it when the scope is popped. An object
//!   dropped before then is skipped, as cvc5's `destroy` unlinks it.
//! - The copy that cvc5's `save` makes in the context memory manager is kept
//!   in the object itself, in a stack. The derived class keeps the members it
//!   restores, and `ContextObj_data` keeps the scope of each copy. `save`
//!   pushes a copy, and `restore` takes the copy on top. So the
//!   ContextMemoryManager (context_mm.{h,cpp}), which allocates only the
//!   copies and the scopes, is not ported.
//! - The bottom scope keeps no list of its objects. It is never popped, and
//!   its list is read only by `operator<<`, which only tracing uses.
//! - A ContextNotifyObj is a trait too. The context keeps a `Weak` to each
//!   one, so an object that is dropped leaves the list.
//!
//! Not ported: `operator<<` of a `Context` and of a `Scope` and the `Trace`
//! output, since only tracing prints them and the safe build has none
//! (docs/porting.md, "Safe mode decides the scope");
//! `ContextObj::makeSaveRestorePoint`, which nothing calls
//! (docs/cvc5-changes.md, "Code that nothing reaches"); and the operators
//! `new` and `delete` and `deleteSelf`, since Rust owns the objects. The
//! protected `ContextObj::getContext` and `getCMM` are not ported either:
//! only tracing calls the first, and there is no memory manager.

use std::cell::RefCell;
use std::ptr;
use std::rc::{Rc, Weak};

use crate::{AlwaysAssert, Assert};

/// A Context encapsulates all of the dynamic state of the system. Its key
/// methods are push() and pop(). A call to push() saves the current state,
/// and a call to pop() restores the state saved by the most recent call to
/// push().
///
/// Objects which want to participate in this global save and restore
/// mechanism must inherit from ContextObj (see below).
///
/// For more flexible context-dependent behavior, objects may implement the
/// ContextNotifyObj interface and simply get a notification when a pop has
/// occurred.
///
/// Context also uses a helper class called Scope which stores information
/// specific to the portion of the Context since the last call to push()
/// (see below).
///
/// Memory allocation in Contexts is done with the help of the
/// ContextMemoryManager. A copy is stored in each Scope object for quick
/// access.
///
/// eikon: there is no ContextMemoryManager (above).
pub struct Context {
    /// eikon: `this`, for the scopes and for `ScopedPush`.
    d_self: Weak<Context>,

    /// List of all scopes for this context.
    d_scopeList: RefCell<Vec<Rc<Scope>>>,

    /// Doubly-linked list of objects to notify before every pop. See
    /// ContextNotifyObj for structure of linked list.
    ///
    /// eikon: the objects, the most recently added last (cvc5 adds at the
    /// front).
    d_pCNOpre: RefCell<Vec<Weak<dyn ContextNotifyObj>>>,

    /// Doubly-linked list of objects to notify after every pop. See
    /// ContextNotifyObj for structure of linked list.
    d_pCNOpost: RefCell<Vec<Weak<dyn ContextNotifyObj>>>,
}

/// `Context::ScopedPush`: a mechanism by which a "scoped" bit of contextual
/// speculation can be applied. One might create a Context::ScopedPush in a
/// function (as a local variable on the stack), then manipulate some
/// context-dependent data structures in some fashion, speculatively. When
/// the ScopedPush goes out of scope and is destructed, the context-dependent
/// data structures will return to their original state.
///
/// When such speculation occurs in a lexically-scoped manner, like described
/// above, it is FAR preferable to use ScopedPush than to call ->push() and
/// ->pop() on the Context directly. If you do the latter, it's extremely
/// easy to forget to pop() on exceptional exit of the function, or if a
/// short-circuited "early" return is later added to the function, etc.
/// Further, ScopedPush includes an assertion that the Context at the end
/// looks like the Context at the beginning (the topmost Scope pointer should
/// be the same). This assertion is only an approximate check for correct
/// behavior, but should catch egregious mismatches of ->push() and ->pop()
/// while the ScopedPush is being applied---egregious mismatches that could
/// exist, for example, if a Theory does some speculative reasoning but
/// accidently gives control back to some other mechanism which does some
/// speculation which isn't properly scoped inside the first.
///
/// eikon: a class nested in a class is beside it, with its own name.
pub struct ScopedPush {
    d_context: Rc<Context>,
    d_scope: Rc<Scope>,
}

impl ScopedPush {
    pub fn new(ctxt: &Context) -> ScopedPush {
        let d_context = ctxt.this();
        let d_scope = d_context.getTopScope();
        d_context.push();
        ScopedPush { d_context, d_scope }
    }
}

impl Drop for ScopedPush {
    fn drop(&mut self) {
        self.d_context.pop();
        AlwaysAssert!(
            Rc::ptr_eq(&self.d_context.getTopScope(), &self.d_scope),
            "Context::ScopedPush observed an uneven Context (at pop, top scope doesn't match what it was at the time the ScopedPush was applied)"
        );
    }
}

impl Context {
    /// Constructor: create ContextMemoryManager and initial Scope
    pub fn new() -> Rc<Context> {
        Rc::new_cyclic(|this| Context {
            d_self: this.clone(),
            // Create initial Scope
            d_scopeList: RefCell::new(vec![Rc::new(Scope::new(this.clone(), 0))]),
            d_pCNOpre: RefCell::new(Vec::new()),
            d_pCNOpost: RefCell::new(Vec::new()),
        })
    }

    /// eikon: `this`, counted.
    pub fn this(&self) -> Rc<Context> {
        self.d_self
            .upgrade()
            .expect("the Context is being destroyed")
    }

    /// Return the current (top) scope
    pub fn getTopScope(&self) -> Rc<Scope> {
        self.d_scopeList.borrow().last().unwrap().clone()
    }

    /// Return the initial (bottom) scope
    pub fn getBottomScope(&self) -> Rc<Scope> {
        self.d_scopeList.borrow()[0].clone()
    }

    /// Return the current Scope level.
    pub fn getLevel(&self) -> u32 {
        let d_scopeList = self.d_scopeList.borrow();
        Assert!(!d_scopeList.is_empty());
        (d_scopeList.len() - 1) as u32
    }

    /// Save the current state, create a new Scope
    pub fn push(&self) {
        // Create a new memory region: there is no memory manager (above).

        // Create a new top Scope
        let level = self.getLevel() + 1;
        self.d_scopeList
            .borrow_mut()
            .push(Rc::new(Scope::new(self.d_self.clone(), level)));
    }

    /// Restore the previous state, delete the top Scope
    pub fn pop(&self) {
        Assert!(self.getLevel() > 0, "Cannot pop below level 0");

        // Notify the (pre-pop) ContextNotifyObj objects
        notify(&self.d_pCNOpre);

        // Grab the top Scope
        // Restore the previous Scope
        let pScope = self.d_scopeList.borrow_mut().pop().unwrap();

        // Restore all objects in the top Scope
        pScope.delete();

        // Pop the memory region: there is no memory manager (above).

        // Notify the (post-pop) ContextNotifyObj objects
        notify(&self.d_pCNOpost);
    }

    /// Pop all the way back to given level
    pub fn popto(&self, toLevel: u32) {
        // Pop scopes until there are none left or toLevel is reached
        while toLevel < self.getLevel() {
            self.pop();
        }
    }

    /// Add pCNO to the list of objects notified before every pop
    pub fn addNotifyObjPre(&self, pCNO: Weak<dyn ContextNotifyObj>) {
        // Insert pCNO at *front* of list
        self.d_pCNOpre.borrow_mut().push(pCNO);
    }

    /// Add pCNO to the list of objects notified after every pop
    pub fn addNotifyObjPost(&self, pCNO: Weak<dyn ContextNotifyObj>) {
        // Insert pCNO at *front* of list
        self.d_pCNOpost.borrow_mut().push(pCNO);
    }
}

impl Drop for Context {
    /// Destructor: pop all scopes, delete ContextMemoryManager
    ///
    /// eikon: the notify lists hold `Weak`s, so nothing is left dangling.
    /// The context cannot be reached from here (its `Rc` is gone), so a
    /// restore that changes a context-dependent object panics; cvc5's
    /// restores change none.
    fn drop(&mut self) {
        // Delete all Scopes
        self.popto(0);
    }
}

/// eikon: notifies the objects of a notify list of a pop, the most recently
/// added first, as cvc5 walks its list from the front. The list is copied
/// first: an object that is dropped while others are notified is skipped,
/// and one added is not notified, as cvc5's walk does. Dropped objects leave
/// the list.
fn notify(list: &RefCell<Vec<Weak<dyn ContextNotifyObj>>>) {
    let objs: Vec<Weak<dyn ContextNotifyObj>> = {
        let mut list = list.borrow_mut();
        list.retain(|pCNO| pCNO.strong_count() > 0);
        list.iter().rev().cloned().collect()
    };
    for pCNO in objs {
        if let Some(pCNO) = pCNO.upgrade() {
            pCNO.contextNotifyPop();
        }
    }
}

/// `UserContext`: a user context is a context that tracks user pushes and
/// pops, as opposed to the SAT context.
///
/// eikon: cvc5's `UserContext` derives from `Context` and adds nothing, so
/// it is the same type here, and an `Rc<UserContext>` is an `Rc<Context>`.
pub type UserContext = Context;

/// Conceptually, a Scope encapsulates that portion of the context that
/// changes after a call to push() and must be undone on a subsequent call to
/// pop(). In particular, each call to push() creates a new Scope object.
/// This new Scope object becomes the top scope and it points (via
/// d_pScopePrev) to the last top Scope. Each call to pop() deletes the
/// current top scope and restores the previous one. The main purpose of a
/// Scope is to maintain a linked list of ContexObj objects which change
/// while the Scope is the top scope and which must be restored when the
/// Scope is deleted.
///
/// A Scope is also associated with a ContextMemoryManager. All memory
/// allocated by the Scope is allocated in a single region using the
/// ContextMemoryManager and released all at once when the Scope is popped.
pub struct Scope {
    /// Context that created this Scope
    d_pContext: Weak<Context>,

    /// Scope level (total number of outstanding push() calls when this Scope
    /// was created).
    d_level: u32,

    /// Linked list of objects which changed in this scope, and thus need to
    /// be restored when the scope is deleted.
    ///
    /// eikon: the objects, the most recently added last. The bottom scope
    /// keeps none (above).
    d_pContextObjList: RefCell<Vec<Weak<dyn ContextObj>>>,

    /// A list of ContextObj to be garbage collected before the destruction
    /// of this scope. deleteSelf() will be called on each element during
    /// ~Scope().
    ///
    /// This is either nullptr or list owned by this scope.
    d_garbage: RefCell<Vec<Rc<dyn ContextObj>>>,
}

impl Scope {
    /// Constructor: Create a new Scope; set the level and the previous Scope
    /// if any.
    pub fn new(pContext: Weak<Context>, level: u32) -> Scope {
        Scope {
            d_pContext: pContext,
            d_level: level,
            d_pContextObjList: RefCell::new(Vec::new()),
            d_garbage: RefCell::new(Vec::new()),
        }
    }

    /// `~Scope()`. Destructor: Clears out all of the garbage and restore all
    /// of the objects in ContextObjList.
    ///
    /// eikon: a method, which `Context::pop` calls where cvc5 deletes the
    /// scope, since the objects of the scope hold it until they are
    /// restored; the scope is freed when the last of them lets it go.
    pub fn delete(&self) {
        // Call restore() method on each ContextObj object in the list.
        // Note that it is the responsibility of restore() to return the
        // next item in the list.
        loop {
            let pContextObj = self.d_pContextObjList.borrow_mut().pop();
            match pContextObj {
                None => break,
                Some(pContextObj) => {
                    if let Some(pContextObj) = pContextObj.upgrade() {
                        restoreAndContinue(&*pContextObj);
                    }
                }
            }
        }

        let garbage = std::mem::take(&mut *self.d_garbage.borrow_mut());
        for obj in garbage {
            // obj->deleteSelf()
            drop(obj);
        }
    }

    /// Get the Context for this Scope
    pub fn getContext(&self) -> Rc<Context> {
        self.d_pContext
            .upgrade()
            .expect("the Context of a Scope is destroyed")
    }

    /// Get the level of the current Scope
    pub fn getLevel(&self) -> u32 {
        self.d_level
    }

    /// Return true iff this Scope is the current top Scope
    pub fn isCurrent(&self) -> bool {
        ptr::eq(self, &*self.getContext().getTopScope())
    }

    /// When a ContextObj object is modified for the first time in this
    /// Scope, it should call this method to add itself to the list of
    /// objects that will need to be restored. Defined inline below.
    pub fn addToChain(&self, pContextObj: &Weak<dyn ContextObj>) {
        // eikon: the bottom scope keeps no list (above).
        if self.d_level > 0 {
            self.d_pContextObjList
                .borrow_mut()
                .push(pContextObj.clone());
        }
    }

    /// Enqueues a ContextObj to be garbage collected via a call to
    /// deleteSelf() during the destruction of this scope.
    pub fn enqueueToGarbageCollect(&self, obj: Rc<dyn ContextObj>) {
        self.d_garbage.borrow_mut().push(obj);
    }
}

/// This is an abstract base class from which all objects that are
/// context-dependent should inherit. For any data structure that you want
/// to have be automatically backtracked, do the following:
/// 1. Create a class for the data structure that inherits from ContextObj
/// 2. Implement save()
///    The role of save() is to create a new ContexObj object that contains
///    enough information to restore the object to its current state, even if
///    it gets changed later. Note that save should call the (default)
///    ContextObj Copy Constructor to copy the information in the base class.
///    It is recommended that any memory allocated by save() should be done
///    through the ContextMemoryManager. This way, it does not need to be
///    explicitly freed when restore is called. However, it is only required
///    that the ContextObj itself be allocated using the
///    ContextMemoryManager. If other memory is allocated not using the
///    ContextMemoryManager, it should be freed when restore() is called. In
///    fact, any clean-up work on a saved object must be done by restore().
///    This is because the destructor is never called explicitly on saved
///    objects.
/// 3. Implement restore()
///    The role of restore() is, given the ContextObj returned by a previous
///    call to save(), to restore the current object to the state it was in
///    when save() was called. Note that the implementation of restore does
///    *not* need to worry about restoring the base class data. This is done
///    automatically. Ideally, restore() should not have to free any memory
///    as any memory allocated by save() should have been done using the
///    ContextMemoryManager (see item 2 above).
/// 4. In the subclass implementation, any time the state is about to be
///    changed, first call makeCurrent().
/// 5. In the subclass implementation, the destructor should call destroy(),
///    which repeatedly calls restore() until the object is restored to
///    context level 0. Note, however, that if there is additional memory
///    allocated by the subclass that is not allocated using the
///    ContextMemoryManager, it may need to be freed in the destructor, as
///    usual.
///
/// eikon: a derived class keeps its copies itself (above): `save` pushes a
/// copy of what `restore` needs, and `restore` takes the copy on top.
pub trait ContextObj {
    /// eikon: the members of ContextObj, which each derived class holds as
    /// `base`.
    fn ContextObj_data(&self) -> &ContextObj_data;

    /// This is a method that must be implemented by all classes inheriting
    /// from ContextObj. See the comment before the class declaration.
    fn save(&self);

    /// This is a method that must be implemented by all classes inheriting
    /// from ContextObj. See the comment before the class declaration.
    fn restore(&self);

    /// This method checks if the object has been modified in this Scope
    /// yet. If not, it calls update().
    fn makeCurrent(&self) {
        if !self.isCurrent() {
            update(self);
        }
    }

    /// Should be called from sub-class destructor: calls restore until
    /// restored to initial version (version at context level 0). Also
    /// removes object from all Scope lists. Note that this doesn't actually
    /// free the memory allocated by the ContextMemoryManager for this
    /// object. This isn't done until the corresponding Scope is popped.
    ///
    /// eikon: the scopes' lists hold `Weak`s, which the object's drop
    /// leaves dead.
    fn destroy(&self) {
        let base = self.ContextObj_data();
        // The object to destroy must be valid, i.e., its current state must
        // belong to a scope. We remove the object and its previous versions
        // from their respective scopes below. If this assertion is failing,
        // you may have created an object at a non-zero level and let it
        // outlive the destruction of that level.
        Assert!(base.d_pScope.borrow().is_some());
        loop {
            if base.d_pContextObjRestore.borrow().is_empty() {
                break;
            }
            restoreAndContinue(self);
        }
    }

    /// Get the level associated to this ContextObj. Useful if a
    /// ContextObj-derived class needs to compare the level of its last
    /// update with another ContextObj.
    fn getLevel(&self) -> u32 {
        self.ContextObj_data().pScope().getLevel()
    }

    /// Returns true if the object is "current"-- that is, updated in the
    /// topmost contextual scope. Useful if a ContextObj-derived class needs
    /// to determine if it has been modified in the current scope. Note that
    /// it is always safe to call makeCurrent() without first checking if the
    /// object is current, so this function need not be used under normal
    /// circumstances.
    fn isCurrent(&self) -> bool {
        self.ContextObj_data().pScope().isCurrent()
    }

    /// Use this to enqueue calling deleteSelf() at the time of the
    /// destruction of the enclosing Scope.
    fn enqueueToGarbageCollect(&self) {
        let base = self.ContextObj_data();
        let this = base
            .d_this
            .upgrade()
            .expect("a ContextObj enqueued for garbage collection is alive");
        base.pScope().enqueueToGarbageCollect(this);
    }
}

/// eikon: the members of `ContextObj`.
pub struct ContextObj_data {
    /// Pointer to Scope in which this object was last modified.
    d_pScope: RefCell<Option<Rc<Scope>>>,

    /// Pointer to most recent version of same ContextObj in a previous Scope
    ///
    /// eikon: the scope of each saved copy, the most recent last; the
    /// derived class keeps the copies' other members, in the same order.
    d_pContextObjRestore: RefCell<Vec<Rc<Scope>>>,

    /// eikon: `this`, which update gives the scope, as the most derived
    /// object.
    d_this: Weak<dyn ContextObj>,
}

impl ContextObj_data {
    /// `ContextObj(Context* context)`: create a new ContextObj. The initial
    /// scope is set to the bottom scope of the Context. Note that in the
    /// common case, the copy constructor is called to create new ContextObj
    /// objects. The default copy constructor does the right thing, so we do
    /// not explicitly define it.
    ///
    /// eikon: `this` is the object being made, from `Rc::new_cyclic`.
    pub fn new(pContext: &Context, this: Weak<dyn ContextObj>) -> ContextObj_data {
        let d_pScope = pContext.getBottomScope();
        d_pScope.addToChain(&this);
        ContextObj_data {
            d_pScope: RefCell::new(Some(d_pScope)),
            d_pContextObjRestore: RefCell::new(Vec::new()),
            d_this: this,
        }
    }

    /// eikon: `d_pScope`, which must not be null.
    fn pScope(&self) -> Rc<Scope> {
        self.d_pScope
            .borrow()
            .clone()
            .expect("a ContextObj has no scope")
    }
}

/// `ContextObj::update()`: helper method for makeCurrent (see below).
/// Separated out to allow common case to be inlined without making a
/// function call. It calls save() and does the necessary bookkeeping to
/// ensure that object can be restored to its current state when restore is
/// called.
fn update<T: ContextObj + ?Sized>(this: &T) {
    // Call save() to save the information in the current object
    this.save();

    // Link the "saved" object in place of this ContextObj in the scope
    // we're moving it FROM: the scope's list keeps its place.
    let base = this.ContextObj_data();
    let pScope = base.pScope();

    // Update Scope pointer to current top Scope
    let top = pScope.getContext().getTopScope();
    *base.d_pScope.borrow_mut() = Some(top.clone());

    // Store the saved copy in the restore pointer
    base.d_pContextObjRestore.borrow_mut().push(pScope);

    // Insert object into the list of objects that need to be restored when
    // this Scope is popped.
    top.addToChain(&base.d_this);
}

/// `ContextObj::restoreAndContinue()`: this method is called by Scope during
/// a pop: it does the necessary work to restore the object from its saved
/// copy and then returns the next object in the list that needs to be
/// restored.
///
/// eikon: the scope takes the next object itself.
fn restoreAndContinue<T: ContextObj + ?Sized>(this: &T) {
    let base = this.ContextObj_data();
    // Check the restore pointer. If NULL, this must be the bottom Scope
    if base.d_pContextObjRestore.borrow().is_empty() {
        // might not be bottom scope, since objects allocated in context
        // memory don't get linked to scope 0
        //
        // Assert(d_pScope == d_pScope->getContext()->getBottomScope()) <<
        //        "Expected bottom scope";
        *base.d_pScope.borrow_mut() = None;
        // Nothing else to do
    } else {
        // Call restore to update the subclass data
        this.restore();
        // Restore the base class data
        let pScope = base.d_pContextObjRestore.borrow_mut().pop();
        *base.d_pScope.borrow_mut() = pScope;
        // Re-link this ContextObj to the list in this scope: it kept its
        // place there.
    }
}

/// For more flexible context-dependent behavior than that provided by
/// ContextObj, objects may implement the ContextNotifyObj interface and
/// simply get a notification when a pop has occurred. See Context class for
/// how to register a ContextNotifyObj with the Context (you can choose to
/// have notification come before or after the ContextObj objects have been
/// restored).
pub trait ContextNotifyObj {
    /// This is the method called to notify the object of a pop. It must be
    /// implemented by the subclass. It is protected since context is out
    /// friend.
    fn contextNotifyPop(&self);
}

/// eikon: the members of `ContextNotifyObj`, which are its links in the
/// context's list, kept by the context (above); its constructor adds the
/// object to the list.
pub struct ContextNotifyObj_data;

impl ContextNotifyObj_data {
    /// `ContextNotifyObj(Context* pContext, bool preNotify = false)`.
    /// Constructor for ContextNotifyObj. Parameters are the context to which
    /// this notify object will be added, and a flag which, if true, tells
    /// the context to notify this object *before* the ContextObj objects are
    /// restored. Otherwise, the context notifies the object after the
    /// ContextObj objects are restored. The default is for notification
    /// after.
    ///
    /// eikon: `this` is the object being made, from `Rc::new_cyclic`. The
    /// destructor, which removes the object from the list, is the `Weak`'s
    /// dying with the object.
    pub fn new(
        pContext: &Context,
        this: Weak<dyn ContextNotifyObj>,
        preNotify: Option<bool>,
    ) -> ContextNotifyObj_data {
        if preNotify.unwrap_or(false) {
            pContext.addNotifyObjPre(this);
        } else {
            pContext.addNotifyObjPost(this);
        }
        ContextNotifyObj_data
    }
}
