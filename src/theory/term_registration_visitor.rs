//! Port of src/theory/term_registration_visitor.{h,cpp}.
//!
//! The visitors implement `Visitor`, which NodeVisitor calls with `&self`
//! (src/expr/node_visitor.rs), so their state is in `RefCell`s and
//! context-dependent maps. The theory engine and the shared terms database,
//! which they do not own, are `Weak`s.
//!
//! eikon leaves out the cases of the separation logic kinds (`SEP_STAR`,
//! `SEP_WAND`, `SEP_LABEL`) and of `STAR_CONTAINS` in `alreadyVisited`,
//! kinds that the term layer excludes, and the `toString` of the visitors,
//! which only tracing calls.

use std::cell::RefCell;
use std::rc::{Rc, Weak};

use crate::base::configuration::Configuration;
use crate::base::pointer::Pointer;
use crate::context::cdhashmap::CDHashMap;
use crate::expr::kind::isClosureKind;
use crate::expr::node::TNode;
use crate::expr::node_visitor::Visitor;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::logic_exception::LogicException;
use crate::theory::shared_terms_database::SharedTermsDatabase;
use crate::theory::theory_engine::TheoryEngine;
use crate::theory::theory_id::{TheoryId, TheoryIdSet, TheoryIdSetUtil};
use crate::util::hash::HashMap;
use crate::{Assert, throw};

/// Return true if we already visited the term current with the given parent,
/// assuming that the set of theories in visitedTheories has already processed
/// current. This method is used by PreRegisterVisitor and SharedTermsVisitor
/// below.
pub fn isAlreadyVisited(
    env: &Env,
    visitedTheories: TheoryIdSet,
    current: &TNode,
    parent: &TNode,
) -> bool {
    let currentTheoryId = env.theoryOf_node(current);
    if !TheoryIdSetUtil::setContains(currentTheoryId, visitedTheories) {
        // current theory not visited, return false
        return false;
    }

    if current == parent {
        // top-level and current visited, return true
        return true;
    }

    // The current theory has already visited it, so now it depends on the parent
    // and the type
    let parentTheoryId = env.theoryOf_node(parent);
    if !TheoryIdSetUtil::setContains(parentTheoryId, visitedTheories) {
        // parent theory not visited, return false
        return false;
    }

    // do we need to consider the type?
    let r#type = current.getType(None);
    if currentTheoryId == parentTheoryId && !env.isFiniteType(&r#type) {
        // current and parent are the same theory, and we are infinite, return true
        return true;
    }
    let typeTheoryId = env.theoryOf(&r#type);
    TheoryIdSetUtil::setContains(typeTheoryId, visitedTheories)
}

/// Visitor that calls the appropriate theory to pre-register the term. The
/// visitor also keeps track of the sets of theories that are involved in the
/// terms, so that it can say if there are multiple theories involved.
///
/// A sub-term has been visited if the theories of both the parent and the term
/// itself have already visited this term.
///
/// Computation of the set of theories in the original term are computed in the
/// alreadyVisited method so as no to skip any theories.
pub struct PreRegisterVisitor {
    base: EnvObj,
    /// The engine
    d_engine: Weak<dyn TheoryEngine>,
    /// Map from terms to the theories that have already had this term
    /// pre-registered.
    d_visited: CDHashMap<TNode, TheoryIdSet>,
}

impl PreRegisterVisitor {
    pub fn new(env: &Rc<Env>, engine: &Rc<dyn TheoryEngine>) -> Self {
        let base = EnvObj::new(env);
        let d_visited = CDHashMap::new(&base.context());
        Self {
            base,
            d_engine: Rc::downgrade(engine),
            d_visited,
        }
    }

    /// Preregister the term current occuring under term parent.  This calls
    /// Theory::preRegisterTerm for the theories of current and parent, as well
    /// as the theory of current's type, if it is finite.
    ///
    /// This method takes a set of theories visitedTheories that have already
    /// preregistered current and updates this set with the theories that
    /// preregister current during this call
    ///
    /// @param te Pointer to the theory engine containing the theories
    /// @param visitedTheories The theories that have already preregistered current
    /// @param current The term to preregister
    /// @param parent The parent term of current
    /// @param preregTheories The theories that have already preregistered current.
    /// If there is no theory sharing, this coincides with visitedTheories.
    /// Otherwise, visitedTheories may be a subset of preregTheories.
    pub fn preRegister(
        env: &Env,
        te: &dyn TheoryEngine,
        visitedTheories: &mut TheoryIdSet,
        current: &TNode,
        parent: &TNode,
        preregTheories: TheoryIdSet,
    ) {
        // Preregister with the current theory, if necessary
        let currentTheoryId = env.theoryOf_node(current);
        Self::preRegisterWithTheory(
            te,
            visitedTheories,
            currentTheoryId,
            current,
            parent,
            preregTheories,
        );

        if current != parent {
            // preregister with parent theory, if necessary
            let parentTheoryId = env.theoryOf_node(parent);
            Self::preRegisterWithTheory(
                te,
                visitedTheories,
                parentTheoryId,
                current,
                parent,
                preregTheories,
            );

            // Note that if enclosed by different theories it's shared, for example,
            // in read(a, f(a)), f(a) should be shared with integers.
            let r#type = current.getType(None);
            if currentTheoryId != parentTheoryId || env.isFiniteType(&r#type) {
                // preregister with the type's theory, if necessary
                let typeTheoryId = env.theoryOf(&r#type);
                Self::preRegisterWithTheory(
                    te,
                    visitedTheories,
                    typeTheoryId,
                    current,
                    parent,
                    preregTheories,
                );
            }
        }
    }

    /// Helper for above, called whether we wish to register a term with a theory
    /// given by an identifier id.
    fn preRegisterWithTheory(
        te: &dyn TheoryEngine,
        visitedTheories: &mut TheoryIdSet,
        id: TheoryId,
        current: &TNode,
        _parent: &TNode,
        preregTheories: TheoryIdSet,
    ) {
        if TheoryIdSetUtil::setContains(id, *visitedTheories) {
            // already visited
            return;
        }
        *visitedTheories = TheoryIdSetUtil::setInsert(id, *visitedTheories);
        if TheoryIdSetUtil::setContains(id, preregTheories) {
            // already pregregistered
            return;
        }
        if Configuration::isAssertionBuild() {
            // This should never throw an exception, since theories should be
            // guaranteed to be initialized.
            if !te.isTheoryEnabled(id) {
                throw!(LogicException::new(format!(
                    "The logic doesn't include theory {id}, but found a term in that theory.\n"
                )));
            }
        }
        // call the theory's preRegisterTerm method
        let th = te.theoryOf_id(id).expect("a theory of the engine");
        th.preRegisterTerm(current);
    }
}

impl Visitor for PreRegisterVisitor {
    type return_type = ();

    /// Returns true is current has already been pre-registered with both current
    /// and parent theories.
    fn alreadyVisited(&self, current: &TNode, parent: &TNode) -> bool {
        let k = parent.getKind();
        if isClosureKind(k) && current != parent {
            return true;
        }

        // Get the theories that have already visited this node
        let Some(find) = self.d_visited.find(current) else {
            // not visited at all, return false
            return false;
        };

        let visitedTheories = *find.get();
        isAlreadyVisited(&self.base.env(), visitedTheories, current, parent)
    }

    /// Pre-registeres current with any of the current and parent theories that
    /// haven't seen the term yet.
    fn visit(&self, current: &TNode, parent: &TNode) {
        // get the theories we already preregistered with
        let mut visitedTheories = *self.d_visited.index(current).get();

        // call the preregistration on current, parent or type theories and update
        // visitedTheories. The set of preregistering theories coincides with
        // visitedTheories here.
        let preregTheories = visitedTheories;
        Self::preRegister(
            &self.base.env(),
            &*self.d_engine.get(),
            &mut visitedTheories,
            current,
            parent,
            preregTheories,
        );

        // update the theories set for current
        self.d_visited.index(current).set(&visitedTheories);
        Assert!(self.d_visited.find(current).is_some());
        Assert!(self.alreadyVisited(current, parent));
    }

    /// Marks the node as the starting literal, which does nothing. This method
    /// is required to instantiate template for NodeVisitor.
    fn start(&self, _node: &TNode) {}

    /// Called when the visitor is finished with a term, do nothing
    fn done(&self, _node: &TNode) {}
}

/// The reason why we need to make this outside of the pre-registration loop is
/// because we need a shared term x to be associated with every atom that
/// contains it. For example, if given f(x) >= 0 and f(x) + 1 >= 0, although f(x)
/// has been visited already, we need to visit it again, since we need to
/// associate it with both atoms.
pub struct SharedTermsVisitor {
    base: EnvObj,
    /// The initial atom.
    d_atom: RefCell<TNode>,
    /// The engine
    d_engine: Weak<dyn TheoryEngine>,
    /// The shared terms database
    d_sharedTerms: Weak<SharedTermsDatabase>,
    /// Cache of nodes we have visited in this traversal
    d_visited: RefCell<HashMap<TNode, TheoryIdSet>>,
    /// (Global) cache of nodes we have preregistered in this SAT context
    d_preregistered: CDHashMap<TNode, TheoryIdSet>,
}

impl SharedTermsVisitor {
    pub fn new(
        env: &Rc<Env>,
        te: &Rc<dyn TheoryEngine>,
        sharedTerms: &Rc<SharedTermsDatabase>,
    ) -> Self {
        let base = EnvObj::new(env);
        let d_preregistered = CDHashMap::new(&base.context());
        Self {
            base,
            d_atom: RefCell::new(TNode::default()),
            d_engine: Rc::downgrade(te),
            d_sharedTerms: Rc::downgrade(sharedTerms),
            d_visited: RefCell::new(HashMap::default()),
            d_preregistered,
        }
    }

    /// Clears the internal state.
    pub fn clear(&self) {
        *self.d_atom.borrow_mut() = TNode::default();
        self.d_visited.borrow_mut().clear();
    }
}

impl Visitor for SharedTermsVisitor {
    type return_type = ();

    /// Returns true is current has already been pre-registered with both current
    /// and parent theories.
    fn alreadyVisited(&self, current: &TNode, parent: &TNode) -> bool {
        let k = parent.getKind();
        // Do not visit the children of the terms below, so that no theory
        // preregisters them and none of them becomes a shared term:
        // - a closure, e.g. (> (f x) 0) in (forall ((x Int)) (> (f x) 0)), since x
        //   is a bound variable. Instances such as (> (f 3) 0) are visited when
        //   quantifiers sends them as lemmas.
        if isClosureKind(k) && current != parent {
            return true;
        }
        let visitedTheories = match self.d_visited.borrow().get(current) {
            // If node is not visited at all, just return false
            None => return false,
            Some(&find) => find,
        };
        isAlreadyVisited(&self.base.env(), visitedTheories, current, parent)
    }

    /// Pre-registeres current with any of the current and parent theories that
    /// haven't seen the term yet.
    fn visit(&self, current: &TNode, parent: &TNode) {
        let mut visitedTheories = *self
            .d_visited
            .borrow_mut()
            .entry(current.clone())
            .or_insert(0);
        let preregTheories = *self.d_preregistered.index(current).get();

        // preregister the term with the current, parent or type theories, as needed
        PreRegisterVisitor::preRegister(
            &self.base.env(),
            &*self.d_engine.get(),
            &mut visitedTheories,
            current,
            parent,
            preregTheories,
        );

        // Record the new theories that we visited
        self.d_visited
            .borrow_mut()
            .insert(current.clone(), visitedTheories);

        // add visited theories to those who have preregistered
        self.d_preregistered
            .index(current)
            .set(&TheoryIdSetUtil::setUnion(preregTheories, visitedTheories));

        // If there is more than two theories and a new one has been added notify the
        // shared terms database
        let currentTheoryId = self.base.env().theoryOf_node(current);
        if TheoryIdSetUtil::setDifference(
            visitedTheories,
            TheoryIdSetUtil::setInsert(currentTheoryId, 0),
        ) != 0
        {
            let atom = self.d_atom.borrow().clone();
            self.d_sharedTerms
                .get()
                .addSharedTerm(&atom, current, visitedTheories);
        }

        Assert!(self.d_visited.borrow().contains_key(current));
        Assert!(self.alreadyVisited(current, parent));
    }

    /// Marks the node as the starting literal, which clears the state.
    fn start(&self, node: &TNode) {
        self.d_visited.borrow_mut().clear();
        *self.d_atom.borrow_mut() = node.clone();
    }

    /// Just clears the state.
    fn done(&self, _node: &TNode) {
        self.clear();
    }
}
