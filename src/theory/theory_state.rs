//! Port of src/theory/theory_state.{h,cpp}.
//!
//! TheoryState declares virtual methods, so it is a trait whose members are
//! in `TheoryState_data`; theories that use the class itself (UF) hold a
//! `TheoryState_data`, which implements the trait with cvc5's methods.
//!
//! Not yet ported, as what it reaches is not: `getSortInference`.
//! `factsBegin` and `factsEnd` are one method, `facts` (see valuation.rs).

use std::cell::RefCell;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::context::cdlist::{CDList, const_iterator};
use crate::context::cdo::CDO;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::assertion::Assertion;
use crate::theory::theory_id::TheoryId;
use crate::theory::theory_model::TheoryModel;
use crate::theory::uf::equality_engine::EqualityEngine;
use crate::theory::uf::equality_engine_iterator::EqClassIterator;
use crate::theory::valuation::Valuation;
use crate::{Assert, Node, TNode};

pub trait TheoryState {
    fn TheoryState_data(&self) -> &TheoryState_data;

    /// Set equality engine, where ee is a pointer to the official equality engine
    /// of theory.
    fn setEqualityEngine(&self, ee: Option<&Rc<EqualityEngine>>) {
        *self.TheoryState_data().d_ee.borrow_mut() = ee.map(Rc::downgrade);
    }

    //-------------------------------------- equality information
    /// Is t registered as a term in the equality engine of this class?
    fn hasTerm(&self, t: &TNode) -> bool {
        self.TheoryState_data().ee().hasTerm(t)
    }

    /// Add term t to the equality engine if it is not registered
    fn addTerm(&self, t: &TNode) {
        self.TheoryState_data().ee().addTerm(t);
    }

    /// Get the representative of t in the equality engine of this class, or t
    /// itself if it is not registered as a term.
    fn getRepresentative(&self, t: &TNode) -> TNode {
        let ee = self.TheoryState_data().ee();
        if ee.hasTerm(t) {
            return ee.getRepresentative(t);
        }
        t.clone()
    }

    /// Are a and b equal according to the equality engine of this class? Also
    /// returns true if a and b are identical.
    fn areEqual(&self, a: &TNode, b: &TNode) -> bool {
        let ee = self.TheoryState_data().ee();
        if a == b {
            true
        } else if self.hasTerm(a) && self.hasTerm(b) {
            ee.areEqual(a, b)
        } else {
            false
        }
    }

    /// Are a and b disequal according to the equality engine of this class? Also
    /// returns true if the representative of a and b are distinct constants.
    fn areDisequal(&self, a: &TNode, b: &TNode) -> bool {
        let ee = self.TheoryState_data().ee();
        if a == b {
            return false;
        }
        let mut a = a.clone();
        let mut b = b.clone();
        let mut isConst = true;
        let mut hasTerms = true;
        if self.hasTerm(&a) {
            a = ee.getRepresentative(&a);
            isConst = a.isConst();
        } else if !a.isConst() {
            // if not constant and not a term in the ee, it cannot be disequal
            return false;
        } else {
            hasTerms = false;
        }

        if self.hasTerm(&b) {
            b = ee.getRepresentative(&b);
            isConst = isConst && b.isConst();
        } else if !b.isConst() {
            // same as above, it cannot be disequal
            return false;
        } else {
            hasTerms = false;
        }

        if isConst {
            // distinct constants are disequal
            return a != b;
        } else if !hasTerms {
            return false;
        }
        // otherwise there may be an explicit disequality in the equality engine
        ee.areDisequal(&a, &b, false)
    }

    /// Get the explanation for why a and b are disequal, store it in exp. This
    /// assumes that areDisequal(a,b) returns true in the current context and
    /// ensures the equality engine has a proof of what it is in exp.
    fn explainDisequal(&self, a: &TNode, b: &TNode, exp: &mut Vec<Node>) {
        if self.hasTerm(a)
            && self.hasTerm(b)
            && self.TheoryState_data().ee().areDisequal(a, b, true)
        {
            exp.push(a.eqNode(b).notNode());
            return;
        }
        // otherwise, add equalities to the (disequal) values
        let ar = Node::from(&self.getRepresentative(a));
        if ar != *a {
            exp.push(a.eqNode(&ar));
        }
        let br = Node::from(&self.getRepresentative(b));
        if br != *b {
            exp.push(b.eqNode(&br));
        }
        Assert!(ar != br && ar.isConst() && br.isConst());
    }

    /// get list of members in the equivalence class of a
    fn getEquivalenceClass(&self, a: &Node, eqc: &mut Vec<Node>) {
        let ee = self.TheoryState_data().ee();
        if ee.hasTerm(a) {
            let rep = ee.getRepresentative(a);
            for n in EqClassIterator::new(&rep, &ee) {
                eqc.push(n);
            }
        } else {
            eqc.push(a.clone());
        }
        // a should be in its equivalence class
        Assert!(eqc.contains(a));
    }

    /// Add pred as a trigger predicate to the equality engine of the theory
    /// that owns this state. If the option prereg-check-sat-assert is true,
    /// this first checks whether pred has already been asserted. If so, then
    /// the trigger is not added. In this care, pred is added as a non-trigger
    /// term to the equality engine instead.
    fn addEqualityEngineTriggerPredicate(&self, pred: &TNode) {
        let d = self.TheoryState_data();
        let ee = d.ee();
        Assert!(pred.getType(None).isBoolean());
        // if we don't already have a sat value
        if !d.d_valuation.hasSatValue(pred, None) {
            // Get triggered for both equal and dis-equal
            ee.addTriggerPredicate(pred);
        } else {
            // otherwise we just add the term
            ee.addTerm(pred);
        }
    }

    /// get equality engine
    fn getEqualityEngine(&self) -> Option<Rc<EqualityEngine>> {
        self.TheoryState_data()
            .d_ee
            .borrow()
            .as_ref()
            .map(Pointer::get)
    }
    //-------------------------------------- end equality information

    /// Set that the current state of the solver is in conflict. This should be
    /// called immediately after a call to conflict(...) on the output channel of
    /// the theory.
    fn notifyInConflict(&self) {
        self.TheoryState_data().d_conflict.set(&true);
    }

    /// Are we currently in conflict?
    fn isInConflict(&self) -> bool {
        *self.TheoryState_data().d_conflict.get()
    }

    /// Returns true if lit is a SAT literal.
    fn isSatLiteral(&self, lit: &TNode) -> bool {
        self.TheoryState_data().d_valuation.isSatLiteral(lit)
    }

    /// The facts of theory tid: cvc5's `factsBegin(tid)` and `factsEnd(tid)`
    /// (see valuation.rs).
    fn facts(&self, tid: TheoryId) -> Vec<Assertion> {
        self.TheoryState_data().d_valuation.facts(tid)
    }

    /// Returns pointer to model. This model is only valid during last call effort
    /// check.
    fn getModel(&self) -> Option<Rc<dyn TheoryModel>> {
        self.TheoryState_data().d_valuation.getModel()
    }

    /// Returns true if n has a current SAT assignment and stores it in value.
    fn hasSatValue(&self, n: &TNode, value: &mut bool) -> bool {
        self.TheoryState_data()
            .d_valuation
            .hasSatValue(n, Some(value))
    }

    /// Get the underlying valuation class
    fn getValuation(&self) -> &Valuation {
        &self.TheoryState_data().d_valuation
    }

    //------------------------------------------- access methods for shared terms
    /// Add shared term, called by Theory.
    fn addSharedTerm(&self, node: &TNode) {
        self.TheoryState_data().d_sharedTerms.push_back(node);
    }

    /// Provides access to the shared terms, primarily intended for theory
    /// debugging purposes.
    ///
    /// @return the iterator to the beginning of the shared terms list
    fn shared_terms_begin(&self) -> const_iterator<'_, TNode> {
        self.TheoryState_data().d_sharedTerms.begin()
    }

    /// Get shared terms
    fn getSharedTerms(&self) -> &CDList<TNode> {
        &self.TheoryState_data().d_sharedTerms
    }
}

pub struct TheoryState_data {
    // eikon: read by the states of theories not yet ported.
    #[allow(dead_code)]
    pub(crate) base: EnvObj,
    /// The valuation proxy for the Theory to communicate back with the
    /// theory engine (and other theories).
    pub(crate) d_valuation: Valuation,
    /// Pointer to equality engine of the theory.
    pub(crate) d_ee: RefCell<Option<Weak<EqualityEngine>>>,
    /// Are we in conflict?
    pub(crate) d_conflict: CDO<bool>,
    /// A list of shared terms that the theory has.
    pub(crate) d_sharedTerms: CDList<TNode>,
}

impl TheoryState_data {
    pub fn new(env: &Rc<Env>, val: &Valuation) -> Self {
        let base = EnvObj::new(env);
        let context = base.context();
        Self {
            d_valuation: val.clone(),
            d_ee: RefCell::new(None),
            d_conflict: CDO::new(&context, Some(&false)),
            d_sharedTerms: CDList::new(&context, None, None),
            base,
        }
    }

    /// The equality engine, which must have been set.
    pub(crate) fn ee(&self) -> Rc<EqualityEngine> {
        let ee = self.d_ee.borrow();
        Assert!(ee.is_some());
        ee.as_ref()
            .expect("theory state without an equality engine")
            .get()
    }
}

impl TheoryState for TheoryState_data {
    fn TheoryState_data(&self) -> &TheoryState_data {
        self
    }
}
