//! Port of src/theory/shared_terms_database.{h,cpp}.
//!
//! SharedTermsDatabase is notified of context pops and lends itself to its
//! equality engine's notification class, so it is made in an `Rc`, with
//! `Rc::new_cyclic`; the nested `EENotifyClass` is beside it and holds a
//! `Weak` to it. Its members that change are in `RefCell`s, `Cell`s and
//! context-dependent objects, and its methods take `&self`. The theory engine
//! and the equality engine, which it does not own, are `Weak`s; so is the
//! proof equality engine when another owns it. `begin` returns a copy of the
//! list of shared terms of an atom, in place of the iterators `begin` and
//! `end`.
//!
//! eikon leaves out `d_registeredEqualities`, which is only inserted into,
//! and `d_pnm`, which is never set or read (docs/cvc5-changes.md, "Code that
//! nothing reaches").

use std::cell::{Cell, RefCell};
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::base::pointer::Pointer;
use crate::context::cdhashmap::CDHashMap;
use crate::context::cdo::CDO;
use crate::context::context::{ContextNotifyObj, ContextNotifyObj_data};
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::ee_setup_info::EeSetupInfo;
use crate::theory::inference_id::InferenceId;
use crate::theory::output_channel::OutputChannel;
use crate::theory::theory_engine::TheoryEngine;
use crate::theory::theory_id::{
    THEORY_BUILTIN, THEORY_LAST, TheoryId, TheoryIdSet, TheoryIdSetUtil,
};
use crate::theory::uf::equality_engine::EqualityEngine;
use crate::theory::uf::equality_engine_notify::EqualityEngineNotify;
use crate::theory::uf::proof_equality_engine::ProofEqEngine;
use crate::util::hash::HashMap;
use crate::util::statistics_stats::IntStat;

/// A container for a list of shared terms
pub type shared_terms_list = Vec<TNode>;

/// EENotifyClass: template helper class for d_equalityEngine - handles
/// call-backs
pub struct EENotifyClass {
    d_sharedTerms: Weak<SharedTermsDatabase>,
}

impl EENotifyClass {
    pub fn new(shared: &Weak<SharedTermsDatabase>) -> Self {
        Self {
            d_sharedTerms: shared.clone(),
        }
    }
}

impl EqualityEngineNotify for EENotifyClass {
    fn eqNotifyTriggerPredicate(&self, predicate: &TNode, value: bool) -> bool {
        Assert!(predicate.getKind() == Kind::EQUAL);
        self.d_sharedTerms.get().propagateEquality(predicate, value);
        true
    }

    fn eqNotifyTriggerTermEquality(
        &self,
        tag: TheoryId,
        t1: &TNode,
        t2: &TNode,
        value: bool,
    ) -> bool {
        self.d_sharedTerms
            .get()
            .propagateSharedEquality(tag, t1, t2, value)
    }

    fn eqNotifyConstantTermMerge(&self, t1: &TNode, t2: &TNode) {
        self.d_sharedTerms.get().conflict(t1, t2, true);
    }

    fn eqNotifyNewClass(&self, _t: &TNode) {}

    fn eqNotifyMerge(&self, _t1: &TNode, _t2: &TNode) {}

    fn eqNotifyDisequal(&self, _t1: &TNode, _t2: &TNode, _reason: &TNode) {}
}

pub struct SharedTermsDatabase {
    base: EnvObj,
    #[allow(dead_code)]
    notify_base: ContextNotifyObj_data,
    /// Some statistics
    #[allow(dead_code)]
    d_statSharedTerms: IntStat,
    // Needs to be a map from Nodes as after a backtrack they might not exist
    /// A map from atoms to a list of shared terms
    d_atomsToTerms: RefCell<HashMap<Node, shared_terms_list>>,
    /// Each time we add a shared term, we add it's parent to this list
    d_addedSharedTerms: RefCell<Vec<TNode>>,
    /// Context-dependent size of the d_addedSharedTerms list
    d_addedSharedTermsSize: CDO<u32>,
    /// A map from atoms and subterms to the theories that use it
    d_termsToTheories: CDHashMap<(Node, TNode), TheoryIdSet>,
    /// Map from term to theories that have already been notified about the shared
    /// term
    d_alreadyNotifiedMap: CDHashMap<TNode, TheoryIdSet>,
    /// The notify class for d_equalityEngine
    d_EENotify: Rc<EENotifyClass>,
    /// Theory engine
    d_theoryEngine: Weak<dyn TheoryEngine>,
    /// Are we in conflict
    d_inConflict: CDO<bool>,
    /// Conflicting terms, if any
    d_conflictLHS: RefCell<Node>,
    d_conflictRHS: RefCell<Node>,
    /// Polarity of the conflict
    d_conflictPolarity: Cell<bool>,
    /// Equality engine
    d_equalityEngine: RefCell<Option<Weak<EqualityEngine>>>,
    /// Proof equality engine, if we allocated one
    d_pfeeAlloc: RefCell<Option<Rc<ProofEqEngine>>>,
    /// The proof equality engine we are using
    d_pfee: RefCell<Option<Weak<ProofEqEngine>>>,
    /// The output channel for propagations
    d_out: Weak<dyn OutputChannel>,
}

impl SharedTermsDatabase {
    /// @param theoryEngine The parent theory engine
    pub fn new(env: &Rc<Env>, theoryEngine: &Rc<dyn TheoryEngine>) -> Rc<Self> {
        Rc::new_cyclic(|this: &Weak<SharedTermsDatabase>| {
            let base = EnvObj::new(env);
            let context = env.getContext();
            let notify: Weak<dyn ContextNotifyObj> = this.clone();
            let d_statSharedTerms = base
                .statisticsRegistry()
                .registerInt("theory::shared_terms", None);
            let d_out = theoryEngine
                .theoryOf_id(THEORY_BUILTIN)
                .expect("the builtin theory")
                .getOutputChannel();
            Self {
                notify_base: ContextNotifyObj_data::new(&context, notify, None),
                d_statSharedTerms,
                d_atomsToTerms: RefCell::new(HashMap::default()),
                d_addedSharedTerms: RefCell::new(Vec::new()),
                d_addedSharedTermsSize: CDO::new(&context, Some(&0)),
                d_termsToTheories: CDHashMap::new(&context),
                d_alreadyNotifiedMap: CDHashMap::new(&context),
                d_EENotify: Rc::new(EENotifyClass::new(this)),
                d_theoryEngine: Rc::downgrade(theoryEngine),
                d_inConflict: CDO::new(&context, Some(&false)),
                d_conflictLHS: RefCell::new(Node::null()),
                d_conflictRHS: RefCell::new(Node::null()),
                d_conflictPolarity: Cell::new(false),
                d_equalityEngine: RefCell::new(None),
                d_pfeeAlloc: RefCell::new(None),
                d_pfee: RefCell::new(None),
                d_out: Rc::downgrade(&d_out),
                base,
            }
        })
    }

    fn theoryEngine(&self) -> Rc<dyn TheoryEngine> {
        self.d_theoryEngine.get()
    }

    fn ee(&self) -> Rc<EqualityEngine> {
        let ee = self.d_equalityEngine.borrow().as_ref().map(Pointer::get);
        Assert!(ee.is_some());
        ee.expect("the shared terms database has no equality engine")
    }

    fn pfee(&self) -> Option<Rc<ProofEqEngine>> {
        self.d_pfee.borrow().as_ref().map(Pointer::get)
    }

    //-------------------------------------------- initialization
    /// Called to set the equality engine.
    pub fn setEqualityEngine(&self, ee: &Rc<EqualityEngine>) {
        *self.d_equalityEngine.borrow_mut() = Some(Rc::downgrade(ee));
        // if proofs are enabled, make the proof equality engine if necessary
        if self.base.env().isTheoryProofProducing() {
            let pfee = match ee.getProofEqualityEngine() {
                Some(pfee) => pfee,
                None => {
                    let pfee = Rc::new(ProofEqEngine::new(&self.base.env(), ee));
                    ee.setProofEqualityEngine(Some(&pfee));
                    *self.d_pfeeAlloc.borrow_mut() = Some(pfee.clone());
                    pfee
                }
            };
            *self.d_pfee.borrow_mut() = Some(Rc::downgrade(&pfee));
        }
    }

    /// Returns true if we need an equality engine, this has the same contract
    /// as Theory::needsEqualityEngine.
    pub fn needsEqualityEngine(&self, esi: &mut EeSetupInfo) -> bool {
        esi.d_notify = Some(self.d_EENotify.clone());
        esi.d_name = String::from("shared::ee");
        true
    }
    //-------------------------------------------- end initialization

    /// Add an equality to propagate.
    pub fn addEqualityToPropagate(&self, equality: &TNode) {
        let ee = self.ee();
        if self.theoryEngine().hasSatValue(equality, None) {
            // don't need to propagate what is already asserted
            return;
        }
        ee.addTriggerPredicate(equality);
        self.checkForConflict();
    }

    /// Add a shared term to the database. The shared term is a subterm of the atom
    /// and should be associated with the given theory.
    pub fn addSharedTerm(&self, atom: &TNode, term: &TNode, theories: TheoryIdSet) {
        let search_pair = (Node::from(atom), term.clone());
        match self.d_termsToTheories.find(&search_pair) {
            None => {
                // First time for this term and this atom
                self.d_atomsToTerms
                    .borrow_mut()
                    .entry(Node::from(atom))
                    .or_default()
                    .push(term.clone());
                self.d_addedSharedTerms.borrow_mut().push(atom.clone());
                let size = *self.d_addedSharedTermsSize.get();
                self.d_addedSharedTermsSize.set(&(size + 1));
                self.d_termsToTheories.insert(&search_pair, &theories);
            }
            Some(find) => {
                let current = *find.get();
                Assert!(theories != current);
                self.d_termsToTheories
                    .insert(&search_pair, &TheoryIdSetUtil::setUnion(theories, current));
            }
        }
    }

    /// Iterator pointing to the first shared term belonging to the given atom.
    ///
    /// eikon: the shared terms of the atom, copied; see the header.
    pub fn begin(&self, atom: &TNode) -> shared_terms_list {
        Assert!(self.hasSharedTerms(atom));
        self.d_atomsToTerms
            .borrow()
            .get(&Node::from(atom))
            .cloned()
            .unwrap_or_default()
    }

    /// Returns true if the atom contains any shared terms, false otherwise.
    pub fn hasSharedTerms(&self, atom: &TNode) -> bool {
        self.d_atomsToTerms.borrow().contains_key(&Node::from(atom))
    }

    /// This method removes all the un-necessary stuff from the maps
    fn backtrack(&self) {
        let size = *self.d_addedSharedTermsSize.get() as usize;
        let mut addedSharedTerms = self.d_addedSharedTerms.borrow_mut();
        let mut atomsToTerms = self.d_atomsToTerms.borrow_mut();
        for i in (size..addedSharedTerms.len()).rev() {
            let atom = Node::from(&addedSharedTerms[i]);
            let list = atomsToTerms.entry(atom.clone()).or_default();
            list.pop();
            if list.is_empty() {
                atomsToTerms.remove(&atom);
            }
        }
        addedSharedTerms.truncate(size);
    }

    /// Get the theories that share the term in a given atom (and have not yet been
    /// notified).
    pub fn getTheoriesToNotify(&self, atom: &TNode, term: &TNode) -> TheoryIdSet {
        // Get the theories that share this term from this atom
        let search_pair = (Node::from(atom), term.clone());
        let find = self.d_termsToTheories.find(&search_pair);
        Assert!(find.is_some());
        let theories = find.map(|f| *f.get()).unwrap_or(0);

        // Get the theories that were already notified
        let alreadyNotified = self.getNotifiedTheories(term);

        // Return the ones that haven't been notified yet
        TheoryIdSetUtil::setDifference(theories, alreadyNotified)
    }

    /// Get the theories that share the term and have been notified already.
    pub fn getNotifiedTheories(&self, term: &TNode) -> TheoryIdSet {
        // Get the theories that were already notified
        match self.d_alreadyNotifiedMap.find(term) {
            Some(theoriesFind) => *theoriesFind.get(),
            None => 0,
        }
    }

    /// Method called by equalityEngine when a becomes (dis-)equal to b and a and b
    /// are shared with the theory. Returns false if there is a direct conflict
    /// (via rewrite for example).
    fn propagateSharedEquality(&self, theory: TheoryId, a: &TNode, b: &TNode, value: bool) -> bool {
        if *self.d_inConflict.get() {
            return false;
        }

        // Propagate away
        let equality = a.eqNode(b);
        let equalityToPropagate = if value { equality } else { equality.notNode() };
        self.theoryEngine().assertToTheory(
            &equalityToPropagate,
            &equalityToPropagate,
            theory,
            THEORY_BUILTIN,
        );

        // As you were
        true
    }

    /// Mark that the given theories have been notified of the given shared term.
    pub fn markNotified(&self, term: &TNode, theories: TheoryIdSet) {
        // Find out if there are any new theories that were notified about this term
        let alreadyNotified = self.getNotifiedTheories(term);
        let mut newlyNotified = TheoryIdSetUtil::setDifference(theories, alreadyNotified);

        // If no new theories were notified, we are done
        if newlyNotified == 0 {
            return;
        }

        // First update the set of notified theories for this term
        self.d_alreadyNotifiedMap.insert(
            term,
            &TheoryIdSetUtil::setUnion(newlyNotified, alreadyNotified),
        );

        let Some(ee) = self.d_equalityEngine.borrow().as_ref().map(Pointer::get) else {
            // if we are not assigned an equality engine, there is nothing to do
            return;
        };

        // Mark the shared terms in the equality engine
        loop {
            let currentTheory = TheoryIdSetUtil::setPop(&mut newlyNotified);
            if currentTheory == THEORY_LAST {
                break;
            }
            ee.addTriggerTerm(term, currentTheory);
        }

        // Check for any conflits
        self.checkForConflict();
    }

    /// Returns true if the term is currently registered as shared with some
    /// theory.
    pub fn isShared(&self, term: &TNode) -> bool {
        self.d_alreadyNotifiedMap.find(term).is_some()
    }

    /// Returns true if the literal is an (dis-)equality with both sides registered
    /// as shared with some theory.
    pub fn isSharedEquality(&self, literal: &TNode) -> bool {
        let atom = if literal.getKind() == Kind::NOT {
            &literal[0]
        } else {
            literal
        };
        atom.getKind() == Kind::EQUAL && self.isShared(&atom[0]) && self.isShared(&atom[1])
    }

    /// Returns true if the shared terms a and b are known to be equal.
    pub fn areEqual(&self, a: &TNode, b: &TNode) -> bool {
        let ee = self.ee();
        if ee.hasTerm(a) && ee.hasTerm(b) {
            ee.areEqual(a, b)
        } else {
            Assert!(ee.hasTerm(a) || a.isConst());
            Assert!(ee.hasTerm(b) || b.isConst());
            // since one (or both) of them is a constant, and the other is in the
            // equality engine, they are not same
            false
        }
    }

    /// Retursn true if the shared terms a and b are known to be dis-equal.
    pub fn areDisequal(&self, a: &TNode, b: &TNode) -> bool {
        let ee = self.ee();
        if ee.hasTerm(a) && ee.hasTerm(b) {
            ee.areDisequal(a, b, false)
        } else {
            Assert!(ee.hasTerm(a) || a.isConst());
            Assert!(ee.hasTerm(b) || b.isConst());
            // one (or both) are in the equality engine
            false
        }
    }

    /// get equality engine
    pub fn getEqualityEngine(&self) -> Option<Rc<EqualityEngine>> {
        self.d_equalityEngine.borrow().as_ref().map(Pointer::get)
    }

    /// Asserts n to the shared terms database with given polarity and reason
    pub fn assertShared(&self, n: &TNode, polarity: bool, reason: &TNode) {
        let ee = self.ee();
        // Add it to the equality engine
        if n.getKind() == Kind::EQUAL {
            ee.assertEquality(n, polarity, reason);
        } else {
            ee.assertPredicate(n, polarity, reason);
        }
        // Check for conflict
        self.checkForConflict();
    }

    /// Called from the equality engine when a trigger equality is deduced.
    fn propagateEquality(&self, equality: &TNode, polarity: bool) -> bool {
        let out = self.d_out.get();
        if polarity {
            return out.propagate(equality);
        }
        out.propagate(&equality.notNode())
    }

    /// Called by the equality engine notify to mark the conflict
    fn conflict(&self, lhs: &TNode, rhs: &TNode, polarity: bool) {
        if !*self.d_inConflict.get() {
            // Only remember it if we're not already in conflict
            self.d_inConflict.set(&true);
            *self.d_conflictLHS.borrow_mut() = Node::from(lhs);
            *self.d_conflictRHS.borrow_mut() = Node::from(rhs);
            self.d_conflictPolarity.set(polarity);
        }
    }

    /// Should be called before any public non-const method in order to
    /// enqueue the conflict to the theory engine.
    fn checkForConflict(&self) {
        if !*self.d_inConflict.get() {
            return;
        }
        self.d_inConflict.set(&false);
        let lhs = self.d_conflictLHS.borrow().clone();
        let rhs = self.d_conflictRHS.borrow().clone();
        let polarity = self.d_conflictPolarity.get();
        let trnc = if let Some(pfee) = self.pfee() {
            let mut conflict = lhs.eqNode(&rhs);
            if !polarity {
                conflict = conflict.notNode();
            }
            pfee.assertConflict(&conflict)
        } else {
            // standard explain
            let mut assumptions: Vec<TNode> = Vec::new();
            self.ee()
                .explainEquality(&lhs, &rhs, polarity, &mut assumptions);
            let conflictNode = self.base.nodeManager().mkAnd(&assumptions);
            TrustNode::mkTrustConflict(&conflictNode, None)
        };
        self.theoryEngine()
            .conflict(&trnc, InferenceId::EQ_CONSTANT_MERGE, THEORY_BUILTIN);
        *self.d_conflictLHS.borrow_mut() = Node::null();
        *self.d_conflictRHS.borrow_mut() = Node::null();
    }

    /// Return whether the equality is alreday known to the engine
    pub fn isKnown(&self, literal: &TNode) -> bool {
        let ee = self.ee();
        let polarity = literal.getKind() != Kind::NOT;
        let equality = if polarity { literal } else { &literal[0] };
        if polarity {
            ee.areEqual(&equality[0], &equality[1])
        } else {
            ee.areDisequal(&equality[0], &equality[1], false)
        }
    }

    /// Returns an explanation of the propagation that came from the database.
    pub fn explain(&self, literal: &TNode) -> TrustNode {
        if let Some(pfee) = self.pfee() {
            // use the proof equality engine if it exists
            return pfee.explain(&Node::from(literal));
        }
        // otherwise, explain without proofs
        let exp = self.ee().mkExplainLit(literal);
        // no proof generator
        TrustNode::mkTrustPropExp(&Node::from(literal), &exp, None)
    }
}

impl ContextNotifyObj for SharedTermsDatabase {
    /// This method gets called on backtracks from the context manager.
    fn contextNotifyPop(&self) {
        self.backtrack();
    }
}
