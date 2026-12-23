//! Port of src/theory/theory.{h,cpp}.
//!
//! Theory declares virtual methods, so it is a trait whose members are in
//! `Theory_data`; its static functions (`theoryOf`, `isLeafOf`, `fullEffort`,
//! `expUsingCentralEqualityEngine`) are functions of `dyn Theory`
//! (docs/porting.md, "Inheritance and virtual methods"). The optional owner
//! of uninterpreted sorts defaults to THEORY_UF, and the optional mode to
//! THEORY_OF_TYPE_BASED.
//!
//! eikon: the theory owns the care graph it fills, where cvc5 points
//! `d_careGraph` at a local of its caller (docs/cvc5-changes.md, "A theory's
//! care graph points to a local of its caller"). `debugPrintFacts`, which
//! writes to the trace channel, is left out (tracing is not ported).
//!
//! The quantifiers engine, which the quantifiers theory owns, is a `Weak`.

use std::cell::{Cell, RefCell};
use std::collections::BTreeSet;
use std::fmt;
use std::rc::{Rc, Weak};

use crate::base::ostream::{endl, ostream};
use crate::base::pointer::Pointer;
use crate::context::cdlist::{CDList, const_iterator};
use crate::context::cdo::CDO;
use crate::expr::kind::{Kind, TypeConstant, kindToTheoryId, typeConstantToTheoryId};
use crate::expr::node::TNode;
use crate::expr::type_node::TypeNode;
use crate::options::TheoryOfMode;
use crate::options::base_options::OutputTag;
use crate::proof::proof_node_manager::ProofNodeManager;
use crate::proof::proof_rule_checker::ProofRuleChecker;
use crate::proof::trust_node::{TrustNode, TrustNodeKind};
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::assertion::Assertion;
use crate::theory::care_graph::{CareGraph, CarePair};
use crate::theory::decision_manager::DecisionManager;
use crate::theory::ee_setup_info::EeSetupInfo;
use crate::theory::output_channel::OutputChannel;
use crate::theory::quantifiers_engine::QuantifiersEngine;
use crate::theory::skolem_lemma::SkolemLemma;
use crate::theory::theory_id::*;
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::theory::theory_model::TheoryModel;
use crate::theory::theory_rewriter::TheoryRewriter;
use crate::theory::theory_state::TheoryState;
use crate::theory::trust_substitutions::TrustSubstitutionMap;
use crate::theory::uf::equality_engine::EqualityEngine;
use crate::theory::valuation::{EqualityStatus, EqualityStatus::*, Valuation};
use crate::util::resource_manager::Resource;
use crate::util::statistics_stats::{CodeTimer, TimerStat};
use crate::{Assert, Node, Unimplemented, Unreachable, stream};

/// Subclasses of Theory may add additional efforts.  DO NOT CHECK
/// equality with one of these values (e.g. if STANDARD xxx) but
/// rather use range checks (or use the helper functions below).
/// Normally we call QUICK_CHECK or STANDARD; at the leaves we call
/// with FULL_EFFORT.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
#[repr(u16)]
pub enum Effort {
    /// Standard effort where theory need not do anything
    EFFORT_STANDARD = 50,
    /// Full effort requires the theory make sure its assertions are
    /// satisfiable or not
    EFFORT_FULL = 100,
    /// Last call effort, called after theory combination has completed with
    /// no lemmas and a model is available.
    EFFORT_LAST_CALL = 200,
}

pub use Effort::*;

impl fmt::Display for Effort {
    fn fmt(&self, os: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EFFORT_STANDARD => write!(os, "EFFORT_STANDARD"),
            EFFORT_FULL => write!(os, "EFFORT_FULL"),
            EFFORT_LAST_CALL => write!(os, "EFFORT_LAST_CALL"),
        }
    }
}

/// Base class for T-solvers.  Abstract DPLL(T).
///
/// This is essentially an interface class.  The TheoryEngine has
/// pointers to Theory.  Note that only one specific Theory type (e.g.,
/// TheoryUF) can exist per NodeManager, because of how the
/// RegisteredAttr works.  (If you need multiple instances of the same
/// theory, you'll have to write a multiplexed theory that dispatches
/// all calls to them.)
///
/// NOTE: A Theory has a special way of being initialized. The owner of a Theory
/// is either:
///
/// (A) Using Theory as a standalone object, not associated with a TheoryEngine.
/// In this case, simply call the public initialization method
/// (Theory::finishInitStandalone).
///
/// (B) TheoryEngine, which determines how the Theory acts in accordance with
/// its theory combination policy. We require the following steps in order:
/// (B.1) Get information about whether the theory wishes to use an equality
/// eninge, and more specifically which equality engine notifications the Theory
/// would like to be notified of (Theory::needsEqualityEngine).
/// (B.2) Set the equality engine of the theory (Theory::setEqualityEngine),
/// which we refer to as the "official equality engine" of this Theory. The
/// equality engine passed to the theory must respect the contract(s) specified
/// by the equality engine setup information (EeSetupInfo) returned in the
/// previous step.
/// (B.3) Set the other required utilities including setQuantifiersEngine and
/// setDecisionManager.
/// (B.4) Call the private initialization method (Theory::finishInit).
///
/// Initialization of the second form happens during TheoryEngine::finishInit,
/// after the quantifiers engine and model objects have been set up.
pub trait Theory {
    fn Theory_data(&self) -> &Theory_data;

    /// Add (t1, t2) to the care graph
    fn addCarePair(&self, t1: &TNode, t2: &TNode) {
        let d = self.Theory_data();
        d.d_careGraph
            .borrow_mut()
            .insert(CarePair::new(t1, t2, d.d_id));
    }

    /// Assuming a is f(a1, ..., an) and b is f(b1, ..., bn), this method adds
    /// (ai, bi) to the care graph for each i where ai is not equal to bi.
    fn addCarePairArgs(&self, a: &TNode, b: &TNode) {
        let d = self.Theory_data();
        let ee = d.equalityEngine();
        Assert!(ee.is_some());
        let ee = ee.expect("care pairs without an equality engine");
        Assert!(a.hasOperator() && b.hasOperator());
        Assert!(a.getOperator() == b.getOperator());
        Assert!(a.getNumChildren() == b.getNumChildren());
        for k in 0..a.getNumChildren() {
            let x = &a[k];
            let y = &b[k];
            if ee.isTriggerTerm(x, d.d_id) && ee.isTriggerTerm(y, d.d_id) && !ee.areEqual(x, y) {
                let x_shared = ee.getTriggerTermRepresentative(x, d.d_id);
                let y_shared = ee.getTriggerTermRepresentative(y, d.d_id);
                self.addCarePair(&x_shared, &y_shared);
            }
        }
    }

    /// Process care pair arguments for a and b. By default, this calls the
    /// method above if a and b are not equal according to the equality engine
    /// of this theory.
    fn processCarePairArgs(&self, a: &TNode, b: &TNode) {
        // if a and b are already equal, we ignore this pair
        if self.Theory_data().theoryState().areEqual(a, b) {
            return;
        }
        // otherwise, we add pairs for each of their arguments
        self.addCarePairArgs(a, b);
    }

    /// Are care disequal? Return true if x and y are distinct constants, shared
    /// terms that are disequal according to the valuation, or otherwise
    /// disequal according to the equality engine of this theory.
    fn areCareDisequal(&self, x: &TNode, y: &TNode) -> bool {
        let d = self.Theory_data();
        let ee = d.equalityEngine();
        Assert!(ee.is_some());
        let ee = ee.expect("care pairs without an equality engine");
        Assert!(ee.hasTerm(x));
        Assert!(ee.hasTerm(y));
        Assert!(x != y);
        Assert!(!x.isConst() || !y.isConst());
        // first just check if they are disequal, which is sufficient for
        // non-shared terms.
        if ee.areDisequal(x, y, false) {
            return true;
        }
        // if we aren't shared, we are not disequal
        if !ee.isTriggerTerm(x, d.d_id) || !ee.isTriggerTerm(y, d.d_id) {
            return false;
        }
        // otherwise use getEqualityStatus to ask the appropriate theory whether
        // x and y are disequal.
        let x_shared = ee.getTriggerTermRepresentative(x, d.d_id);
        let y_shared = ee.getTriggerTermRepresentative(y, d.d_id);
        let eqStatus = d.d_valuation.getEqualityStatus(&x_shared, &y_shared);
        matches!(
            eqStatus,
            EQUALITY_FALSE_AND_PROPAGATED | EQUALITY_FALSE | EQUALITY_FALSE_IN_MODEL
        )
    }

    /// The function should compute the care graph over the shared terms.
    /// The default function returns all the pairs among the shared variables.
    fn computeCareGraph(&self) {
        let d = self.Theory_data();
        let state = d.theoryState();
        let sharedTerms = state.getSharedTerms();
        let ssize = sharedTerms.size();
        for i in 0..ssize {
            let a = sharedTerms.index(i).clone();
            let aType = a.getType(None);
            for j in i + 1..ssize {
                let b = sharedTerms.index(j).clone();
                if b.getType(None) != aType {
                    // We don't care about the terms of different types
                    continue;
                }
                match d.d_valuation.getEqualityStatus(&a, &b) {
                    EQUALITY_TRUE_AND_PROPAGATED | EQUALITY_FALSE_AND_PROPAGATED => {
                        // If we know about it, we should have propagated it, so we can skip
                    }
                    _ => {
                        // Let's split on it
                        self.addCarePair(&a, &b);
                    }
                }
            }
        }
    }

    /// Are proofs enabled?
    ///
    /// They are considered enabled if the ProofNodeManager is non-null.
    fn proofsEnabled(&self) -> bool {
        self.Theory_data()
            .base
            .env()
            .getProofNodeManager()
            .is_some()
    }

    fn printFacts(&self, os: &mut dyn ostream) {
        let d = self.Theory_data();
        let n = d.d_facts.size();
        for i in 0..n {
            let assertion = Node::from(&*d.d_facts.index(i));
            stream!(os, d.d_id, '[', i, ']', " ", assertion, "\n");
        }
    }

    //--------------------------------- private initialization
    /// Called to set the official equality engine. This should be done by
    /// TheoryEngine only.
    fn setEqualityEngine(&self, ee: Option<&Rc<EqualityEngine>>) {
        let d = self.Theory_data();
        // set the equality engine pointer
        *d.d_equalityEngine.borrow_mut() = ee.map(Rc::downgrade);
        if let Some(state) = d.theoryStateOpt() {
            state.setEqualityEngine(ee);
        }
        if let Some(im) = d.inferManagerOpt() {
            im.setEqualityEngine(ee);
        }
    }

    /// Called to set the quantifiers engine.
    fn setQuantifiersEngine(&self, qe: Option<&Rc<QuantifiersEngine>>) {
        // quantifiers engine may be null if not in quantified logic
        *self.Theory_data().d_quantEngine.borrow_mut() = qe.map(Rc::downgrade);
    }

    /// Called to set the decision manager.
    fn setDecisionManager(&self, dm: &Rc<DecisionManager>) {
        if let Some(im) = self.Theory_data().inferManagerOpt() {
            im.setDecisionManager(dm);
        }
    }

    /// Finish theory initialization.  At this point, options and the logic
    /// setting are final, the master equality engine and quantifiers
    /// engine (if any) are initialized, and the official equality engine of this
    /// theory has been assigned.  This base class implementation
    /// does nothing. This should be called by TheoryEngine only.
    fn finishInit(&self) {}
    //--------------------------------- end private initialization

    /// This method is called to notify a theory that the node n should
    /// be considered a "shared term" by this theory. This does anything
    /// theory-specific concerning the fact that n is now marked as a shared
    /// term, which is done in addition to explicitly storing n as a shared
    /// term and adding it as a trigger term in the equality engine of this
    /// class (see addSharedTerm).
    fn notifySharedTerm(&self, _n: &TNode) {
        // do nothing
    }

    /// Notify in conflict, called when a conflict clause is added to
    /// TheoryEngine by any theory (not necessarily this one). This signals that
    /// the theory should suspend what it is currently doing and wait for
    /// backtracking.
    fn notifyInConflict(&self) {
        if let Some(im) = self.Theory_data().inferManagerOpt() {
            im.notifyInConflict();
        }
    }

    //--------------------------------- initialization
    /// @return The theory rewriter associated with this theory.
    fn getTheoryRewriter(&self) -> Option<Rc<dyn TheoryRewriter>>;

    /// @return The proof checker associated with this theory.
    fn getProofChecker(&self) -> Option<Rc<dyn ProofRuleChecker>>;

    /// Returns true if this theory needs an equality engine for checking
    /// satisfiability.
    ///
    /// If this method returns true, then the equality engine manager will
    /// initialize its equality engine field via setEqualityEngine above during
    /// TheoryEngine::finishInit, prior to calling finishInit for this theory.
    ///
    /// Additionally, if this method returns true, then this method is required
    /// to update the argument esi with instructions for initializing and setting
    /// up notifications from its equality engine, which is commonly done with a
    /// notifications class (eq::EqualityEngineNotify).
    fn needsEqualityEngine(&self, _esi: &mut EeSetupInfo) -> bool {
        // by default, this theory does not use an (official) equality engine
        false
    }

    /// Finish theory initialization, standalone version. This is used to
    /// initialize this class if it is not associated with a theory engine.
    /// This allocates the official equality engine of this Theory and then
    /// calls the finishInit method above.
    fn finishInitStandalone(&self) {
        let mut esi = EeSetupInfo::default();
        if self.needsEqualityEngine(&mut esi) {
            let d = self.Theory_data();
            let env = d.base.env();
            // always associated with the same SAT context as the theory
            let ee = EqualityEngine::new(
                &env,
                &d.base.context(),
                &esi.d_name,
                esi.d_notify.as_ref(),
                esi.d_constantsAreTriggers,
                true,
            );
            *d.d_allocEqualityEngine.borrow_mut() = Some(ee.clone());
            // use it as the official equality engine
            self.setEqualityEngine(Some(&ee));
        }
        self.finishInit();
    }
    //--------------------------------- end initialization

    /// Checks if the node is a leaf node of this theory.
    fn isLeaf(&self, node: &TNode) -> bool {
        // variables have 0 children thus theoryOf is not impacted by whether
        // node is a Boolean term skolem.
        let d = self.Theory_data();
        node.getNumChildren() == 0
            || <dyn Theory>::theoryOf_node(node, Some(d.theoryOfMode()), None) != d.d_id
    }

    /// Returns true if the assertFact queue is empty
    fn done(&self) -> bool {
        let d = self.Theory_data();
        *d.d_factsHead.get() as usize == d.d_facts.size()
    }

    /// Get the id for this Theory.
    fn getId(&self) -> TheoryId {
        self.Theory_data().d_id
    }

    /// Get the output channel associated to this theory.
    fn getOutputChannel(&self) -> Rc<dyn OutputChannel> {
        self.Theory_data().d_out.get()
    }

    /// Get the valuation associated to this theory.
    fn getValuation(&self) -> &Valuation {
        &self.Theory_data().d_valuation
    }

    /// Get the equality engine being used by this theory.
    fn getEqualityEngine(&self) -> Option<Rc<EqualityEngine>> {
        // get the assigned equality engine, which is a pointer stored in this class
        self.Theory_data().equalityEngine()
    }

    /// Get the quantifiers engine associated to this theory.
    fn getQuantifiersEngine(&self) -> Option<Rc<QuantifiersEngine>> {
        self.Theory_data()
            .d_quantEngine
            .borrow()
            .as_ref()
            .map(Pointer::get)
    }

    /// @return The theory state associated with this theory.
    fn getTheoryState(&self) -> Option<Rc<dyn TheoryState>> {
        self.Theory_data().theoryStateOpt()
    }

    /// @return The theory inference manager associated with this theory.
    fn getInferenceManager(&self) -> Option<Rc<dyn TheoryInferenceManager>> {
        self.Theory_data().inferManagerOpt()
    }

    /// Pre-register a term.  Done one time for a Node per SAT context level.
    fn preRegisterTerm(&self, _node: &TNode) {}

    /// Assert a fact in the current context.
    fn assertFact(&self, assertion: &TNode, isPreregistered: bool) {
        if self.Theory_data().d_outputTheoryEvents {
            self.printAssertEvent(assertion);
        }
        self.Theory_data()
            .d_facts
            .push_back(&Assertion::new(assertion, isPreregistered));
    }

    /// Add shared term to the theory.
    fn addSharedTerm(&self, n: &TNode) {
        let d = self.Theory_data();
        if let Some(state) = d.theoryStateOpt() {
            state.addSharedTerm(n);
        }
        // now call theory-specific method notifySharedTerm
        self.notifySharedTerm(n);
        // if we have an equality engine, add the trigger term
        if let Some(ee) = d.equalityEngine() {
            ee.addTriggerTerm(n, d.d_id);
        }
    }

    /// Return the current theory care graph. Theories should overload
    /// computeCareGraph to do the actual computation, and use addCarePair to add
    /// pairs to the care graph.
    fn getCareGraph(&self, careGraph: &mut CareGraph) {
        let d = self.Theory_data();
        let _computeCareGraphTime = CodeTimer::new(&d.d_computeCareGraphTime, None);
        d.d_careGraph.borrow_mut().clear();
        self.computeCareGraph();
        careGraph.extend(d.d_careGraph.borrow().iter().cloned());
    }

    /// Return the status of two terms in the current context. Should be
    /// implemented in sub-theories to enable more efficient theory-combination.
    fn getEqualityStatus(&self, a: &TNode, b: &TNode) -> EqualityStatus {
        // if not using an equality engine, then by default we don't know the status
        let Some(ee) = self.Theory_data().equalityEngine() else {
            return EQUALITY_UNKNOWN;
        };
        Assert!(ee.hasTerm(a) && ee.hasTerm(b));

        // Check for equality (simplest)
        if ee.areEqual(a, b) {
            // The terms are implied to be equal
            return EQUALITY_TRUE;
        }

        // Check for disequality
        if ee.areDisequal(a, b, false) {
            // The terms are implied to be dis-equal
            return EQUALITY_FALSE;
        }

        // All other terms are unknown, which is conservative. A theory may override
        // this method if it knows more information.
        EQUALITY_UNKNOWN
    }

    /// Return the candidate model value of the give shared term (or null if not
    /// available). A candidate model value is one computed at full effort,
    /// prior to running theory combination and final model construction.
    /// Typically only non-parametric theories are able to implement this method,
    /// since model construction for parametric theories involves running final
    /// model construction.
    fn getCandidateModelValue(&self, _var: &TNode) -> Node {
        Node::null()
    }

    /// T-propagate new literal assignments in the current context.
    fn propagate(&self, _level: Effort) {}

    /// Return an explanation for the literal represented by parameter n
    /// (which was previously propagated by this theory).
    fn explain(&self, _n: &TNode) -> TrustNode {
        Unimplemented!(
            "Theory {} propagated a node but doesn't implement the Theory::explain() interface!",
            self.identify()
        )
    }

    /// Print the assert event for -o theory-events.
    fn printAssertEvent(&self, assertion: &TNode) {
        let d = self.Theory_data();
        let out = d.base.output(OutputTag::THEORY_EVENTS);
        let out = &mut *out.borrow_mut();
        stream!(
            out,
            "(assert ",
            d.base.context().getLevel(),
            " ",
            d.d_id,
            " ",
            assertion,
            ")",
            endl
        );
    }

    //--------------------------------- check
    /// Does this theory wish to be called to check at last call effort? This is
    /// the case for any theory that wishes to run when a model is available.
    fn needsCheckLastEffort(&self) -> bool {
        false
    }

    /// Check the current assignment's consistency.
    ///
    /// An implementation of check() is required to either:
    /// - return a conflict on the output channel,
    /// - be interrupted,
    /// - throw an exception
    /// - or call get() until done() is true.
    ///
    /// The standard method for check consists of a loop that processes the
    /// entire fact queue when preCheck returns false. It makes four
    /// theory-specific callbacks, (preCheck, postCheck, preNotifyFact,
    /// notifyFact) as described below. It asserts each fact to the official
    /// equality engine when preNotifyFact returns false.
    ///
    /// Theories that use this check method must use an official theory
    /// state object (d_theoryState).
    fn check(&self, level: Effort) {
        let d = self.Theory_data();
        if d.d_outputTheoryEvents {
            let out = d.base.output(OutputTag::THEORY_EVENTS);
            let out = &mut *out.borrow_mut();
            stream!(
                out,
                "(check ",
                d.base.context().getLevel(),
                " ",
                d.d_id,
                " ",
                level,
                ")",
                endl
            );
        }
        // see if we are already done (as an optimization)
        if d.d_checkEarlyExit.get() && self.done() && level < EFFORT_FULL {
            return;
        }
        let state = d.theoryState();
        // standard calls for resource, stats
        d.d_out.get().spendResource(Resource::TheoryCheckStep);
        let _checkTimer = CodeTimer::new(&d.d_checkTime, None);
        // pre-check at level
        if self.preCheck(level) {
            // check aborted for a theory-specific reason
            return;
        }
        // process the pending fact queue
        while !self.done() && !state.isInConflict() {
            // Get the next assertion from the fact queue
            let assertion = self.get();
            let fact = TNode::from(&assertion.d_assertion);
            let polarity = fact.getKind() != Kind::NOT;
            let atom = if polarity {
                fact.clone()
            } else {
                fact[0].clone()
            };
            // call the pre-notify method
            if self.preNotifyFact(&atom, polarity, &fact, assertion.d_isPreregistered, false) {
                // handled in theory-specific way that doesn't involve equality engine
                continue;
            }
            // Theories that don't have an equality engine should always return true
            // for preNotifyFact
            let ee = d.equalityEngine();
            Assert!(ee.is_some());
            let ee = ee.expect("a fact for a theory without an equality engine");
            // assert to the equality engine
            if atom.getKind() == Kind::EQUAL {
                ee.assertEquality(&atom, polarity, &fact);
            } else {
                ee.assertPredicate(&atom, polarity, &fact);
            }
            // notify the theory of the new fact, which is not internal
            self.notifyFact(&atom, polarity, &fact, false);
        }
        // post-check at level
        self.postCheck(level);
    }

    /// Pre-check, called before the fact queue of the theory is processed.
    /// If this method returns false, then the theory will process its fact
    /// queue. If this method returns true, then the theory has indicated
    /// its check method should finish immediately.
    fn preCheck(&self, _level: Effort) -> bool {
        false
    }

    /// Post-check, called after the fact queue of the theory is processed.
    fn postCheck(&self, _level: Effort) {}

    /// Pre-notify fact, return true if the theory processed it. If this
    /// method returns false, then the atom will be added to the equality engine
    /// of the theory and notifyFact will be called with isInternal=false.
    ///
    /// Theories that implement check but do not use official equality
    /// engines should always return true for this method.
    ///
    /// @param atom The atom
    /// @param polarity Its polarity
    /// @param fact The original literal that was asserted
    /// @param isPrereg Whether the assertion is preregistered
    /// @param isInternal Whether the origin of the fact was internal. If this
    /// is false, the fact was asserted via the fact queue of the theory.
    /// @return true if the theory completely processed this fact, i.e. it does
    /// not need to assert the fact to its equality engine.
    fn preNotifyFact(
        &self,
        _atom: &TNode,
        _pol: bool,
        _fact: &TNode,
        _isPrereg: bool,
        _isInternal: bool,
    ) -> bool {
        false
    }

    /// Notify fact, called immediately after the fact was pushed into the
    /// equality engine.
    ///
    /// @param atom The atom
    /// @param polarity Its polarity
    /// @param fact The original literal that was asserted.
    /// @param isInternal Whether the origin of the fact was internal. If this
    /// is false, the fact was asserted via the fact queue of the theory.
    fn notifyFact(&self, _atom: &TNode, _pol: bool, _fact: &TNode, _isInternal: bool) {}
    //--------------------------------- end check

    //--------------------------------- collect model info
    /// Get all relevant information in this theory regarding the current
    /// model.  This should be called after a call to check( FULL_EFFORT )
    /// for all theories with no conflicts and no lemmas added.
    ///
    /// This method returns true if and only if the equality engine of m is
    /// consistent as a result of this call.
    ///
    /// The standard method for collectModelInfo computes the relevant terms,
    /// asserts the theory's equality engine to the model (if necessary) and
    /// then calls computeModelValues.
    ///
    /// TODO (project #39): this method should be non-virtual, once all theories
    /// conform to the new standard, delete, move to model manager distributed.
    fn collectModelInfo(&self, m: &dyn TheoryModel, termSet: &BTreeSet<Node>) -> bool {
        // if we are using an equality engine, assert it to the model
        if let Some(ee) = self.Theory_data().equalityEngine()
            && !termSet.is_empty()
            && !m.assertEqualityEngine(&ee, Some(termSet))
        {
            return false;
        }
        // now, collect theory-specific value assigments
        self.collectModelValues(m, termSet)
    }

    /// Compute terms that are not necessarily part of the assertions or
    /// shared terms that should be considered relevant, add them to termSet.
    fn computeRelevantTerms(&self, _termSet: &mut BTreeSet<Node>) {
        // by default, there are no additional relevant terms
    }

    /// Collect asserted terms for this theory and add them to  termSet.
    ///
    /// @param termSet The set to add terms to
    /// @param includeShared Whether to include the shared terms of the theory
    /// @param irrKind The kinds
    fn collectAssertedTerms(
        &self,
        termSet: &mut BTreeSet<Node>,
        includeShared: bool,
        irrKinds: &BTreeSet<Kind>,
    ) {
        let d = self.Theory_data();
        // Collect all terms appearing in assertions
        let facts: Vec<Node> = d.d_facts.begin().map(|a| Node::from(&*a)).collect();
        for assertion in &facts {
            self.collectTerms(assertion, termSet, irrKinds);
        }

        if includeShared {
            let state = d.theoryState();
            // Add terms that are shared terms
            let shared: Vec<TNode> = state.shared_terms_begin().map(|t| t.clone()).collect();
            for t in &shared {
                self.collectTerms(t, termSet, irrKinds);
            }
        }
    }

    /// Same as above, using the irrelevant model kinds for irrKinds.
    fn collectAssertedTermsForModel(
        &self,
        termSet: &mut BTreeSet<Node>,
        includeShared: Option<bool>,
    ) {
        let includeShared = includeShared.unwrap_or(true);
        // use the irrelevant model kinds from the theory state
        let model = self
            .Theory_data()
            .theoryState()
            .getModel()
            .expect("a theory state without a model");
        let irrKinds = model.getIrrelevantKinds().clone();
        self.collectAssertedTerms(termSet, includeShared, &irrKinds);
    }

    /// Helper function for collectAssertedTerms, adds all subterms
    /// belonging to this theory to termSet.
    fn collectTerms(&self, n: &TNode, termSet: &mut BTreeSet<Node>, irrKinds: &BTreeSet<Kind>) {
        let d = self.Theory_data();
        let env = d.base.env();
        let mut visit: Vec<TNode> = Vec::new();
        visit.push(n.clone());
        while let Some(cur) = visit.pop() {
            let curNode = Node::from(&cur);
            if termSet.contains(&curNode) {
                // already visited
                continue;
            }
            let k = cur.getKind();
            // only add to term set if a relevant kind
            if !irrKinds.contains(&k) {
                termSet.insert(curNode);
            }
            // traverse owned terms, don't go under quantifiers
            if (k == Kind::NOT || k == Kind::EQUAL || env.theoryOf_node(&cur) == d.d_id)
                && !cur.isClosure()
            {
                visit.extend(cur.begin().cloned());
            }
        }
    }

    /// Collect model values, after equality information is added to the model.
    /// The argument termSet is the set of relevant terms returned by
    /// computeRelevantTerms.
    fn collectModelValues(&self, _m: &dyn TheoryModel, _termSet: &BTreeSet<Node>) -> bool {
        true
    }

    /// if theories want to do something with model after building, do it here
    fn postProcessModel(&self, _m: &dyn TheoryModel) {}
    //--------------------------------- end collect model info

    //--------------------------------- preprocessing
    /// Statically learn from assertion "in," which has been asserted
    /// true at the top level.
    fn ppStaticLearn(&self, _in: &TNode, _learned: &mut Vec<TrustNode>) {}

    /// Given a literal and its proof generator (encapsulated by trust node tin),
    /// add the solved substitutions to the map, if any. The method should return
    /// true if the literal can be safely removed from the input problem.
    ///
    /// Note that tin has trust node kind LEMMA. Its proof generator should be
    /// taken into account when adding a substitution to outSubstitutions when
    /// proofs are enabled.
    ///
    /// @param tin The literal and its proof generator.
    /// @param outSubstitutions The substitution map to add to, if applicable.
    /// @return true iff the literal can be removed from the input, e.g. when
    /// the substitution it entails is added to outSubstitutions.
    fn ppAssert(&self, tin: &TrustNode, outSubstitutions: &TrustSubstitutionMap) -> bool {
        Theory_ppAssert(self, tin, outSubstitutions)
    }

    /// Given a term of the theory coming from the input formula or
    /// from a lemma generated during solving, this method can be overridden in a
    /// theory implementation to rewrite the term into an equivalent form.
    ///
    /// This method returns a TrustNode of kind TrustNodeKind::REWRITE, which
    /// carries information about the proof generator for the rewrite, which can
    /// be the null TrustNode if n is unchanged.
    ///
    /// Notice this method is only in theory preprocessing. It is called on all
    /// (non-equality) terms n that occur in the input formula or in lemmas. We
    /// do not pass equality terms to this method, since they should never be
    /// preprocessed in lemmas. Instead, equalities may be prepreocessed in
    /// the ppStaticRewrite method below.
    ///
    /// @param n the node to preprocess-rewrite.
    /// @param lems a set of lemmas that should be added as a consequence of
    /// preprocessing n. These are in the form of "skolem lemmas". For example,
    /// calling this method on (div x n), we return a trust node proving:
    ///   (= (div x n) k_div)
    /// for fresh skolem k, and add the skolem lemma for k that indicates that
    /// it is the division of x and n.
    ///
    /// Note that ppRewrite should not return WITNESS terms, since the internal
    /// calculus works in "original forms" and not "witness forms".
    fn ppRewrite(&self, _n: &TNode, _lems: &mut Vec<SkolemLemma>) -> TrustNode {
        TrustNode::null()
    }

    /// Similar to the above method, given a term of the theory coming from the
    /// input formula, this method can be overridden in a theory implementation to
    /// rewrite the term into an equivalent form. This method returns a TrustNode
    /// of kind TrustNodeKind::REWRITE, as in ppRewrite.
    ///
    /// Notice this method is used in the "static preprocess rewrite"
    /// preprocessing pass, where n is a term from the input formula.
    /// It is not called on lemmas generated during solving.
    ///
    /// @param n the node to preprocess-rewrite.
    ///
    /// Note that ppRewrite should not return WITNESS terms, since the internal
    /// calculus works in "original forms" and not "witness forms".
    fn ppStaticRewrite(&self, _n: &TNode) -> TrustNode {
        TrustNode::null()
    }

    /// Notify preprocessed assertions. Called on new assertions after
    /// preprocessing before they are asserted to theory engine.
    fn ppNotifyAssertions(&self, _assertions: &[Node]) {}
    //--------------------------------- end preprocessing

    /// A Theory is called with presolve exactly one time per user
    /// check-sat.  presolve() is called after preregistration,
    /// rewriting, and Boolean propagation, (other theories'
    /// propagation?), but the notified Theory has not yet had its
    /// check() or propagate() method called.  A Theory may empty its
    /// assertFact() queue using get().  A Theory can raise conflicts,
    /// add lemmas, and propagate literals during presolve().
    ///
    /// NOTE: The presolve property must be added to the kinds file for
    /// the theory.
    fn presolve(&self) {}

    /// Notification sent to the theory wheneven the search restarts.
    /// Serves as a good time to do some clean-up work, and you can
    /// assume you're at DL 0 for the purposes of Contexts.  This function
    /// should not use the output channel.
    fn notifyRestart(&self) {}

    /// Identify this theory (for debugging, dynamic configuration,
    /// etc..)
    fn identify(&self) -> String;

    /// Provides access to the facts queue, primarily intended for theory
    /// debugging purposes.
    ///
    /// @return the iterator to the beginning of the fact queue
    fn facts_begin(&self) -> const_iterator<'_, Assertion> {
        self.Theory_data().d_facts.begin()
    }

    /// Whether facts have been asserted to this theory.
    ///
    /// @return true iff facts have been asserted to this theory.
    fn hasFacts(&self) -> bool {
        !self.Theory_data().d_facts.empty()
    }

    /// Return total number of facts asserted to this theory
    fn numAssertions(&self) -> usize {
        self.Theory_data().d_facts.size()
    }

    /// This allows the theory to be queried for whether a literal, lit, is
    /// entailed by the theory.  This returns a pair of a Boolean and a node E.
    ///
    /// If the Boolean is true, then E is a formula that entails lit and E is
    /// propositionally entailed by the assertions to the theory.
    ///
    /// If the Boolean is false, it is "unknown" if lit is entailed and E may be
    /// any node.
    ///
    /// The literal lit is either an atom a or (not a), which must belong to the
    /// theory: There is some TheoryOfMode m s.t. Theory::theoryOf(m, a) ==
    /// this->getId().
    ///
    /// There are NO assumptions that a or the subterms of a have been
    /// preprocessed in any form.  This includes ppRewrite, rewriting,
    /// preregistering, registering, definition expansion or ITE removal!
    ///
    /// Theories are free to limit the amount of effort they use and so may
    /// always opt to return "unknown".  Both "unknown" and "not entailed",
    /// may return for E a non-boolean Node (e.g. Node::null()).  (There is no
    /// explicit output for the negation of lit is entailed.)
    ///
    /// If lit is theory valid, the return result may be the Boolean constant
    /// true for E.
    ///
    /// If lit is entailed by multiple assertions on the theory's getFact()
    /// queue, a_1, a_2, ... and a_k, this may return E=(and a_1 a_2 ... a_k) or
    /// another theory entailed explanation E=(and (and a_1 a_2) (and a3 a_4) ...
    /// a_k)
    ///
    /// If lit is entailed by a single assertion on the theory's getFact()
    /// queue, say a, this may return E=a.
    ///
    /// The theory may always return false!
    ///
    /// Theories may not touch their output stream during an entailment check.
    ///
    /// @param  lit     a literal belonging to the theory.
    /// @return         a pair <b,E> s.t. if b is true, then a formula E such
    /// that E |= lit in the theory.
    fn entailmentCheck(&self, _lit: &TNode) -> (bool, Node) {
        (false, Node::null())
    }

    /// Returns the next assertion in the assertFact() queue.
    ///
    /// @return the next assertion in the assertFact() queue
    fn get(&self) -> Assertion {
        Assert!(
            !self.done(),
            "Theory::get() called with assertion queue empty!"
        );
        let d = self.Theory_data();
        // Get the assertion
        let head = *d.d_factsHead.get();
        let fact = d.d_facts.index(head as usize).clone();
        d.d_factsHead.set(&(head + 1));
        fact
    }
}

/// `Theory::ppAssert`, which overrides call (TheoryBool's).
pub fn Theory_ppAssert<T: Theory + ?Sized>(
    this: &T,
    tin: &TrustNode,
    outSubstitutions: &TrustSubstitutionMap,
) -> bool {
    Assert!(tin.getKind() == TrustNodeKind::LEMMA);
    let inNode = tin.getNode();
    let d = this.Theory_data();
    if inNode.getKind() == Kind::EQUAL {
        // (and (= x t) phi) can be replaced by phi[x/t] if
        // 1) x is a variable
        // 2) x is not in the term t
        // 3) x : T and t : S, then S <: T
        if inNode[0].isVar() && d.d_valuation.isLegalElimination(&inNode[0], &inNode[1]) {
            outSubstitutions.addSubstitutionSolved(&inNode[0], &inNode[1], tin);
            return true;
        }
        if inNode[1].isVar() && d.d_valuation.isLegalElimination(&inNode[1], &inNode[0]) {
            outSubstitutions.addSubstitutionSolved(&inNode[1], &inNode[0], tin);
            return true;
        }
    }
    false
}

impl dyn Theory {
    /// Return the ID of the theory responsible for the given type.
    pub fn theoryOf(typeNode: &TypeNode, usortOwner: Option<TheoryId>) -> TheoryId {
        let id = if typeNode.getKind() == Kind::TYPE_CONSTANT {
            typeConstantToTheoryId(*typeNode.getConst::<TypeConstant>())
        } else {
            kindToTheoryId(typeNode.getKind())
        };
        if id == THEORY_BUILTIN {
            usortOwner.unwrap_or(THEORY_UF)
        } else {
            id
        }
    }

    /// Returns the ID of the theory responsible for the given node.
    ///
    /// Note this method does not take into account "Boolean term skolem".
    /// Boolean term skolems always belong to THEORY_UF. This case is handled in
    /// Env::theoryOf.
    ///
    /// @param node The node in question.
    /// @param mode The theoryof mode, which impacts which theory owns e.g.
    /// variables.
    /// @param usortOwner The theory that owns uninterpreted sorts.
    /// @return The theory that owns node.
    pub fn theoryOf_node(
        node: &TNode,
        mode: Option<TheoryOfMode>,
        usortOwner: Option<TheoryId>,
    ) -> TheoryId {
        match mode.unwrap_or(TheoryOfMode::THEORY_OF_TYPE_BASED) {
            TheoryOfMode::THEORY_OF_TYPE_BASED => {
                // Constants, variables, 0-ary constructors
                if node.isVar() {
                    Self::theoryOf(&node.getType(None), usortOwner)
                } else if node.getKind() == Kind::EQUAL {
                    // Equality is owned by the theory that owns the domain
                    Self::theoryOf(&node[0].getType(None), usortOwner)
                } else {
                    // Regular nodes are owned by the kind. Notice that constants are a
                    // special case here, where the theory of the kind of a constant
                    // always coincides with the type of that constant.
                    kindToTheoryId(node.getKind())
                }
            }
            TheoryOfMode::THEORY_OF_TERM_BASED => {
                // Variables
                if node.isVar() {
                    if Self::theoryOf(&node.getType(None), usortOwner) != THEORY_BOOL {
                        // We treat the variables as uninterpreted
                        THEORY_UF
                    } else {
                        // Other Boolean variables are Bool
                        THEORY_BOOL
                    }
                } else if node.getKind() == Kind::EQUAL {
                    // Equality
                    let l = &node[0];
                    let r = &node[1];
                    let ltype = l.getType(None);
                    let rtype = r.getType(None);
                    // If the types are different, we must assign based on type due
                    // to handling subtypes (limited to arithmetic). Also, if we are
                    // a Boolean equality, we must assign THEORY_BOOL.
                    if ltype != rtype || ltype.isBoolean() {
                        return Self::theoryOf(&ltype, usortOwner);
                    }
                    // If both sides belong to the same theory the choice is easy
                    let T1 = Self::theoryOf_node(l, mode, usortOwner);
                    let T2 = Self::theoryOf_node(r, mode, usortOwner);
                    if T1 == T2 {
                        return T1;
                    }
                    let T3 = Self::theoryOf(&ltype, usortOwner);
                    // This is a case of
                    // * x*y = f(z) -> UF
                    // * x = c      -> UF
                    // * f(x) = read(a, y) -> either UF or ARRAY
                    // at least one of the theories has to be parametric, i.e. theory
                    // of the type is different from the theory of the term
                    if T1 == T3 {
                        T2
                    } else if T2 == T3 || T1 < T2 {
                        // If both are parametric, we take the smaller one (arbitrary)
                        T1
                    } else {
                        T2
                    }
                } else {
                    // Regular nodes are owned by the kind, which includes constants as a
                    // special case.
                    kindToTheoryId(node.getKind())
                }
            }
        }
    }

    /// Checks if the node is a leaf node of a theory.
    pub fn isLeafOf(node: &TNode, theoryId: TheoryId, mode: Option<TheoryOfMode>) -> bool {
        // variables have 0 children thus theoryOf is not impacted by whether
        // node is a Boolean term skolem.
        node.getNumChildren() == 0 || Self::theoryOf_node(node, mode, None) != theoryId
    }

    pub fn fullEffort(e: Effort) -> bool {
        e == EFFORT_FULL
    }

    /// Return true if this theory explains and propagates via central equality
    /// engine only when the theory uses the central equality engine.
    pub fn expUsingCentralEqualityEngine(id: TheoryId) -> bool {
        id != THEORY_ARITH && id != THEORY_ARRAYS
    }
}

impl fmt::Display for dyn Theory {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out, "{}", self.identify())
    }
}

pub struct Theory_data {
    pub(crate) base: EnvObj,
    /// Name of this theory instance. Along with the TheoryId this should
    /// provide an unique string identifier for each instance of a Theory class.
    /// We need this to ensure unique statistics names over multiple theory
    /// instances.
    pub(crate) d_instanceName: String,

    // === STATISTICS ===
    /// time spent in check calls
    pub(crate) d_checkTime: TimerStat,
    /// time spent in theory combination
    pub(crate) d_computeCareGraphTime: TimerStat,

    /// The output channel for the Theory.
    pub(crate) d_out: Weak<dyn OutputChannel>,
    /// The valuation proxy for the Theory to communicate back with the
    /// theory engine (and other theories).
    pub(crate) d_valuation: Valuation,
    /// Pointer to the official equality engine of this theory, which is owned by
    /// the equality engine manager of TheoryEngine.
    pub(crate) d_equalityEngine: RefCell<Option<Weak<EqualityEngine>>>,
    /// The official equality engine, if we allocated it.
    pub(crate) d_allocEqualityEngine: RefCell<Option<Rc<EqualityEngine>>>,
    /// The theory state, which contains contexts, valuation, and equality
    /// engine. Notice the theory is responsible for memory management of this
    /// class.
    pub(crate) d_theoryState: RefCell<Option<Weak<dyn TheoryState>>>,
    /// The theory inference manager. This is a wrapper around the equality
    /// engine and the output channel. It ensures that the output channel and
    /// the equality engine are used properly.
    pub(crate) d_inferManager: RefCell<Option<Weak<dyn TheoryInferenceManager>>>,

    /// Pointer to the quantifiers engine (or NULL, if quantifiers are not
    /// supported or not enabled). Not owned by the theory.
    pub(crate) d_quantEngine: RefCell<Option<Weak<QuantifiersEngine>>>,

    /// Pointer to proof node manager
    // eikon: in cvc5 only TheoryQuantifiers reads it, to give it to the
    // quantifiers engine, which never reads it (src/theory/quantifiers_engine.rs),
    // so nothing reads it here.
    #[allow(dead_code)]
    pub(crate) d_pnm: Option<Weak<ProofNodeManager>>,
    /// Whether we can exit early from check at standard effort if no facts are
    /// asserted.
    pub(crate) d_checkEarlyExit: Cell<bool>,
    /// Whether -o theory-events is on, cached since assertFact is hot.
    pub(crate) d_outputTheoryEvents: bool,

    /// An integer identifying the type of the theory.
    d_id: TheoryId,
    /// The assertFact() queue.
    ///
    /// These can not be TNodes as some atoms (such as equalities) are sent
    /// across theories without being stored in a global map.
    d_facts: CDList<Assertion>,
    /// Index into the head of the facts list
    d_factsHead: CDO<u32>,
    /// The care graph the theory will use during combination.
    d_careGraph: RefCell<CareGraph>,
}

impl Theory_data {
    /// Construct a Theory.
    ///
    /// The pair <id, instance> is assumed to uniquely identify this Theory
    /// w.r.t. the SolverEngine.
    pub fn new(
        id: TheoryId,
        env: &Rc<Env>,
        out: &Rc<dyn OutputChannel>,
        valuation: &Valuation,
        name: Option<&str>,
    ) -> Self {
        let name = name.unwrap_or("");
        let base = EnvObj::new(env);
        let sr = base.statisticsRegistry();
        let context = env.getContext();
        Self {
            d_instanceName: name.to_owned(),
            d_checkTime: sr.registerTimer(&format!("{}{name}checkTime", getStatsPrefix(id)), None),
            d_computeCareGraphTime: sr.registerTimer(
                &format!("{}{name}computeCareGraphTime", getStatsPrefix(id)),
                None,
            ),
            d_out: Rc::downgrade(out),
            d_valuation: valuation.clone(),
            d_equalityEngine: RefCell::new(None),
            d_allocEqualityEngine: RefCell::new(None),
            d_theoryState: RefCell::new(None),
            d_inferManager: RefCell::new(None),
            d_quantEngine: RefCell::new(None),
            d_pnm: if env.isTheoryProofProducing() {
                env.getProofNodeManager().as_ref().map(Rc::downgrade)
            } else {
                None
            },
            d_checkEarlyExit: Cell::new(true),
            d_outputTheoryEvents: base.isOutputOn(OutputTag::THEORY_EVENTS),
            d_id: id,
            d_facts: CDList::new(&context, None, None),
            d_factsHead: CDO::new(&context, Some(&0)),
            d_careGraph: RefCell::new(CareGraph::new()),
            base,
        }
    }

    /// eikon: `d_theoryState = &d_state`, which a derived class does in its
    /// constructor; here once it holds the state in an `Rc`.
    pub fn setTheoryState(&self, state: Weak<dyn TheoryState>) {
        *self.d_theoryState.borrow_mut() = Some(state);
    }

    /// eikon: `d_inferManager = &d_im`, as above.
    pub fn setInferenceManager(&self, im: Weak<dyn TheoryInferenceManager>) {
        *self.d_inferManager.borrow_mut() = Some(im);
    }

    pub(crate) fn equalityEngine(&self) -> Option<Rc<EqualityEngine>> {
        self.d_equalityEngine.borrow().as_ref().map(Pointer::get)
    }

    /// The equality engine, which must have been set: cvc5 dereferences
    /// `d_equalityEngine` where the theory knows it has one.
    pub(crate) fn ee(&self) -> Rc<EqualityEngine> {
        let ee = self.equalityEngine();
        Assert!(ee.is_some());
        ee.expect("a theory without an equality engine")
    }

    pub(crate) fn theoryStateOpt(&self) -> Option<Rc<dyn TheoryState>> {
        self.d_theoryState.borrow().as_ref().map(Pointer::get)
    }

    /// The theory state, which must have been set.
    pub(crate) fn theoryState(&self) -> Rc<dyn TheoryState> {
        let state = self.theoryStateOpt();
        Assert!(state.is_some());
        state.expect("a theory without a theory state")
    }

    pub(crate) fn inferManagerOpt(&self) -> Option<Rc<dyn TheoryInferenceManager>> {
        self.d_inferManager.borrow().as_ref().map(Pointer::get)
    }

    fn theoryOfMode(&self) -> TheoryOfMode {
        self.base.options().borrow().theory().theoryOfMode
    }
}

// `operator<<(std::ostream&, Theory::Effort)` ends in `default: Unreachable()`,
// which an exhaustive match leaves no room for.
#[allow(dead_code)]
fn unreachableEffort() -> ! {
    Unreachable!()
}
