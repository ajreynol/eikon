//! Port of src/theory/valuation.{h,cpp}.
//!
//! Not yet ported, as what it reaches is not: `getSortInference` (sort
//! inference).
//!
//! eikon: `factsBegin` and `factsEnd`, a pair of iterators into the facts of
//! a theory, are one method, `facts`, which copies them: an iterator borrows
//! the theory it reads, which the engine lends only for the call.

use std::fmt;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::options::TheoryOfMode;
use crate::theory::assertion::Assertion;
use crate::theory::theory_engine::TheoryEngine;
use crate::theory::theory_id::TheoryId;
use crate::theory::theory_model::TheoryModel;
use crate::{Assert, Kind, Node, TNode};

/// The status of an equality in the current context.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EqualityStatus {
    /// The equality is known to be true and has been propagated
    EQUALITY_TRUE_AND_PROPAGATED,
    /// The equality is known to be false and has been propagated
    EQUALITY_FALSE_AND_PROPAGATED,
    /// The equality is known to be true
    EQUALITY_TRUE,
    /// The equality is known to be false
    EQUALITY_FALSE,
    /// The equality is not known, but is true in the current model
    EQUALITY_TRUE_IN_MODEL,
    /// The equality is not known, but is false in the current model
    EQUALITY_FALSE_IN_MODEL,
    /// The equality is completely unknown
    EQUALITY_UNKNOWN,
}

pub use EqualityStatus::*;

impl fmt::Display for EqualityStatus {
    fn fmt(&self, os: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EQUALITY_TRUE_AND_PROPAGATED => write!(os, "EQUALITY_TRUE_AND_PROPAGATED"),
            EQUALITY_FALSE_AND_PROPAGATED => write!(os, "EQUALITY_FALSE_AND_PROPAGATED"),
            EQUALITY_TRUE => write!(os, "EQUALITY_TRUE"),
            EQUALITY_FALSE => write!(os, "EQUALITY_FALSE"),
            EQUALITY_TRUE_IN_MODEL => write!(os, "EQUALITY_TRUE_IN_MODEL"),
            EQUALITY_FALSE_IN_MODEL => write!(os, "EQUALITY_FALSE_IN_MODEL"),
            EQUALITY_UNKNOWN => write!(os, "EQUALITY_UNKNOWN"),
        }
    }
}

/// Returns true if the two statuses are compatible, i.e. both TRUE
/// or both FALSE (regardless of inmodel/propagation).
pub fn equalityStatusCompatible(s1: EqualityStatus, s2: EqualityStatus) -> bool {
    match s1 {
        EQUALITY_TRUE | EQUALITY_TRUE_IN_MODEL | EQUALITY_TRUE_AND_PROPAGATED => {
            matches!(
                s2,
                EQUALITY_TRUE | EQUALITY_TRUE_IN_MODEL | EQUALITY_TRUE_AND_PROPAGATED
            )
        }
        EQUALITY_FALSE | EQUALITY_FALSE_IN_MODEL | EQUALITY_FALSE_AND_PROPAGATED => {
            matches!(
                s2,
                EQUALITY_FALSE | EQUALITY_FALSE_IN_MODEL | EQUALITY_FALSE_AND_PROPAGATED
            )
        }
        _ => false,
    }
}

/// The valuation proxy of a theory: its view of the theory engine. cvc5's
/// pointer to the engine may be null (a theory without an engine); it is a
/// `Weak` here, `None` for null.
#[derive(Clone)]
pub struct Valuation {
    d_engine: Option<Weak<TheoryEngine>>,
}

impl Valuation {
    pub fn new(engine: Option<&Rc<TheoryEngine>>) -> Self {
        Self {
            d_engine: engine.map(Rc::downgrade),
        }
    }

    /// The theory engine, which must exist.
    fn engine(&self) -> Rc<TheoryEngine> {
        Assert!(self.d_engine.is_some());
        self.d_engine
            .as_ref()
            .expect("a valuation without a theory engine")
            .get()
    }

    /// Return true if n has an associated SAT literal
    pub fn isSatLiteral(&self, n: &TNode) -> bool {
        self.engine().getPropEngine().isSatLiteral(n)
    }

    /// Get the current SAT assignment to the node n.
    ///
    /// This is only permitted if n is a theory atom that has an associated
    /// SAT literal (or its negation).
    ///
    /// @return Node::null() if no current assignment; otherwise true or false.
    pub fn getSatValue(&self, n: &TNode) -> Node {
        let engine = self.engine();
        if n.getKind() == Kind::NOT {
            let atomRes = engine.getPropEngine().getValue(&n[0]);
            if atomRes.getKind() == Kind::CONST_BOOLEAN {
                n.getNodeManager().mkConst(&!*atomRes.getConst::<bool>())
            } else {
                Assert!(atomRes.isNull());
                atomRes
            }
        } else {
            engine.getPropEngine().getValue(n)
        }
    }

    /// Returns true if the node has a current SAT assignment. If yes, the
    /// argument "value" is set to its value.
    ///
    /// This is only permitted if n is a theory atom that has an associated
    /// SAT literal.
    ///
    /// @return true if the literal has a current assignment, and returns the
    /// value in the "value" argument; otherwise false and the "value"
    /// argument is unmodified.
    ///
    /// Without "value", cvc5's overload that does not set it.
    pub fn hasSatValue(&self, n: &TNode, value: Option<&mut bool>) -> bool {
        self.engine().hasSatValue(n, value)
    }

    /// Returns the equality status of the two terms, from the theory that owns the
    /// domain type. The types of a and b must be the same.
    pub fn getEqualityStatus(&self, a: &TNode, b: &TNode) -> EqualityStatus {
        self.engine().getEqualityStatus(a, b)
    }

    /// Returns the candidate model value of the shared term (or null if not
    /// available). A candidate model value is one computed at full effort,
    /// prior to running theory combination and final model construction.
    pub fn getCandidateModelValue(&self, var: &TNode) -> Node {
        self.engine().getCandidateModelValue(var)
    }

    /// Returns pointer to model. This model is only valid during last call effort
    /// check.
    pub fn getModel(&self) -> Option<Rc<dyn TheoryModel>> {
        // no theory engine, thus we don't have a model object
        self.d_engine.as_ref()?;
        Some(self.engine().getModel())
    }

    /// Set that k is an unevaluated kind in the TheoryModel, if it exists.
    /// See TheoryModel::setUnevaluatedKind for details.
    pub fn setUnevaluatedKind(&self, k: Kind) {
        if let Some(m) = self.getModel() {
            m.setUnevaluatedKind(k);
        }
        // If no model is available, this command has no effect. This is the case
        // when e.g. calling Theory::finishInit for theories that are using a
        // Valuation with no model.
    }

    /// Set that k is an unevaluated kind in the TheoryModel, if it exists.
    /// See TheoryModel::setSemiEvaluatedKind for details.
    pub fn setSemiEvaluatedKind(&self, k: Kind) {
        if let Some(m) = self.getModel() {
            m.setSemiEvaluatedKind(k);
        }
    }

    /// Set that k is an irrelevant kind in the TheoryModel, if it exists.
    /// See TheoryModel::setIrrelevantKind for details.
    pub fn setIrrelevantKind(&self, k: Kind) {
        if let Some(m) = self.getModel() {
            m.setIrrelevantKind(k);
        }
    }

    /// Ensure that the given node will have a designated SAT literal
    /// that is definitionally equal to it.  The result of this function
    /// is a Node that can be queried via getSatValue().
    ///
    /// Note that this call may add lemmas to the SAT solver corresponding to the
    /// definition of subterms eliminated by preprocessing.
    ///
    /// @return the actual node that's been "literalized," which may
    /// differ from the input due to theory-rewriting and preprocessing,
    /// as well as CNF conversion
    #[must_use]
    pub fn ensureLiteral(&self, n: &TNode) -> Node {
        self.engine().getPropEngine().ensureLiteral(n)
    }

    /// This returns the theory-preprocessed form of term n. The theory
    /// preprocessed form of a term t is one returned by
    /// TheoryPreprocess::preprocess (see theory/theory_preprocess.h). In
    /// particular, the returned term has syntax sugar symbols eliminated
    /// (e.g. div, mod, partial datatype selectors), has term formulas (e.g. ITE
    /// terms eliminated) and has been rewritten.
    ///
    /// Note that this call may add lemmas to the SAT solver corresponding to the
    /// definition of subterms eliminated by preprocessing.
    ///
    /// @param n The node to preprocess
    /// @return The preprocessed form of n
    ///
    /// With skAsserts and sks, this also tracks the skolems and their
    /// corresponding definitions in sks and skAsserts respectively.
    pub fn getPreprocessedTerm(
        &self,
        n: &TNode,
        skAsserts: Option<&mut Vec<Node>>,
        sks: Option<&mut Vec<Node>>,
    ) -> Node {
        self.engine()
            .getPropEngine()
            .getPreprocessedTerm(n, skAsserts, sks)
    }

    /// Returns whether the given lit (which must be a SAT literal) is a decision
    /// literal or not.  Throws an exception if lit is not a SAT literal.  "lit"
    /// may be in either phase; that is, if "lit" is a SAT literal, this function
    /// returns true both for lit and the negation of lit.
    pub fn isDecision(&self, lit: &Node) -> bool {
        self.engine().getPropEngine().isDecision(lit)
    }

    /// Return whether lit has a fixed SAT assignment (i.e., implied by input
    /// assertions).
    pub fn isFixed(&self, lit: &TNode) -> bool {
        self.engine().getPropEngine().isFixed(lit)
    }

    /// Get the assertion level of the SAT solver.
    pub fn getAssertionLevel(&self) -> u32 {
        self.engine().getPropEngine().getAssertionLevel()
    }

    /// Request an entailment check according to the given theoryOfMode.
    /// See theory.h for documentation on entailmentCheck().
    pub fn entailmentCheck(&self, mode: TheoryOfMode, lit: &TNode) -> (bool, Node) {
        self.engine().entailmentCheck(mode, lit)
    }

    /// The facts of theory tid, which cvc5 gives as the iterators
    /// `factsBegin(tid)` and `factsEnd(tid)` (see the header).
    pub fn facts(&self, tid: TheoryId) -> Vec<Assertion> {
        let theory = self.engine().theoryOf_id(tid);
        Assert!(theory.is_some());
        let theory = theory.expect("Valuation::facts of a theory that is not built");
        theory.facts_begin().map(|a| a.clone()).collect()
    }

    /// need check ?
    pub fn needCheck(&self) -> bool {
        self.engine().needCheck()
    }

    /// Has some theory determined that the model cannot be trusted, i.e., called
    /// TheoryInferenceManager::setModelUnsound() in the current SAT context?
    pub fn isModelUnsound(&self) -> bool {
        self.engine().isModelUnsound()
    }

    /// Is the literal lit (possibly) critical for satisfying the input formula in
    /// the current context? This call is applicable only during collectModelInfo
    /// or during LAST_CALL effort.
    pub fn isRelevant(&self, lit: &Node) -> bool {
        self.engine().isRelevant(lit)
    }

    /// is legal elimination
    ///
    /// Returns true if x -> val is a legal elimination of variable x. This is
    /// useful for ppAssert, when x = val is an entailed equality. This function
    /// determines whether indeed x can be eliminated from the problem via the
    /// substitution x -> val.
    ///
    /// The following criteria imply that x -> val is *not* a legal elimination:
    /// (1) If x is contained in val,
    /// (2) If the type of val is not the same as the type of x,
    /// (3) If val contains an operator that cannot be evaluated, and
    /// produceModels is true. For example, x -> sqrt(2) is not a legal
    /// elimination if we are producing models. This is because we care about the
    /// value of x, and its value must be computed (approximated) by the
    /// non-linear solver.
    pub fn isLegalElimination(&self, x: &TNode, val: &TNode) -> bool {
        self.engine().isLegalElimination(x, val)
    }

    /// Notify that atom is the atom of an internal fact, i.e. one that is
    /// asserted directly to an equality engine and hence does not appear in the
    /// facts of any theory. This marks the terms of atom as relevant in the
    /// quantifiers term database.
    pub fn notifyInternalFact(&self, atom: &TNode) {
        Assert!(self.d_engine.is_some());
        if let Some(qe) = self.engine().getQuantifiersEngine() {
            qe.notifyInternalFact(atom);
        }
    }
}
