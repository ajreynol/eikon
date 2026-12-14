//! Partial port of src/theory/theory_engine.{h,cpp}. The theory proxy uses
//! these entry points to send assertions and exchange SAT literals, the
//! theory preprocessor to rewrite terms, and the zero-level learner to solve
//! the literals it learns; the output channel and the valuation of a theory
//! reach the engine through the rest.
//!
//! eikon: until TheoryEngine is ported, it is this trait, which the code that
//! uses it reaches through `dyn TheoryEngine`; the private members a friend
//! class reads (`d_interrupted`, `d_outputChannelUsed`) are methods of it.

use std::rc::Rc;

use crate::options::TheoryOfMode;
use crate::proof::trust_node::TrustNode;
use crate::prop::prop_engine::PropEngine;
use crate::prop::registrar::Registrar;
use crate::prop::sat_solver_types::SatValue;
use crate::theory::incomplete_id::IncompleteId;
use crate::theory::inference_id::InferenceId;
use crate::theory::lemma_property::LemmaProperty;
use crate::theory::skolem_lemma::SkolemLemma;
use crate::theory::theory::{Effort, Theory};
use crate::theory::theory_id::TheoryId;
use crate::theory::theory_model::TheoryModel;
use crate::theory::trust_substitutions::TrustSubstitutionMap;
use crate::theory::valuation::EqualityStatus;
use crate::util::resource_manager::Resource;
use crate::{Node, TNode};

pub trait TheoryEngine: Registrar {
    /// Calls the ppRewrite of the theory of term and adds the associated
    /// skolem lemmas to lems, for details see Theory::ppRewrite.
    fn ppRewrite(&self, term: &TNode, lems: &mut Vec<SkolemLemma>) -> TrustNode;

    fn notifyPreprocessedAssertions(&self, assertions: &[Node]);

    /// Solve the given literal with a theory that owns it. The proof of
    /// tliteral is carried in the trust node. The proof added to
    /// substitutionOut should take this proof into account (when proofs are
    /// enabled). Returns true iff the literal can be removed from the input,
    /// e.g. when the substitution it entails is added to substitutionOut.
    fn solve(&self, tliteral: &TrustNode, substitutionOut: &TrustSubstitutionMap) -> bool;

    fn assertFact(&self, literal: &TNode);

    fn check(&self, effort: Effort);

    fn getPropagatedLiterals(&self, output: &mut Vec<TNode>);

    /// Explain a propagation using literals already assigned before it.
    fn getExplanation(&self, literal: &TNode) -> TrustNode;

    fn getNextDecisionRequest(&self) -> TNode;

    fn needCheck(&self) -> bool;

    /// Called by the SAT solver after it restarts its search.
    fn notifyRestart(&self);

    /// Calls presolve() on all theories and returns true
    /// if one of the theories discovers a conflict.
    fn presolve(&self) -> bool;

    /// Calls postsolve() on all theories.
    fn postsolve(&self, result: SatValue);

    /// Is the model unsound?
    fn isModelUnsound(&self) -> bool;

    /// Is the refutation unsound?
    fn isRefutationUnsound(&self) -> bool;

    /// Get incomplete id, valid when isModelUnsound is true.
    fn getModelUnsoundId(&self) -> IncompleteId;

    /// Get unsound id, valid when isRefutationUnsound is true.
    fn getRefutationUnsoundId(&self) -> IncompleteId;

    /// Spend resource r.
    fn spendResource(&self, r: Resource);

    /// Get a pointer to the underlying propositional engine.
    fn getPropEngine(&self) -> Rc<PropEngine>;

    /// Get the pointer to the model object used by this theory engine.
    fn getModel(&self) -> Option<Rc<dyn TheoryModel>>;

    /// Get the theory associated to a the given theory id.
    ///
    /// @returns the theory
    fn theoryOf_id(&self, theoryId: TheoryId) -> Option<Rc<dyn Theory>>;

    fn isTheoryEnabled(&self, theoryId: TheoryId) -> bool;

    /// Assert the formula to the given theory.
    /// @param assertion the assertion to send (not necesserily normalized)
    /// @param original the assertion as it was sent in from the propagating theory
    /// @param toTheoryId the theory to assert to
    /// @param fromTheoryId the theory that sent it
    fn assertToTheory(
        &self,
        assertion: &TNode,
        originalAssertion: &TNode,
        toTheoryId: TheoryId,
        fromTheoryId: TheoryId,
    );

    /// Is the literal lit (possibly) critical for satisfying the input formula
    /// in the current context? This call is applicable only during collectModelInfo
    /// or during LAST_CALL effort.
    fn isRelevant(&self, lit: &Node) -> bool;

    /// Returns true if the node v is a legal elimination of x.
    fn isLegalElimination(&self, x: &TNode, val: &TNode) -> bool;

    /// Returns true if the node has a current SAT assignment. If yes, the
    /// argument "value" is set to its value. (`hasSatValue(TNode n)` is the
    /// same without value.)
    ///
    /// @return true if the literal has a current assignment, and returns the
    /// value in the "value" argument; otherwise false and the "value"
    /// argument is unmodified.
    fn hasSatValue(&self, n: &TNode, value: Option<&mut bool>) -> bool;

    /// Returns the equality status of the two terms, from the theory
    /// that owns the domain type.  The types of a and b must be the same.
    fn getEqualityStatus(&self, a: &TNode, b: &TNode) -> EqualityStatus;

    /// Get the value of the given term, as reported by the theory that owns
    /// its type.
    fn getCandidateModelValue(&self, var: &TNode) -> Node;

    /// Forwards an entailment check according to the given theoryOfMode.
    /// See theory.h for documentation on entailmentCheck().
    fn entailmentCheck(&self, mode: TheoryOfMode, lit: &TNode) -> (bool, Node);

    /// Called by the theories to notify of a conflict.
    ///
    /// @param conflict The trust node containing the conflict and its proof
    /// generator (if it exists),
    /// @param id The inference identifier for the conflict.
    /// @param theoryId The theory that sent the conflict
    fn conflict(&self, conflict: &TrustNode, id: InferenceId, theoryId: TheoryId);

    /// Called by the theories to notify that the current branch is incomplete.
    fn setModelUnsound_theory(&self, theory: TheoryId, id: IncompleteId);

    /// Called by the theories to notify that we are unsound (user-context).
    fn setRefutationUnsound_theory(&self, theory: TheoryId, id: IncompleteId);

    /// Called by the output channel to propagate literals and facts
    /// @return false if immediate conflict
    fn propagate(&self, literal: &TNode, theory: TheoryId) -> bool;

    /// Adds a new lemma, returning its status.
    /// @param node the lemma
    /// @param id The inference identifier for the lemma
    /// @param p The properties of the lemma.
    /// @param from The theory that sent the lemma (THEORY_LAST if omitted).
    fn lemma(&self, node: &TrustNode, id: InferenceId, p: LemmaProperty, from: Option<TheoryId>);

    /// Ensure atoms from the given node are sent to the given theory
    fn ensureLemmaAtoms(&self, n: &TNode, atomsTo: TheoryId);

    /// eikon: `d_interrupted`, read by the output channel, a friend.
    fn d_interrupted(&self) -> bool;

    /// eikon: `d_outputChannelUsed = used`, by the output channel, a friend.
    fn set_d_outputChannelUsed(&self, used: bool);
}
