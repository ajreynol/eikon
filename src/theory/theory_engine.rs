//! Partial port of src/theory/theory_engine.{h,cpp}. The theory proxy uses
//! these entry points to send assertions and exchange SAT literals, the
//! theory preprocessor to rewrite terms, and the zero-level learner to solve
//! the literals it learns.

use crate::proof::trust_node::TrustNode;
use crate::prop::registrar::Registrar;
use crate::prop::sat_solver_types::SatValue;
use crate::theory::incomplete_id::IncompleteId;
use crate::theory::skolem_lemma::SkolemLemma;
use crate::theory::theory::Effort;
use crate::theory::trust_substitutions::TrustSubstitutionMap;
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
}
