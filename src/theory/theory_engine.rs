//! Partial port of src/theory/theory_engine.{h,cpp}. The theory proxy uses
//! these entry points to send assertions and exchange SAT literals.

use crate::proof::trust_node::TrustNode;
use crate::prop::registrar::Registrar;
use crate::theory::theory::Effort;
use crate::{Node, TNode};

pub trait TheoryEngine: Registrar {
    fn notifyPreprocessedAssertions(&self, assertions: &[Node]);

    fn assertFact(&self, literal: &TNode);

    fn check(&self, effort: Effort);

    fn getPropagatedLiterals(&self, output: &mut Vec<TNode>);

    /// Explain a propagation using literals already assigned before it.
    fn getExplanation(&self, literal: &TNode) -> TrustNode;

    fn getNextDecisionRequest(&self) -> TNode;

    fn needCheck(&self) -> bool;

    /// Called by the SAT solver after it restarts its search.
    fn notifyRestart(&self);
}
