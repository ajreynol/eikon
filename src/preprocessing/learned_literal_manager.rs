//! Port of src/preprocessing/learned_literal_manager.{h,cpp}.
//!
//! Learned literals manager.

use std::rc::Rc;

use crate::context::cdhashset::CDHashSet;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::{Node, TNode};

/// Learned literal map
type NodeSet = CDHashSet<Node>;

/// This class maintains the list of learned literals that have been inferred
/// during preprocessing but we have not fully processed e.g. via substitutions.
///
/// In particular, notice that if an equality (= x t) is learned at top level,
/// we may add x -> t to top level substitutions if t does not contain x; we can
/// henceforth forget that (= x t) is a learned literal. On the other hand, if
/// a literal like (> x t) is learned at top-level, it may be useful to remember
/// this information. This class is concerned with the latter kind of literals.
pub struct LearnedLiteralManager {
    base: EnvObj,
    /// Learned literals
    d_learnedLits: NodeSet,
}

impl LearnedLiteralManager {
    pub fn new(env: &Rc<Env>) -> Self {
        let base = EnvObj::new(env);
        let d_learnedLits = CDHashSet::new(&base.userContext());
        Self {
            base,
            d_learnedLits,
        }
    }

    /// Notify learned literal. This method is called when a literal is
    /// entailed by the current set of assertions.
    ///
    /// It should be rewritten, and such that top level substitutions have
    /// been applied to it.
    pub fn notifyLearnedLiteral(&self, lit: &TNode) {
        self.d_learnedLits.insert(&Node::from(lit));
    }

    /// Get learned literals, which returns the current set of learned literals
    /// provided to this class. These literals are refreshed so that the current
    /// top-level substitutions are applied to them, and then are rewritten.
    pub fn getLearnedLiterals(&self) -> Vec<Node> {
        let tls = self.base.env().getTopLevelSubstitutions();
        let mut currLearnedLits = Vec::new();
        let lits: Vec<Node> = self.d_learnedLits.key_begin().iter().cloned().collect();
        for lit in &lits {
            // update based on substitutions
            let mut tlsNode = tls.get().apply(&TNode::from(lit), None);
            tlsNode = self.base.rewrite(&TNode::from(&tlsNode));
            currLearnedLits.push(tlsNode);
        }
        currLearnedLits
    }
}
